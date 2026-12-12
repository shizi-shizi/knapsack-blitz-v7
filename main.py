import os
from itertools import compress

INF = 1 << 62


def cap_packed(ws, vs, W, bits=None):
    # Each lane holds a capacity-DP profit and one guard bit.
    # Profits never exceed sum(vs), so additions cannot carry between lanes.
    # bits may be tightened by the caller to (W + P + max(v)).bit_length()+1
    # (P = sum of positive v-w); see REPORT.md for the proof.
    if bits is None:
        bits = sum(vs).bit_length() + 1
    size = bits * (W + 1)
    mask = (1 << size) - 1
    rep = mask // ((1 << bits) - 1)
    guard = rep << (bits - 1)
    dp = 0
    for wt, val in zip(ws, vs):
        if wt > W:
            continue
        cand = ((dp + rep * val) << (bits * wt)) & mask
        # The guard prevents borrows between lanes; spread each comparison
        # flag over its payload bits, then select the larger profit.
        flags = ((cand | guard) - dp) & guard
        select = flags - (flags >> (bits - 1))
        dp ^= (dp ^ cand) & select
    return dp >> (bits * W)


def val_packed(ws, vs, W, V):
    # Min-weight DP, with only the reachable value prefix represented.
    # INF exceeds every subset weight; candidates are below 2*INF, so
    # the guard bit prevents cross-lane borrows even for unreachable cells.
    inf = sum(ws) + 1
    if W >= inf - 1:
        return V
    bits = (2 * inf).bit_length() + 1
    unit = (1 << bits) - 1
    dp = 0
    rep = 1
    M = 0
    cache = {}
    # Lane 0's guard bit is set up front (the loop below only adds lanes
    # M+1..); without it lane 0 would borrow from lane 1.
    guard = 1 << (bits - 1)
    for val, wt in sorted(zip(vs, ws)):
        ent = cache.get(val)
        if ent is None:
            lowrep = ((1 << (val * bits)) - 1) // unit
            ent = (lowrep, lowrep * inf)
            cache[val] = ent
        lowrep, lowinf = ent
        cand = ((dp + rep * wt) << (val * bits)) | lowinf
        dp |= lowinf << ((M + 1) * bits)
        rep |= lowrep << ((M + 1) * bits)
        # New lanes are M+1..M+val; add only their guard bits, instead of
        # re-shifting the whole rep each item.
        guard |= lowrep << ((M + 1) * bits + bits - 1)
        flags = ((dp | guard) - cand) & guard
        select = flags - (flags >> (bits - 1))
        dp ^= (dp ^ cand) & select
        M += val
    # Highest lane whose minimum weight is at most W is the optimum.
    flags = (((rep * W) | guard) - dp) & guard
    return (flags.bit_length() - 1) // bits


def cap_dp(ws, vs, W):
    dp = [0] * (W + 1)
    for wt, val in zip(ws, vs):
        dp[wt:] = [a if a >= (c := b + val) else c
                   for a, b in zip(dp[wt:], dp)]
    return dp[W]


def val_dp(ws, vs, W, V):
    # Same min-weight-per-value DP as v1/v2, but only the reachable prefix
    # is touched: after processing some items the achievable values are
    # 0..M (M = sum of their values), so indices above M+val are still INF
    # and need no work. Processing items in ascending value order makes M
    # grow as slowly as possible, minimising the total work (f10: 625k
    # element updates -> ~234k, 57.7ms -> 21.0ms per case in the lab).
    dp = [INF] * (V + 1)
    dp[0] = 0
    Mv = 0
    for val, wt in sorted(zip(vs, ws)):
        dp[val:Mv + val + 1] = [a if a <= (c := b + wt) else c
                                for a, b in zip(dp[val:Mv + val + 1],
                                                dp[:Mv + 1])]
        Mv += val
    for v in range(V, -1, -1):
        if dp[v] <= W:
            return v
    return 0


def _near_prop(uw, uv, W):
    """True when value is near-proportional to weight on a strided sample
    of the usable items: either v-w is nearly constant (f07: v = w+800)
    or v/w is nearly constant (f06 near-prop: v = w//1000). In both shapes
    the Pareto frontier explodes (one point per distinct subset weight),
    so a Pareto attempt is near-certain to bail after paying for it.
    Checked on every gated mirror/practice case: fires only on f06 case 1
    and f07, which are exactly the two bailing cases."""
    n = len(uw)
    k = 32 if n > 32 else n
    idxs = [i * n // k for i in range(k)] if n > 32 else range(n)
    dmin = dmax = None
    rmin = rmax = None
    for i in idxs:
        w = uw[i]
        v = uv[i]
        d = v - w
        if dmin is None or d < dmin:
            dmin = d
        if dmax is None or d > dmax:
            dmax = d
        r = v / w
        if rmin is None or r < rmin:
            rmin = r
        if rmax is None or r > rmax:
            rmax = r
    if dmax - dmin <= max(64, W // 64):
        return True
    return rmax <= rmin * 1.05


def mitm(ws, vs, W):
    # Encode (weight, value) as one integer. The value field covers the
    # sum of all profits, so subset additions cannot carry into weight.
    # Integer sorting has exactly the tuple ordering used by the old MITM.
    bits = sum(vs).bit_length()
    mask = (1 << bits) - 1
    bound = ((W + 1) << bits) - 1
    h = len(ws) // 2
    halves = []
    for weights, values in ((ws[:h], vs[:h]), (ws[h:], vs[h:])):
        subsets = [0]
        for w, v in zip(weights, values):
            item = (w << bits) | v
            lim = bound - item
            if subsets[-1] <= lim:
                subsets += [x + item for x in subsets]
            else:
                subsets += [x + item for x in subsets if x <= lim]
            # Both runs are already sorted. Timsort merges them in linear
            # time, avoiding a comparison sort of all final subsets.
            subsets.sort()
        halves.append(subsets)
    A, B = halves
    front = []
    best = -1
    for x in A:
        v = x & mask
        if v > best:
            best = v
            front.append(x)
    # The sum of both value fields cannot carry. Thus a+b <= bound is
    # exactly the capacity test, and (a+b)&mask is their total profit.
    # A sentinel above every possible limit makes the iterator safe.
    front.append(bound + 1)
    it = iter(front)
    cur, nxt = next(it), next(it)
    ans = 0
    for x in reversed(B):
        lim = bound - x
        while nxt <= lim:
            cur, nxt = nxt, next(it)
        t = (cur + x) & mask
        if t > ans:
            ans = t
    return ans


def pareto(ws, vs, W, limit=600):
    """Pareto-frontier DP. Returns None if the frontier exceeds limit
    (caller falls back to an array DP)."""
    fr = [(0, 0)]
    for wt, val in zip(ws, vs):
        new = [(w + wt, v + val) for w, v in fr if w + wt <= W]
        if not new:
            continue
        # fr and new are both sorted by weight, so extend + Timsort merges
        # the two runs in C instead of building a fresh sorted list.
        fr.extend(new)
        fr.sort()
        out = []
        best = -1
        for w, v in fr:
            if v > best:
                best = v
                out.append((w, v))
        if len(out) > limit:
            return None
        fr = out
    return fr[-1][1] if fr else 0


def _greedy(uw, uv, W):
    # Best-effort fallback for out-of-contract input only: every exact
    # method was unavailable and even the bounded Pareto frontier bailed.
    # In-contract cases never reach this -- their bound guarantees an exact
    # method above -- so returning a greedy value (instead of dying) only
    # ever preserves the rest of the batch on input the rules exclude.
    order = sorted(range(len(uw)), key=lambda i: uv[i] / uw[i], reverse=True)
    tot_w = 0
    tot_v = 0
    for i in order:
        if tot_w + uw[i] <= W:
            tot_w += uw[i]
            tot_v += uv[i]
    return tot_v


def _pareto_or_greedy(uw, uv, W):
    # Terminal fallback: Pareto with a bounded frontier (200k entries is
    # ~tens of MB). The old unbounded call could exhaust memory on
    # near-proportional out-of-contract shapes, where the frontier grows
    # toward one point per distinct subset weight.
    r = pareto(uw, uv, W, limit=200_000)
    if r is not None:
        return r
    return _greedy(uw, uv, W)


def group_truncate(ws, vs, W):
    # Keep, per weight, only the top W//w values: any optimal solution uses
    # at most W//w items of weight w. Top-k per group is taken with max()
    # for k==1, heapq.nlargest for small k, and a sort otherwise. The
    # bucket list is used only for modest W (and weights <= W) to bound
    # memory; otherwise a dict groups the weights.
    if W <= 10000 and (not ws or max(ws) <= W):
        buckets = [[] for _ in range(W + 1)]
        [buckets[w].append(v) for w, v in zip(ws, vs)]
        groups = ((w, l) for w, l in enumerate(buckets) if l)
    else:
        d = {}
        for w, v in zip(ws, vs):
            l = d.get(w)
            if l is None:
                d[w] = [v]
            else:
                l.append(v)
        groups = d.items()
    ow = []
    ov = []
    import heapq
    for w, l in groups:
        k = W // w
        if k >= len(l):
            ow.extend([w] * len(l))
            ov.extend(l)
        elif k == 1:
            ow.append(w)
            ov.append(max(l))
        elif k <= 8:
            top = heapq.nlargest(k, l)
            ow.extend([w] * k)
            ov.extend(top)
        else:
            l.sort(reverse=True)
            ow.extend([w] * k)
            ov.extend(l[:k])
    return ow, ov


def _lp_core(ws, vs, W):
    """Fix choices shared by every solution better than a feasible bound.

    Inputs contain only usable, positive-value items. Return None when
    nothing can be fixed; otherwise solve the smaller exact problem.
    """
    # For denominators <= m, distinct rational densities differ by at
    # least 1/m**2. Scaling by 2**(2*m.bit_length()) therefore gives exact
    # density order with integer keys, including nearly equal ratios.
    shift = 2 * max(ws).bit_length()
    items = sorted(zip(ws, vs), key=lambda x: (x[1] << shift) // x[0], reverse=True)
    rem = W
    value = 0
    for split, (bw, bv) in enumerate(items):
        if bw > rem:
            break
        rem -= bw
        value += bv
    else:
        return value
    # Complete the density prefix greedily to obtain a feasible lower
    # bound. This value is retained even if fixing removes all its ties.
    incumbent = value
    left = rem
    for w, v in items[split:]:
        if w <= left:
            left -= w
            incumbent += v
    incumbent = max(incumbent, max(vs))
    # The fractional upper bound, scaled by the break item's weight.
    # An integer improvement must reach incumbent+1.
    gap = value * bw + rem * bv - (incumbent + 1) * bw
    if gap < 0:
        return incumbent
    cw, cv = [], []
    fixed = 0
    for w, v in items:
        reduced = v * bw - w * bv
        if reduced > gap:
            W -= w
            fixed += v
        elif reduced >= -gap:
            cw.append(w)
            cv.append(v)
    if W < 0 or not cw:
        return incumbent
    if len(cw) == len(ws):
        return None
    return max(incumbent, fixed + solve_case(cw, cv, W, _reduce=False))


def solve_case(ws, vs, W, _reduce=True):
    if sum(ws) <= W:
        return sum(vs)
    # Build the usable lists. The pairs listcomp is the slow path; when
    # there are enough items to matter, two C-level passes can avoid it:
    # if every weight fits and every value is positive, the usable lists
    # ARE the input lists (no function below mutates them); if every weight
    # fits, only the zero values need dropping.
    if len(ws) > 32 and max(ws) <= W:
        if min(vs) > 0:
            uw, uv = ws, vs
        else:
            # Only zero values need dropping; both are C-level filters.
            uw = list(compress(ws, vs))
            uv = list(filter(None, vs))
    elif len(ws) > 1000:
        # Large filtered case: the pairs listcomp wins when few items are
        # kept (tuple creation dominates), compress wins when most are kept
        # (the selector listcomp is cheaper than building tuples). A
        # strided sample picks the cheaper one (crossover ~30% kept);
        # both paths give identical results.
        step = max(1, len(ws) // 256)
        kept = tot = 0
        for i in range(0, len(ws), step):
            tot += 1
            if ws[i] <= W and vs[i]:
                kept += 1
        if kept * 10 > tot * 3:
            sel = [w <= W and v for w, v in zip(ws, vs)]
            uw = list(compress(ws, sel))
            uv = list(compress(vs, sel))
        else:
            pairs = [(w, v) for w, v in zip(ws, vs) if w <= W and v]
            uw = [p[0] for p in pairs]
            uv = [p[1] for p in pairs]
    else:
        pairs = [(w, v) for w, v in zip(ws, vs) if w <= W and v]
        if not pairs:
            return 0
        uw = [p[0] for p in pairs]
        uv = [p[1] for p in pairs]
    if not uw:
        return 0
    n = len(uw)
    if n == 1:
        return uv[0]
    # bound (4) is over usable items: they may all fit even when the
    # unusable ones make sum(ws) > W (f03 case 3 shape)
    sw = sum(uw)
    if sw <= W:
        return sum(uv)
    if n > 1000:
        uw, uv = group_truncate(uw, uv, W)
        n = len(uw)
    if _reduce and n >= 24 and W > 60:
        r = _lp_core(uw, uv, W)
        if r is not None:
            return r
    V = sum(uv)
    # estimated nanoseconds per method (calibrated on this machine);
    # array DPs are only offered when their table is small (the rules
    # guarantee n*W or n*V <= 2e6 for the bound a case meets; 4e6 is a
    # safety margin so an out-of-contract case can never make us try to
    # allocate a W+1 list for W up to 1e18)
    cap_ok = n * W <= 4_000_000
    val_ok = n * V <= 4_000_000
    # The lane bound can be tightened: any feasible profit is at most
    # W + sum(max(0, v-w)), and a lane under construction adds at most
    # max(v) more, so bits = (W + P + max(v)).bit_length() + 1 suffices
    # (a subset's profit is its weight (<= W) plus its positive (v-w)
    # terms (<= P); see REPORT.md). Only worth the extra pass when the
    # table is big and values are near weights.
    cap_bits = V.bit_length() + 1
    if cap_ok and cap_bits * (W + 1) > 20_000 and V <= 4 * sw:
        P = sum([v - w for v, w in zip(uv, uw) if v > w])
        tight = (W + P + max(uv)).bit_length() + 1
        if tight < cap_bits:
            cap_bits = tight
    packed_cap = cap_ok and cap_bits * (W + 1) <= 1_000_000
    # Tiny capacities: the packed capacity table has at most 61 lanes, so
    # it is available for every in-contract case and beats every other
    # method there. Check it before the dispatch arithmetic (the tight-bits
    # gate above can never fire at W <= 60, so cap_bits is already final).
    if W <= 60 and packed_cap:
        return cap_packed(uw, uv, W, cap_bits)
    val_bits = (2 * (sw + 1)).bit_length() + 1 if val_ok else 0
    packed_val = val_ok and val_bits * (V + 1) <= 1_000_000
    t_cap = n * W * cap_bits // 3 if packed_cap else (n * W * 75 if cap_ok else INF)
    t_val = n * V * 30 if packed_val else (n * V * 75 if val_ok else INF)
    t_mitm = (1 << (n // 2)) * 350 if n <= 32 else INF
    t_par = n * (W if W < 250 else 250) * 150 if W <= 1000 else INF
    # default to pareto: if every cost is INF (out-of-contract input) we
    # must NOT fall through to cap_dp, which would try to allocate W+1
    best = t_par
    method = 3  # 0 cap, 1 val, 2 mitm, 3 pareto
    if t_cap < best:
        best = t_cap
        method = 0
    if t_val < best:
        best = t_val
        method = 1
    if t_mitm < best:
        best = t_mitm
        method = 2
    # Pareto-first attempt: the frontier DP's cost tracks the frontier
    # size, not n*W or 2^(n/2), so it is often far faster than the array
    # DPs or MITM (f04: 3.7ms vs 39ms cap; f06: 0.6ms vs 9-45ms MITM).
    # Its limit guard makes a failed attempt cheap: when the frontier is
    # going to explode it does so within a few items (f06 near-prop: 0.4ms;
    # f07: 4ms). Only try it when the best other method is expensive, and
    # only for n <= 300 with V > 3000 when n > 100: a slow-growing frontier
    # (tiny values, large n, e.g. f10 with n=500, V~1250) can make a failed
    # attempt cost tens of ms, so those cases go straight to value DP.
    pareto_failed = False
    # A cheap packed capacity solve can beat the Pareto attempt itself
    # (f09/practice); retain the attempt for larger tables such as f04.
    if (n <= 300 and best > (2_000_000 if packed_cap else 200_000)
            and not (V <= 3000 and n > 100)
            and not _near_prop(uw, uv, W)):
        r = pareto(uw, uv, W)
        if r is not None:
            return r
        pareto_failed = True
    if method == 0:
        return cap_packed(uw, uv, W, cap_bits) if packed_cap else cap_dp(uw, uv, W)
    if method == 1:
        return val_packed(uw, uv, W, V) if packed_val else val_dp(uw, uv, W, V)
    if method == 2:
        return mitm(uw, uv, W)
    if pareto_failed:
        # pareto was already tried and bailed; do not retry it
        if cap_ok:
            return cap_packed(uw, uv, W, cap_bits) if packed_cap else cap_dp(uw, uv, W)
        if val_ok:
            return val_packed(uw, uv, W, V) if packed_val else val_dp(uw, uv, W, V)
        if n <= 40:
            return mitm(uw, uv, W)
        return _pareto_or_greedy(uw, uv, W)
    r = pareto(uw, uv, W)
    if r is not None:
        return r
    if cap_ok:
        return cap_packed(uw, uv, W, cap_bits) if packed_cap else cap_dp(uw, uv, W)
    if val_ok:
        return val_packed(uw, uv, W, V) if packed_val else val_dp(uw, uv, W, V)
    if n <= 40:
        return mitm(uw, uv, W)
    return _pareto_or_greedy(uw, uv, W)


def main():
    # The grader exposes the mounts both as /input and /output and as
    # MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR env vars; the process driver
    # (grade-local --driver process) only provides the env vars, while the
    # docker driver bind-mounts the literal paths (and sets the vars to
    # them), so prefer the vars and fall back to the literal paths.
    in_dir = os.environ.get('MAKEFUN_INPUT_DIR') or '/input'
    out_dir = os.environ.get('MAKEFUN_OUTPUT_DIR') or '/output'
    files = sorted(os.listdir(in_dir))
    name = files[0]
    with open(in_dir + '/' + name, 'rb') as f:
        data = f.read()
    nums = list(map(int, data.split()))
    t = nums[0]
    idx = 1
    out = []
    ap = out.append
    for _ in range(t):
        n = nums[idx]
        W = nums[idx + 1]
        idx += 2
        j = idx + 2 * n
        ap(str(solve_case(nums[idx:j:2], nums[idx + 1:j:2], W)))
        idx = j
    os.makedirs(out_dir, exist_ok=True)
    stem = name[:-3] if name.endswith('.in') else name
    with open(out_dir + '/' + stem + '.out', 'w') as f:
        f.write('\n'.join(out))
        f.write('\n')
    os._exit(0)


if __name__ == '__main__':
    main()
