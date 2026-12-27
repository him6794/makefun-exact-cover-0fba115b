# Exact cover solver (F find one / C count all). makefun anchor 442269feae5f374a42d685790d8848599198707d round 35135978
# Component splitting only for C cases with rem.bit_count() >= 64 (threshold 64 beat 48 on total).
import os, sys
sys.setrecursionlimit(100000)

# Deduplicate rows (keeping the first representative and a multiplicity
# for counting), then precompute col_rm (column -> row bitmask),
# row_clear (rows conflicting with a given row) and row population
# counts. Returns (rows, rep, mult, col_rm, row_clear, row_pc), or
# (None, ...) when no usable row remains or the union of rows does
# not cover every column.
def _precompute(orig_rows, C):
    groups = {}
    for i, m in enumerate(orig_rows):
        if m:
            if m in groups:
                groups[m][1] += 1
            else:
                groups[m] = [i + 1, 1]
    rows = list(groups.keys())
    if not rows:
        return (None, None, None, None, None, None)
    rep = [groups[m][0] for m in rows]
    mult = [groups[m][1] for m in rows]
    R = len(rows)
    full = (1 << C) - 1
    union = 0
    for m in rows:
        union |= m
    if union != full:
        return (None, None, None, None, None, None)
    col_rm = [0] * C
    for j, m in enumerate(rows):
        t = m
        while t:
            b = t & -t
            col_rm[b.bit_length() - 1] |= (1 << j)
            t ^= b
    row_clear = [0] * R
    for j, m in enumerate(rows):
        u = 0
        t = m
        while t:
            b = t & -t
            u |= col_rm[b.bit_length() - 1]
            t ^= b
        row_clear[j] = u
    row_pc = [m.bit_count() for m in rows]
    return rows, rep, mult, col_rm, row_clear, row_pc


# Split a remaining column mask into independent components: columns
# linked when some available row covers both. Each component can be
# solved separately, multiplying (C) or conjoining (F) the results.
def _components(rem, avail, rows, col_rm):
    comps = []
    unseen = rem
    while unseen:
        seed = unseen & -unseen
        comp = seed
        frontier = seed
        unseen ^= seed
        while frontier:
            nxt = 0
            t = frontier
            while t:
                b = t & -t
                t ^= b
                cand = col_rm[b.bit_length() - 1] & avail
                while cand:
                    jb = cand & -cand
                    cand ^= jb
                    nxt |= rows[jb.bit_length() - 1] & rem
            nxt &= unseen
            if nxt:
                comp |= nxt
                unseen ^= nxt
                frontier = nxt
            else:
                frontier = 0
        comps.append(comp)
    return comps


# Expand a candidate row bitmask into row indices, ordered by
# increasing row population count (smallest rows first tends to
# find dead ends sooner in the counting recursion).
def _expand_cands(best_cand, row_pc):
    cands = []
    cand = best_cand
    while cand:
        jb = cand & -cand
        cand ^= jb
        cands.append(jb.bit_length() - 1)
    cands.sort(key=row_pc.__getitem__)
    return cands


# Minimum remaining values: pick the uncovered column with the fewest
# available rows. Returns (candidate row bitmask, its popcount); a
# popcount of 0 means some column is uncoverable. Stops early once a
# column with at most one candidate is found.
def _pick_best(rem, avail, col_rm):
    best_cand = None
    best_cnt = 1 << 60
    _bl = int.bit_length; _bc = int.bit_count
    t = rem
    while t:
        b = t & -t
        t ^= b
        cand = col_rm[_bl(b) - 1] & avail
        cnt = _bc(cand)
        if cnt < best_cnt:
            best_cnt = cnt
            best_cand = cand
            if cnt <= 1:
                break
    return best_cand, best_cnt


# Union of the row bitmasks touching any column of a component mask:
# the only rows that can possibly cover this component.
def _comp_rows_mask(col_rm, comp):
    sub = 0
    t = comp
    while t:
        b = t & -t
        t ^= b
        sub |= col_rm[b.bit_length() - 1]
    return sub


def solve_case(orig_rows, mode, C):
    if C == 0:
        return "0" if mode == 'F' else "1"
    rows, rep, mult, col_rm, row_clear, row_pc = _precompute(orig_rows, C)
    if rows is None:
        return "0"
    full = (1 << C) - 1
    R = len(rows)
    all_avail = (1 << R) - 1

    def components(rem, avail):
        return _components(rem, avail, rows, col_rm)

    if mode == 'F':
        chosen = []
        def dfs(rem, avail):
            if rem == 0: return True
            best_cand, best_cnt = _pick_best(rem, avail, col_rm)
            if best_cnt == 0: return False
            cand = best_cand
            while cand:
                jb = cand & -cand; cand ^= jb
                j = jb.bit_length() - 1
                chosen.append(rep[j])
                if dfs(rem & ~rows[j], avail & ~row_clear[j]): return True
                chosen.pop()
            return False
        def solve_rem(rem, avail):
            comps = components(rem, avail)
            if len(comps) <= 1:
                return dfs(rem, avail)
            mark = len(chosen)
            for comp in comps:
                if not dfs(comp, avail & _comp_rows_mask(col_rm, comp)):
                    del chosen[mark:]
                    return False
            return True
        # Find-one mode: report the chosen 1-based row numbers
        # sorted, or "0" when no exact cover exists.
        found = solve_rem(full, all_avail)
        if not found:
            return "0"
        return " ".join(str(x) for x in sorted(chosen))

    memo = {}
    def count(rem, avail):
        if rem == 0: return 1
        got = memo.get(rem)
        if got is not None: return got
        if rem.bit_count() >= 64:
            comps = components(rem, avail)
            if len(comps) > 1:
                total = 1
                for comp in comps:
                    total *= count(comp, avail & _comp_rows_mask(col_rm, comp))
                    if total == 0: break
                memo[rem] = total
                return total
        best_cand, best_cnt = _pick_best(rem, avail, col_rm)
        if best_cnt == 0:
            memo[rem] = 0; return 0
        if best_cnt == 1:
            j = best_cand.bit_length() - 1
            total = mult[j] * count(rem & ~rows[j], avail & ~row_clear[j])
            memo[rem] = total
            return total
        total = 0
        _cand = best_cand
        while _cand:
            _jb = _cand & -_cand; _cand ^= _jb
            _j = _jb.bit_length() - 1
            total += mult[_j] * count(rem & ~rows[_j], avail & ~row_clear[_j])
        memo[rem] = total
        return total
    def solve_rem(rem, avail):
        comps = components(rem, avail)
        if len(comps) <= 1:
            return count(rem, avail)
        total = 1
        for comp in comps:
            total *= count(comp, avail & _comp_rows_mask(col_rm, comp))
            if total == 0: break
        return total
    # Count-all mode: the number of distinct exact covers.
    return str(solve_rem(full, all_avail))

def _parse_and_solve(lines):
    out = []
    idx = 1
    for _ in range(int(lines[0].split()[0])):
        hdr = lines[idx].split(); idx += 1
        mode, R, C = hdr[0], int(hdr[1]), int(hdr[2])
        rows = []
        for _ in range(R):
            rows.append(int(lines[idx] or "0", 2)); idx += 1
        out.append(solve_case(rows, mode, C))
    return out

def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    if os.path.isdir(in_dir):
        for name in sorted(os.listdir(in_dir)):
            if not name.endswith(".in"): continue
            with open(os.path.join(in_dir, name), "r", encoding="utf-8") as fh:
                lines = fh.read().splitlines()
            os.makedirs(out_dir, exist_ok=True)
            with open(os.path.join(out_dir, name[:-3] + ".out"), "w", encoding="utf-8") as fh:
                fh.write("\n".join(_parse_and_solve(lines)) + "\n")
        return
    data = sys.stdin.read().splitlines()
    if data:
        sys.stdout.write("\n".join(_parse_and_solve(data)) + "\n")

if __name__ == "__main__":
    main()
