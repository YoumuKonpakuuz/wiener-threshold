"""Exact finite certificates for the balanced double-broom thresholds, k=1..23.

Run with CPython 3.10+; only the standard library is used. Each cell optimises
over all unlabelled trees of its order and diameter. The eventual conclusion
uses the positive-slope theorem only beyond the last diameter tested.
"""
from collections import defaultdict, deque
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


def best(table, key, score, count):
    old = table.get(key)
    if old is None or score > old[0]:
        table[key] = (score, count)
    elif score == old[0]:
        table[key] = (score, count + old[1])


def add_child_type(forest, size, score, shapes, tall, budget):
    """Add one disjoint class of possible child shapes to an unordered forest."""
    out = dict(forest)
    limit = budget // size
    ways = [comb(shapes + copies - 1, copies) for copies in range(limit + 1)]
    for (used, tallest), (base, count) in forest.items():
        for copies in range(1, (budget - used) // size + 1):
            total = used + copies * size
            new_tallest = min(2, tallest + copies) if tall else tallest
            best(out, (total, new_tallest), base + copies * score, count * ways[copies])
    return out


class DiameterTable:
    def __init__(self, order, max_height):
        self.order = order
        self.exact = [{1: (0, 1)}]
        self.two_tall = [{}]
        bounded = [{1: (0, 1)}]
        for h in range(1, max_height + 1):
            # Forests containing t=0,1,>=2 children of exact height h-1.
            # Short children have height <= h-2. At a fixed size only the
            # best such shapes can be used; their actual heights may differ.
            forest = {(0, 0): (0, 1)}
            short = bounded[h-2] if h >= 2 else {}
            for tall, layer in ((False, short), (True, self.exact[h-1])):
                for size, (inside, shapes) in sorted(layer.items()):
                    if size < order:
                        weight = inside + size * (order - size)
                        forest = add_child_type(forest, size, weight, shapes, tall, order - 1)
            exact, two = {}, {}
            for (used, tallest), (score, count) in forest.items():
                if tallest:
                    best(exact, used + 1, score, count)
                if tallest == 2:
                    two[used + 1] = (score, count)
            cumulative = dict(bounded[-1])
            for size, (score, count) in exact.items():
                best(cumulative, size, score, count)
            self.exact.append(exact)
            self.two_tall.append(two)
            bounded.append(cumulative)

    def optimum(self, diameter):
        h = diameter // 2
        if diameter % 2 == 0:
            return self.two_tall[h][self.order]
        answer = {}
        for s in range(h + 1, self.order // 2 + 1):
            t = self.order - s
            left, right = self.exact[h].get(s), self.exact[h].get(t)
            if left is None or right is None:
                continue
            ways = comb(left[1] + 1, 2) if s == t else left[1] * right[1]
            best(answer, 0, left[0] + right[0] + s * t, ways)
        return answer[0]


def attach(tree, parent):
    child = len(tree)
    tree.append([parent])
    tree[parent].append(child)
    return child


def boundary_tree(k, d, split_left=False, split_right=False):
    extras = ((k - 1) // 2, k // 2)
    if not split_left and not split_right:
        tree = [[]]
        for v in range(d):
            attach(tree, v)
        for vertex, count in zip((1, d - 1), extras):
            for _ in range(count):
                attach(tree, vertex)
        return tree
    require(d >= 4, "split construction needs diameter >= 4")
    # Spine v2,...,v(d-2). Each end receives its own one or two supports.
    tree = [[]]
    for v in range(d - 4):
        attach(tree, v)
    for vertex, count, split in zip((0, d - 4), extras, (split_left, split_right)):
        groups = (count // 2, (count + 1) // 2) if split else (count + 1,)
        require(min(groups) > 0, "each support must carry a leaf")
        for leaves in groups:
            support = attach(tree, vertex)
            for _ in range(leaves):
                attach(tree, support)
    return tree


def distances(tree):
    diameter = total = 0
    for root in range(len(tree)):
        dist = {root: 0}
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for u in tree[v]:
                if u not in dist:
                    dist[u] = dist[v] + 1
                    queue.append(u)
        require(len(dist) == len(tree), "disconnected construction")
        diameter = max(diameter, max(dist.values()))
        total += sum(dist.values())
    return diameter, total // 2


def canonical(tree):
    def code(v, parent):
        return "(" + "".join(sorted(code(w, v) for w in tree[v] if w != parent)) + ")"
    return min(code(root, -1) for root in range(len(tree)))


def threshold_claim(k):
    if k <= 7:
        return (4, 5, 8, 10, 12, 14, 16)[k - 1]
    return 2 + 2 * ((k // 2 + 2)**2 // 4)


def compare_boundary(k, d, maximum, actual_count):
    if k < 4 or d < 4:
        return "outside-range"
    patterns = [(False, False), (False, True)]
    if k % 2:
        patterns.append((True, True))
    keys, values = set(), []
    for left, right in patterns:
        tree = boundary_tree(k, d, left, right)
        observed_d, value = distances(tree)
        require(len(tree) == k+d and observed_d == d, (k, d, "boundary construction"))
        keys.add(canonical(tree))
        values.append(value)
    require(len(keys) == len(patterns), (k, d, "duplicate claimed boundary types"))
    if all(v == maximum for v in values) and actual_count == len(patterns):
        return "exact"
    return f"other(candidate-values={','.join(map(str,values))})"


def verify():
    cells_by_order = defaultdict(list)
    for k in range(1, 24):
        stop = max(3, 2*k - 1, threshold_claim(k) - k)
        for d in range(3, stop + 1):
            cells_by_order[k+d].append((k, d))
    cells = {}
    for n, cases in sorted(cells_by_order.items()):
        table = DiameterTable(n, max(d // 2 for _, d in cases))
        for k, d in cases:
            maximum, count = table.optimum(d)
            tree = boundary_tree(k, d)
            observed_d, broom = distances(tree)
            require(observed_d == d and len(tree) == n, (k, d, "broom construction"))
            require(maximum >= broom and count >= 1, (k, d, "global optimum"))
            cells[k, d] = (maximum, count, broom)
    print("k N* d_range last_failure previous_max previous_count previous_broom boundary_family")
    for k in range(1, 24):
        tested = sorted(d for kk, d in cells if kk == k)
        failed = []
        for d in tested:
            maximum, count, broom = cells[k, d]
            if maximum != broom or count != 1:
                failed.append(d)
        last = max(failed, default=2)
        N = k + last + 1
        require(tested == list(range(3, tested[-1] + 1)), (k, "gap in enumeration"))
        require(tested[-1] >= 2*k-1 and tested[-1] > last, (k, "tail uncertified"))
        require(N == threshold_claim(k), (k, N, threshold_claim(k)))
        if last == 2:
            # Threshold convention begins at d=3; no earlier failure is needed.
            print(f"{k} {N} 3..{tested[-1]} none - - - outside-range")
        else:
            maximum, count, broom = cells[k, last]
            status = compare_boundary(k, last, maximum, count)
            matches = k in (4, 8, 10) or k >= 12
            require((status == "exact") == matches, (k, status, "boundary classification"))
            print(k, N, f"3..{tested[-1]}", last, maximum, count, broom, status)
    print(f"Verified {len(cells)} distinct order/diameter pairs.")


if __name__ == "__main__":
    verify()
