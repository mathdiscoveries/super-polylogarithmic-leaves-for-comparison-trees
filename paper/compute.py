"""Enumerate the five-, six- and seven-hub selectors, including all weak order types."""

# Standard Library
from collections import Counter
from functools import cache
from itertools import combinations, product

# First Party
from ouropen_emit import Emitter


def select(x):
    branch = []

    def less(i, j):
        branch.append(x[i] < x[j])
        return branch[-1]

    a, b = (0, 1) if less(0, 1) else (1, 0)
    c, e = (2, 3) if less(2, 3) else (3, 2)
    if not less(b, e):
        a, b, c, e = c, e, a, b
    z = 4
    if less(b, c):
        if less(z, b):
            return tuple(branch), (e, c, b)
        if less(z, c):
            return tuple(branch), (e, c, z)
        if less(z, e):
            return tuple(branch), (e, z, c)
        return tuple(branch), (z, e, c)
    if less(b, z):
        if less(z, e):
            return tuple(branch), (e, z, b)
        return tuple(branch), (z, e, b)
    leader = z if less(a, z) else a
    third = c if less(leader, c) else leader
    return tuple(branch), (e, b, third)


def larger_selector(n):
    """Count a selector tree and test it on every rank vector.

    A bit j of order[i] says that i precedes j, largest values first.
    """
    vertices = range(n)

    def extend(order, i, j):
        # Insert i before j and take the transitive closure.
        below = order[j] | (1 << j)
        return tuple(row | below if k == i or (row >> i) & 1 else row
                     for k, row in enumerate(order))

    def above(order, i):
        return sum((row >> i) & 1 for row in order)

    def relabel(order):
        # Memoize after a permutation. Equal degree pairs may stay tied.
        perm = sorted(vertices, key=lambda i: (order[i].bit_count(),
                                               above(order, i)))
        key = tuple(sum(((order[i] >> j) & 1) << k
                        for k, j in enumerate(perm)) for i in perm)
        return key, perm

    def fixed(order):
        return {above(order, i): i for i in vertices
                if order[i].bit_count() + above(order, i) == n - 1}

    @cache
    def solve(order):
        ranks = fixed(order)
        if 2 in ranks and 3 in ranks:
            return 1, None, None

        def cost(i, j):
            return solve(relabel(extend(order, i, j))[0])[0]

        return min((cost(i, j) + cost(j, i), i, j)
                   for i, j in combinations(vertices, 2)
                   if not ((order[i] >> j) & 1 or (order[j] >> i) & 1))

    def build(order):
        key, perm = relabel(order)
        size, i, j = solve(key)
        if size == 1:
            ranks = fixed(order)
            top = tuple(k for k in vertices if (order[k] >> ranks[3]) & 1)
            return top, ranks[2], ranks[3]
        a, b = sorted((perm[i], perm[j]))
        return a, b, build(extend(order, b, a)), build(extend(order, a, b))

    def leaves(tree):
        return 1 if len(tree) == 3 else leaves(tree[2]) + leaves(tree[3])

    tree = build((0,) * n)
    for x in product(vertices, repeat=n):
        node = tree
        while len(node) == 4:
            a, b, yes, no = node
            node = yes if x[a] < x[b] else no
        order = sorted(vertices, key=lambda i: -x[i])
        if node != (tuple(sorted(order[:3])), order[2], order[3]):
            raise ValueError('Selector disagrees with stable sorting')
    return leaves(tree)


def main():
    out = Emitter()
    paths = {}
    for x in product(range(5), repeat=5):
        path, triple = select(x)
        assert paths.setdefault(path, triple) == triple
        assert len(set(triple)) == 3
        assert [x[i] for i in triple] == sorted(x, reverse=True)[:3]
    pairs = Counter(frozenset(t[:2]) for t in paths.values())
    out.check('selector', len(paths) == 80)
    out.check('pair_distribution', len(pairs) == 10 and set(pairs.values()) == {8})
    out.check('exponent', 320**2500 < 10**6263)
    out.emit('paths', len(paths), auxiliary=True, note='Selector leaves')
    out.emit('multiplicity', min(pairs.values()), auxiliary=True,
             note='Paths for each specified pair')
    out.emit('sixpaths', larger_selector(6), note='Six-hub selector leaves')
    out.emit('sevenpaths', larger_selector(7), note='Seven-hub selector leaves')
    out.save()


if __name__ == '__main__':
    main()
