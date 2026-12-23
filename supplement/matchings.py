"""Count length-28 walks covering every edge of the Heawood graph."""
from collections import Counter
from functools import lru_cache
from itertools import permutations

# Points 0 to 6. Line number 7+j contains the points of BLOCKS[j].
BLOCKS = ((0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5),
          (1, 4, 6), (2, 3, 6), (2, 4, 5))
edges = [(7+j, v) for j, block in enumerate(BLOCKS) for v in block]
adj = [[] for _ in range(14)]
for j, (x, y) in enumerate(edges):
    adj[x].append((y, 1 << j))
    adj[y].append((x, 1 << j))


def walks(matching):
    """Fix the root at point zero. Repeated copies are indistinguishable."""
    @lru_cache(maxsize=None)
    def count(vertex, remaining, doubled):
        if not remaining:
            return int(vertex == 0)
        total = 0
        for target, bit in adj[vertex]:
            if doubled & bit:
                total += count(target, remaining, doubled ^ bit)
            elif remaining & bit:
                total += count(target, remaining ^ bit, doubled)
        return total

    repeated = sum(1 << edges.index((7+j, v)) for j, v in enumerate(matching))
    result = count(0, (1 << len(edges))-1, repeated)
    count.cache_clear()
    return result


def main():
    automorphisms = 0
    distribution = Counter()
    for perm in permutations(range(7)):
        if all(tuple(sorted(perm[i] for i in block)) in BLOCKS for block in BLOCKS):
            automorphisms += 1
        if all(perm[j] in block for j, block in enumerate(BLOCKS)):
            distribution[walks(perm)] += 1
    total = 14 * sum(count * multiplicity for count, multiplicity in distribution.items())
    coefficient, remainder = divmod(total, automorphisms)
    if remainder:
        raise ArithmeticError("Nonintegral coefficient")
    print("Part-preserving automorphisms:", automorphisms)
    print("Rooted counts and matching multiplicities:", dict(distribution))
    print("Covering walks:", total)
    print("Coefficient:", coefficient)


if __name__ == "__main__":
    main()
