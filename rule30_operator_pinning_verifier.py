#!/usr/bin/env python3
"""Complete finite pinning certificate used only in the coalescence appendix.

It certifies a local 9-tick implication, not either infinite-state theorem,
an infinite rational orbit, or the singleton center-column prize statement.
"""

from itertools import product
import json

RULE = (0, 1, 1, 1, 1, 0, 0, 0)


def main():
    if not __debug__:
        raise SystemExit("Run without -O: this verifier uses assertions.")
    count = 0
    for initial in product((0, 1), repeat=11):
        row = initial
        for _ in range(9):
            row = tuple(RULE[4 * (1 if j == 0 else row[j - 1])
                             + 2 * row[j] + row[j + 1]]
                        for j in range(len(row) - 1))
        assert row == (0, 1)
        count += 1
    for exterior in (0, 1):
        assert RULE[4 * 1 + 2 * 0 + 1] == 0
        assert RULE[4 * 0 + 2 * 1 + exterior] == 1
    print(json.dumps({"checked_inputs": count, "ticks": 9,
                      "pinned_pair": [0, 1],
                      "scope": "complete 11-bit causal cones; arbitrary exterior tails"},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
