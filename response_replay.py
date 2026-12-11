#!/usr/bin/env python3
"""Replay of selected archived Rule 30 certificates (not a new search).
Contacts: admin@cosmosgeek.org; b321014@iiit-bh.ac.in.
AI disclosure: OpenAI ChatGPT assisted with extraction and documentation.
Master v46, verifier v38, and the saved replay supplement are the sources.
The paper supplies the infinite-time soundness arguments. No network used.
"""
from __future__ import annotations
from functools import lru_cache
from collections import Counter, deque
if not __debug__:
    raise SystemExit('Run without -O')
def forced_right_step(row: int, center: int) -> int:
    """Bit k is site k+1; caller prescribes the center bit for this step."""
    return (row << 1) ^ (row | (row >> 1)) ^ center


@lru_cache(None)
def physical_nine_children(u, g):
    v = [(u >> i) & 1 for i in range(9)]
    out = set()
    for outer in (0, 1):
        up = v[1:] + [outer]
        left = [g] + v[:-1]
        out.add(sum((a ^ (b | c)) << j for j,(a,b,c) in enumerate(zip(left,v,up))))
    return frozenset(out)


def nine_drive(states, word, observations=False):
    observations_word = []
    for g in map(int, word):
        if observations:
            observations_word.append(frozenset(v & 1 for v in states))
        states = set().union(*(physical_nine_children(v,g) for v in states))
    return states, observations_word


def verify_finite_grafts():
    reports = []
    for gaps, width, cut, wall, wanted, ray, count in (
        ((4, 10), 728, 25, '10111111110000', '00000000000111', 2475506993, 62),
        ((10,), 155, 28, '0011111111', '0100000000', 86447304807, 35)
    ):
        p = sum(gaps)
        driver = tuple(i % 2 for i in range(p))
        mask = tuple(int(i in {sum(gaps[:k]) for k in range(len(gaps))}) for i in range(p))
        left = tuple(1-b for b in mask)
        pair = (left, driver)
        columns = {}
        for turn in range(width):
            a, b = pair
            columns[(-1-turn) % width] = a
            pred = tuple(a[(i+1) % p] ^ (a[i] | b[i]) for i in range(p))
            pair = pred, a
            assert pair != (left, driver) or turn == width-1
        assert pair == (left, driver)
        assert ''.join(map(str, columns[cut])) == wall
        assert ''.join(str((1-g)*b) for g,b in zip(columns[cut], columns[cut+1])) == wanted
        assert ray == sum(columns[i][0] << (i-1) for i in range(1, cut+10))
        states = set(range(512))
        for _ in range(10):
            nxt, _ = nine_drive(states, wall)
            if nxt == states:
                break
            states = nxt
        assert len(states) == count and ray >> cut in states
        end, profile = nine_drive(states, wall, True)
        assert end == states
        assert all({(1-int(g))*b for b in observed} == {int(q)}
                   for g, q, observed in zip(wall, wanted, profile))
        reports.append({"ray": ray, "gaps": gaps,
                        "site1": ''.join(map(str, columns[1])),
                        "mask": ''.join(map(str, mask))})
    assert [r['site1'] for r in reports] == ['11001101000100', '1101000100']
    return reports


def verify_controls():
    # §105, chronological strings from the master, lines 1243–1244.
    controls = ("00000011001100010101110100011111010101",
                "01000100110100100011111001001001010101")
    reports = verify_finite_grafts()
    for word, rep, prefix in zip(controls, reports, (184561601728, 182846245666)):
        assert len(word) == 38 and int(word[::-1], 2) == prefix
        row = 0
        for bit in word:
            row = forced_right_step(row, int(bit))
        assert row == rep["ray"]
    # Both controls continue 0101... from age 38. The 14- and 10-tick
    # profiles differ at offset 4 modulo 70. Thus D outputs differ at
    # 41+70r. D inverse at t>=1 equals g[t] XOR g[t-1] XOR q[t-1],
    # by solving the first-site rule when the tail is driven by g.
    # Hence the inverse outputs differ at 43+70r. The inputs agree
    # from 38 onward. All four output tails are still periodic.
    for field in ("site1", "mask"):
        assert [r[field][4] for r in reports] == ["1", "0"]


def cyclic_components(graph):
    """Find the mutually reachable vertices on positive-length cycles."""
    reach = {}
    for start in graph:
        seen = set(graph[start])
        pending = list(seen)
        for vertex in pending:
            fresh = graph[vertex] - seen
            pending.extend(fresh)
            seen.update(fresh)
        reach[start] = seen
    return {frozenset(b for b in reach[a] if a in reach[b])
            for a in graph if a in reach[a]}


def verify_mixed():
    assert forced_right_step(forced_right_step(0, 1), 1) == 2
    mask = (1 << 15) - 1
    visited, todo = {2}, [2]
    graph = {}
    phase_rows = {}
    while todo:
        value = todo.pop()
        assert not (value & 1)
        graph[value] = set()
        a = (value >> 1) & 1
        for outer in range(16):
            row = value | (outer << 15)
            block = []
            for center in (0, 1, 1, 1):
                block.append(row & 511)
                row = forced_right_step(row, center)
            assert [v & 1 for v in block] == [0, a, 0, a]
            assert [(v >> 1) & 1 for v in block] == [a, 1, 1 - a, 1 - a]
            assert ((row >> 1) & 1) == 1 - a
            nxt = row & mask
            graph[value].add(nxt)
            phase_rows[value, outer] = block
            if nxt not in visited:
                visited.add(nxt)
                todo.append(nxt)
    assert len(visited) == 91
    assert {state % 32 for state in visited} == {2, 4, 10}
    assert {state % 64 for state in visited} == {2, 36, 42}
    components = cyclic_components(graph)
    assert len(components) == 1
    core = next(iter(components))
    assert len(core) == 78
    assert all(graph[v] <= core for v in core)
    assert sum(len(graph[v]) for v in core) == 196
    reached = {2}
    for _ in range(3):
        reached = set().union(*(graph[v] for v in reached))
    assert reached - core
    reached = set().union(*(graph[v] for v in reached))
    assert reached <= core
    assert {v & 255 for v in core} == {106, 164}
    columns = ('01010000', '11000111', '00011101', '11110100',
               '00000100', '11111100', '10000001', '01111111')
    for v in core:
        offset = 0 if ((v >> 1) & 1) else 4
        for outer in range(16):
            for tick, row in enumerate(phase_rows[v, outer]):
                expected = sum(int(word[offset + tick]) << j for j, word in enumerate(columns))
                assert row & 255 == expected
    loops = [
        ([106,13988,26218,1188,3690,2212,106], [2,0,1,4,2,0], '000000'),
        ([106,1700,23146,5284,20074,14500,12394,32676,13930,2212,106],
         [0,1,0,0,0,0,1,0,1,0], '0000000100')]
    for vertices, outers, labels in loops:
        assert set(vertices) <= core and vertices[0] == vertices[-1]
        assert ''.join(str((v >> 8) & 1) for v in vertices[:-1]) == labels
        for old, new, outer in zip(vertices, vertices[1:], outers):
            row = old | (outer << 15)
            for center in (0, 1, 1, 1):
                row = forced_right_step(row, center)
            assert row & mask == new
    assert loops[0][2] * 5 != loops[1][2] * 3
    expected_cycles = [(0, 8), (0, 8), (0, 8), (4, 8), (2, 8), (6, 8),
                       (6, 8), (8, 8), (15, 8), (10, 8), (10, 8), (8, 8),
                       (12, 32), (8, 8), (8, 8), (18, 32), (66, 64), (18, 16)]
    shield_cycles = []
    for n in range(1, 19):
        row = 0
        age = 0
        seen = {}
        first_full_error = None
        first_mask_error = None
        while (row, age % 8) not in seen:
            seen[row, age % 8] = age
            g = (1, 1, 0, 1)[age % 4]
            if (1 - g) * (row & 1) and first_mask_error is None:
                first_mask_error = age
            row = forced_right_step(row, g) & ((1 << n) - 1)
            reference = 1 if age == 0 else (10 >> ((age - 1) % 8)) & 1
            if (row & 1) != reference and first_full_error is None:
                first_full_error = age
            age += 1
        entry = seen[row, age % 8]
        period = age - entry
        assert (entry, period) == expected_cycles[n - 1]
        assert first_full_error == ([2, 6, 6][n - 1] if n <= 3 else None)
        assert first_mask_error == (6 if n == 1 else None)
        if n >= 4:
            assert entry >= 1 and period % 8 == 0
        shield_cycles.append((n, entry, period))


def verify_periodic_response_classes(period: int = 32) -> None:
    """All rooted histories at the stated certified period, including infinite extensions."""
    expected_size, expected_rounds = {32: (2115, 15), 64: (171779, 104)}[period]
    mask = (1 << period) - 1
    initial = (0, mask)
    pending = [initial]
    edges = {}
    while pending:
        state = pending.pop()
        if state in edges:
            continue
        u, v = state
        derivative = u | v
        targets = []
        if derivative.bit_count() % 2 == 0:
            integral = 0
            bit = 0
            for t in range(period):
                integral |= bit << t
                bit ^= (derivative >> t) & 1
            targets = [(v, integral), (v, integral ^ mask)]
        edges[state] = targets
        pending.extend(t for t in targets if t not in edges)
    assert len(edges) == expected_size
    live = set(edges)
    rounds = 0
    while True:
        remaining = {s for s in live if any(t in live for t in edges[s])}
        if remaining == live:
            break
        live = remaining
        rounds += 1
    even = sum(1 << t for t in range(0, period, 2))
    odd = mask ^ even
    assert rounds == expected_rounds
    assert live == {(0, mask), (mask, even), (mask, odd),
                    (even, odd), (odd, even)}


if __name__ == '__main__':
    verify_mixed()
    print('§§102,106: 91/78 states, 196 edges, eight pinned sites, exact widths 1..18, two site-nine return paths')
    verify_controls()
    print('§§67,105: controls and exact finite grafts, 62/35-state guards')
    verify_periodic_response_classes(64)
    print('§106: 171779 vertices; 104 deletion rounds; five live vertices')
