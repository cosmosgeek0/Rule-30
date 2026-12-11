#!/usr/bin/env python3
"""Rule 30 | Supplemental replay of archived certificate inputs

Contacts
    admin@cosmosgeek.org
    b321014@iiit-bh.ac.in

Run with Python 3.9+ using the standard library. The optional --deep-six-ten
also replays the long, fixed §89 certificate. No files or network are needed.

Source identities (SHA-256)
    Proof Progress master v46, §§1–119
    29df99e1d0e2a68c549f0250a677219aa4339b3066192e877752895128f4c905
    Historical verifier.py v38
    e9286f0bd4cdc4e67e863d889a909d95c68a25630d151e48d08f5d0a337b5403
Compared with cosmosgeek0/Rule-30 at 66c851d1e2b73fa79da1fcae7c54c75b50e19e26.
These are additional archived examples. The public papers need no extra
data to replay their own checks. No assertion here resolves the prize.
OpenAI ChatGPT assisted in extracting, documenting and replaying the
saved certificates. This file includes no new witness search.

Rule 30 updates a cell by left XOR (center OR right). For the forced
positive ray, digit zero is site +1 and the external wall is site 0.
Record q(t) = (1-g(t)) x_t(1) BEFORE the tick. D(g)[t] = x_(t+1)(1)
uses an initially empty ray and the observation AFTER that tick.
Words are chronological except where a reversed reading is specified.

Attribution update from the 7 December review, checked against the pinned
sources. The qualitative exclusion for arbitrary cyclic white runs of
length at least 17 and the nine-black pinning lemma already appear in
Rule30PrizeKit. Credit the prior statements separately from the paper's
cylinder argument and explicit finite mismatch bound. No priority claim
is made for that bound. The two Lean statements can be read at
https://github.com/WolframInstitute/Rule30PrizeKit/blob/e772553195f2f90130e08024e64eaeed0ac010f2/lean/Ruliology/CellularAutomata/Rule30White17Runs.lean#L207-L221
https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30BlackRuns.lean#L116-L141
No Lean build is used or claimed.
"""

import argparse
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run without -O or -OO. The checks use assertions.")


# §§66,82. Verifier v38 lines 2369–2403, 2571–2626. The archived weights
# are embedded below. Encode spatial pairs 00,01,1*
# by A,B,C. With e = 1 if the next chronological pair is C, the current
# pair one site to the left is (A,C,C) for e=0 or (C,A,B) for e=1,
# indexed by A,B,C. Invert across six layers, reading time backwards.
# A cut records six future C flags. Determinizing from all 64 cuts counts
# each label word once. A dead edge is -1, indexing a final zero entry.
# Every physical word has such an extension. The converse is unnecessary.
# At a prescribed wall, C means black, A and B mean white, and precisely
# B gives a nonzero mask. Thus distinct physical masks have distinct labels.
#
# f counts accepted words with specified C positions. For reversed 26-bit
# drivers the certificate proves f*pi(first 8) <= 327*pi(last 8), bits
# read most significant first. White admits A/B and black admits C.
# The potential entries are 10 plus the corresponding decimal digits.
# Each of 8192 prefix counts is combined with 8192 packed suffix lanes.
# In each lane the guarded threshold minus the count stays in [0,2^28),
# and bit 27 survives exactly when the inequality holds.
#
# For a physical driver's mask count F, F(uv) <= F(u) F(v), since any
# suffix starts in an allowed ray. Multiply disjoint block bounds across
# 26 offsets. Each window occurs once. Last-eight starts are first-eight
# starts shifted by 18, leaving at most 18 endpoint quotients. For n>=26
# the fragment lengths total 650. Thus F^26 <= 2^650 327^(n-25)(17/10)^18.
# The integer check below gives F <= 2^18 327^(n/26). For n<=25 use 2^n
# and the worst case n=25. The E^70 calculation is a separate bound on
# unrestricted label words. Neither calculation lower-bounds seed growth.


def temporal_cut_graph(width):
    """Read vertical A/B/C output words backward through 'width' H layers."""
    inverse = (((0,), (), (1,2)), ((1,), (2,), (0,)))
    state_count = 1 << width
    layer_edges = []
    for old in range(state_count):
        row = []
        for symbol in range(3):
            paths = [(symbol,0)]
            for depth in range(width):
                future = (old >> depth) & 1
                paths = [(pred,new | (int(pred==2)<<depth)) for bit,new in paths
                         for pred in inverse[future][bit]]
            row.append(sum(1 << new for new in {new for _,new in paths}))
        layer_edges.append(row)
    initial = (1 << state_count)-1
    subsets = [initial]
    index = {initial:0}
    edges = []
    for subset in subsets:
        images = [0,0,0]
        bits = subset
        while bits:
            low = bits & -bits
            bits -= low
            for symbol, image in enumerate(layer_edges[low.bit_length()-1]):
                images[symbol] |= image
        targets = []
        for image in images:
            if image and image not in index:
                index[image] = len(subsets)
                subsets.append(image)
            targets.append(index.get(image,-1))
        edges.append(targets)
    return edges


def verify_uniform_mask_bound():
    # The 26 offset partitions leave exactly 650 fragment symbols in total.
    for n in range(26, 78):
        assert sum(r + (n-r) % 26 for r in range(26)) == 650
    # This finite integer inequality supplies the uniform constant 2^18.
    assert 327**25 * 10**18 >= 2**182 * 17**18
    edges = temporal_cut_graph(6)
    assert len(edges) == 3899
    # Count all unconstrained length-70 output words; prove a global bound
    # by a positive vector for the one-tick three-letter adjacency operator.
    h = [1]*len(edges)+[0]
    for _ in range(70):
        h = [sum(h[j] for j in e) for e in edges]+[0]
    assert all(1000*sum(h[j] for j in e) <= 2277*h[i] for i,e in enumerate(edges))

    digits = ("0040320032500000315063401020200021505330335142202040213031000000"
              "2160421044723120427153503240300011505220115042003150103020000000"
              "0060520032612000327163502140300032506430334143102160324031102000"
              "1050520032503010104042202130100021604220002031001030001000000000")
    potential = [10+int(ch) for ch in digits]
    assert len(potential) == 256
    # Each lane corresponds to one of the 2^13 possible suffix drivers.
    # At most 2^26 label choices exist, so 28-bit lanes cannot carry.
    width = 28
    suffix = [1]*len(edges)+[0]
    for s in range(13):
        packed_shift = width * (1 << s)
        suffix = [suffix[a]+suffix[b]+(suffix[c] << packed_shift) for a,b,c in edges]+[0]

    guard = 1 << (width-1)
    lanes = 1 << 13
    all_guards = guard * ((1 << (width*lanes))-1) // ((1 << width)-1)
    # Last-eight-bit thresholds repeat identically on all 32 subblocks.
    repeat = ((1 << (width*lanes))-1) // ((1 << (width*256))-1)
    thresholds = {}
    for start in set(potential):
        block = sum((guard+327*end//start) << (width*j)
                    for j,end in enumerate(potential))
        thresholds[start] = block*repeat

    def visit(bits, label, counts):
        if bits == 13:
            totals = sum(count*suffix[state] for state,count in counts.items())
            threshold = thresholds[potential[label >> 5]]
            difference = threshold-totals
            assert difference & all_guards == all_guards
            return
        for choices,driver in (((0,1),0),((2,),1)):
            new = {}
            for state,count in counts.items():
                for symbol in choices:
                    target = edges[state][symbol]
                    if target >= 0:
                        new[target] = new.get(target,0)+count
            visit(bits+1,2*label+driver,new)
    visit(0,0,{0:1})


# §90. Verifier v38 lines 2428–2443. At the right-moving characteristic
# V(x)_i = x_i XOR (x_(i+1) OR x_(i+2)), columns are cyclic temporal
# words, low phase first. The two returns to (843,693) give repeatable
# choices AB or BA of equal length 34 with different first words.
# They concern bi-infinite rows with V^12 x=x, without a singleton seed.


def verify_moving_twelve_loops():
    """Two returning profile paths for the right-moving rule at period twelve."""
    mask = (1 << 12) - 1
    loops = [
        [682,810,716,3403,1397,1621,2649,2966,661,3354,2794,2732,843,693],
        [3413,1369,1641,1454,1354,1716,2731,2858,717,3402,1397,1621,
         2649,2966,661,3354,2794,2732,843,693],
    ]
    for words in loops:
        a,b = 843,693
        for w in words:
            shift = (w >> 1) | ((w & 1) << 11)
            assert (w ^ shift) == (a | b)
            a,b = b,w
        assert (a,b) == (843,693)
    assert loops[0][0] ^ loops[1][0] == mask


# §§67,105. Verifier v38 lines 61–63, 1619–1636 and 1957–1994.
# The control check adapts lines 2048–2062 using the saved words directly.
# For each torus, reconstruct columns leftwards until the ordered pair
# returns. At the cut retain its first nine right sites and then vacuum.
# The invariant set includes those nine bits and forces the cut mask
# under both choices of each fresh exterior bit. By induction the true
# cut cell and every column to its left keep following the torus. The
# corresponding left partners are infinite. Only the positive rays are
# finite. Different eventual periods need not preclude a common multiple.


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


# §§102,106. Verifier v38 lines 1185–1197, 658–719 and 2139–2166.
# From empty input under (1101)^infinity, age 2 is a white phase with
# row 2. From there each block is 0111. The cone for 15 outputs needs
# 19 inputs. The 91-state closure thus covers every strip width >=19.
# Site 2 alternates at block starts, initially 1. The four within-block
# site-1 readings in the check fix the full reference word and zero mask.
# The core is reached by age 18. The two site-9 paths permit different
# projected label blocks of length 30. Fresh completions on consecutive
# edges need not belong to a single ray. No site-9 aperiodicity follows.
# For widths 1..18, the entire clamped row and age modulo 8 repeat.
# Widths >=4 have already passed exceptional emission 0 before the cycle.
# Combined with the cone argument the exact all-larger-width thresholds
# are 4 for emissions and 2 for masks, both for this particular driver.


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


# §89. Optional v38 lines 2875–2949. On the alternating wall (01)^infinity,
# past event times satisfy t+phase = 0 or 6 modulo 16. From time zero
# use phase zero and optionally move each of two events by four ticks.
# Write X_n(t) for column -n, X_1 for the complement of the event word,
# R_n(h) = X_n(h-n). Sideways reconstruction gives, in 0 <= h < 36,
# R_(n+1)(h) = R_n(h) XOR (R_n(h-1) OR R_(n-1)(h-2)). Negative h uses
# the periodic past. Its column pair returns after 325 spatial steps
# from depths 39,40. Including temporal phase gives lcm(325,16) = 5200.
# The stored schedules have past phases
# 0,6,12 and two independent switches (6 to 10, 22 to 26). This checks
# the combined XOR of four switch choices for each past phase. A nonzero
# XOR in any phase rules out an affine rule on these abstract schedules.
# The pair of 36-bit windows in all 12 lanes returns at the same boundary
# phase. The last jointly deficient depth is 21. Each prescribed parity
# still has later failures. Physical finite-right realizability is open.


def verify_six_ten_affine_obstruction():
    """Optional large exact spatial-cycle check. Four inputs in each of three phases."""
    H, stride, period = 36, 38, 5200
    lane = (1 << H) - 1
    whites = sum(1 << h for h in range(0, H, 2))
    offsets = [stride * (4 * phase + choice)
               for phase in range(3) for choice in range(4)]
    keep = sum(lane << offset for offset in offsets)
    full = (1 << 16) - 1

    # Base event coordinates 0,6 in a 16-tick cycle.
    past = [0xaaaa, full ^ ((1 << 0) | (1 << 6))]
    for n in range(2, 366):
        current = past[-1]
        past.append(((current >> 1) | ((current & 1) << 15)) ^ (current | past[-2]))
    assert past[39:41] == past[364:366]

    def outside(n, h, phase):
        source = past[n if n < 39 else 39 + (n - 39) % 325]
        return (source >> ((h-n+phase) % 16)) & 1

    previous = current = 0
    for i, phase in enumerate((0,6,12)):
        for choice in range(4):
            offset = offsets[4*i+choice]
            for h in range(H):
                t = h-1
                bit = outside(1,h,phase) if t < 0 else int(t % 16 not in (0,6))
                bit ^= int(bool(choice & 1) and t in (6,10))
                bit ^= int(bool(choice & 2) and t in (22,26))
                previous |= outside(0,h,phase) << (h+offset)
                current |= bit << (h+offset)

    # The lower/earlier two boundary bits for the tilted recurrence repeat.
    one_bit, two_bits = [], []
    for n in range(40+period):
        if not n:
            one_bit.append(0)
            two_bits.append(0)
            continue
        p1, p2 = 0, 0
        for i, phase in enumerate((0,6,12)):
            past1 = outside(n,-1,phase)
            past2 = outside(n-1,-2,phase) | (outside(n-1,-1,phase) << 1)
            for offset in offsets[4*i:4*i+4]:
                p1 |= past1 << offset
                p2 |= past2 << offset
        one_bit.append(p1)
        two_bits.append(p2)

    seen, last_deficient = {}, [0,0,0]
    n = ix = 1
    while True:
        if ix == 40:
            key = previous, current
            if key in seen:
                assert (seen[key], n) == (5240, 42603640)
                assert last_deficient == [42231841, 41776618, 21]
                break
            seen[key] = n
        folded = current ^ (current >> stride)
        folded ^= folded >> (2*stride)
        mixed = (folded | (folded >> (4*stride)) | (folded >> (8*stride))) & lane
        if not mixed & (whites if n%2==0 else lane^whites):
            last_deficient[0] = n
        if not mixed & (whites if n%2 else lane^whites):
            last_deficient[1] = n
        if not mixed:
            last_deficient[2] = n
        previous, current = current, (current ^ ((current << 1) | one_bit[ix]
                                     | (previous << 2) | two_bits[ix])) & keep
        n += 1
        ix += 1
        if ix == 40+period:
            ix = 40


def main():
    parser = argparse.ArgumentParser(description="Replay saved Rule 30 inputs.")
    parser.add_argument("--deep-six-ten", action="store_true",
                        help="also replay the long archived 12-schedule cycle")
    args = parser.parse_args()
    verify_uniform_mask_bound()
    print("§82 passed | 256 weights, 3899 states, all 67108864 drivers")
    verify_moving_twelve_loops()
    print("§90 passed | 14- and 20-edge profile returns")
    verify_controls()
    print("§§67,105 passed | two 38-bit controls, invariant sets of 62 and 35")
    verify_mixed()
    print("§§102,106 passed | 91 states, 78-state core, two paths, 18 widths")
    if args.deep_six_ten:
        verify_six_ten_affine_obstruction()
        print("§89 passed | 12 schedules, depths 5240 and 42603640, joint cutoff 21")


if __name__ == "__main__":
    main()
