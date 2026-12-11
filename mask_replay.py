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
    assert min(h[:-1])>0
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


def forced_right_step(row: int, center: int) -> int:
    """Bit k is site k+1; caller prescribes the center bit for this step."""
    return (row << 1) ^ (row | (row >> 1)) ^ center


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


def local(left: int, center: int, right: int) -> int:
    return (30 >> (4 * left + 2 * center + right)) & 1


def periodic_row_step(row: int, width: int) -> int:
    """A spatially periodic configuration, for exact countermodels only."""
    out = 0
    for j in range(width):
        out |= local((row >> ((j - 1) % width)) & 1,
                     (row >> j) & 1,
                     (row >> ((j + 1) % width)) & 1) << j
    return out


def five_step_edges(driver: tuple[int, ...]) -> list[dict[int, set[int]]]:
    """64 six-site states. Each labelled edge has its exact five high input bits."""
    edges = [{} for _ in range(64)]
    for initial in range(2048):
        row = initial
        label = 0
        for g in driver:
            label = (label << 1) | ((1 - g) & row & 1)
            row = forced_right_step(row, g)
        edges[initial % 64].setdefault(row % 64, set()).add(label)
    return edges


def verify_five_phase_limits() -> None:
    five = [7, 25, 14, 19, 28]
    # The 15-bit inputs in the notebook are in increasing *negative* depth.
    depths = [23160, 21445, 7725, 29033, 2895]
    ring15 = [sum(((z >> ((-j - 1) % 15)) & 1) << j for j in range(15))
              for z in depths]
    for width, ring in ((5, five), (15, ring15)):
        assert [periodic_row_step(z, width) for z in ring] == ring[1:] + ring[:1]
    assert all((x & 1) == (y & 1) for x, y in zip(five, ring15))
    assert all(((1 - (v & 1)) & (v >> 1)) == 0 for v in ring15)
    universe = set(range(64))
    cached = {}

    def graph_for(driver):
        if driver not in cached:
            cached[driver] = five_step_edges(driver)
        return cached[driver]

    for width, ring in ((5, five), (15, ring15)):
        for j in range(width):
            for start in range(5):
                future = ring[start:] + ring[:start]
                driver = tuple((v >> j) & 1 for v in future)
                mask = sum(((1 - g) & (v >> ((j + 1) % width))) << (4 - i)
                           for i, (v, g) in enumerate(zip(future, driver)))
                graph = graph_for(driver)
                matching = [{b for b, labels in row.items() if mask in labels}
                            for row in graph]
                states = set(universe)
                while True:
                    kept = {a for a in states if matching[a] & states}
                    if kept == states:
                        break
                    states = kept
                # For the 15-ring keep only states with an indefinite past as well.
                if width == 15:
                    while True:
                        reached = set().union(*(matching[a] for a in states)) & states
                        if reached == states:
                            break
                        states = reached
                expected = sum(((future[0] >> ((j + k) % width)) & 1) << (k - 1)
                               for k in (1, 2))
                assert {a % 4 for a in states} == {expected}

    edges = graph_for(tuple(x & 1 for x in five))
    graph = {a: set(row) for a, row in enumerate(edges)}
    components = sorted(cyclic_components(graph), key=len)
    assert list(map(len, components)) == [1, 33] and components[0] == {51}
    recurrent = components[1]
    assert all(graph[a] <= recurrent for a in recurrent)
    assert edges[51][51] == {4}
    for label, expected in [(1, False), (4, False), (0, True)]:
        current = set(recurrent)
        for _ in range(len(recurrent)):
            current = {b for a in current for b, values in edges[a].items()
                       if label in values and b in recurrent}
        assert bool(current) == expected
    assert all(5 not in labels for a in range(64) for labels in edges[a].values())
    current = set(range(64))
    for _ in range(64):
        current = {b for a in current for b, labels in edges[a].items() if 1 in labels}
    assert not current
    current = set(recurrent)
    for _ in range(4):
        current = {b for a in current for b, labels in edges[a].items() if 4 in labels and b in recurrent}
    assert not current


def verify_fifteen_wave_front():
    """Literal inverse local enumeration for the finite-positive-ray theorem."""
    from itertools import product
    from collections import defaultdict

    q = (23160, 21445, 7725, 29033, 2895)
    def background(j):
        return (q[0] >> ((-j - 1) % 15)) & 1

    def local(l, c, r):
        return (30 >> (4*l + 2*c + r)) & 1

    for t in range(5):
        for j in range(15):
            assert (q[t] >> ((-j - 1) % 15)) & 1 == background(j + 3*t)
            x = [background(j + 3*t + d) for d in (-1, 0, 1)]
            assert local(*x) == background(j + 3*t + 3)
    for outer in product(range(2), repeat=3):
        row = [background(j) for j in range(1, 13)] + [1, *outer]
        for _ in range(6):
            row = [local(*z) for z in zip(row, row[1:], row[2:])]
        assert row == [1, 1, 0, 1]
    assert [background(j + 18) for j in range(7, 11)] == [1, 1, 0, 0]

    h = 10
    edges = defaultdict(set)
    nodes = {(r, x) for r in range(15) if r != 13
             for x in range(1 - background(r), 1 << h, 2)}
    for r in range(15):
        if r == 13:
            continue
        # If next sites j+1 through j+17 are all on the periodic background,
        # any right inverse cut state reconstructs the reference old site j.
        old = set()
        for a, b in product(range(2), repeat=2):
            for g in range(17, 0, -1):
                a, b = background(r + 3 + g) ^ (a | b), a
            old.add(a)
        assert old == {background(r)}
        for d in range(-1, 18):
            t = (r + 3 + d) % 15
            if t == 13:
                continue
            for y in range(1 - background(t), 1 << h, 2):
                # Desired output sites [j-1, j+d+h-1].
                out = [background(r + 3 + k) for k in range(-1, d)]
                out.extend((y >> i) & 1 for i in range(h))
                for a, b in product(range(2), repeat=2):
                    # u accumulates old sites in descending physical order.
                    u = [b, a]
                    for v in reversed(out):
                        a, b = v ^ (a | b), a
                        u.append(a)
                    if (u[-1], u[-2]) != (background(r-2), background(r-1)):
                        continue
                    if u[-3] == background(r):
                        continue
                    x = sum(u[-3-i] << i for i in range(h))
                    edges[r, x].add((d, t, y))
    assert (len(nodes), sum(map(len, edges.values()))) == (7168, 16016)
    live = nodes
    for rounds in range(37):
        good = {(v, (r, x)) for v in live for _, r, x in edges[v]
                if (r, x) in live}
        nxt = {v for v, _ in good} & {u for _, u in good}
        if nxt == live:
            break
        live = nxt
    assert rounds == 36
    assert live == {(1, 545), (4, 41), (4, 521),
                    (11, 230), (11, 358), (11, 870)}
    assert {d for v in live for d, r, x in edges[v] if (r, x) in live} == {4, 5, 7, 9}

    potential = {v: 0 for v in nodes}
    for rounds in range(34):
        nxt = potential.copy()
        for v in nodes:
            for d, r, x in edges[v]:
                nxt[r, x] = min(nxt[r, x], potential[v] + 2*d - 9)
        if potential == nxt:
            break
        potential = nxt
    assert rounds == 33
    assert (min(potential.values()), max(potential.values())) == (-279, 0)
    for v in nodes:
        assert all(potential[r, x] <= potential[v] + 2*d - 9 for d,r,x in edges[v])


def verify_fifteen_wave_capture() -> None:
    width = 18
    mask = (1 << width) - 1
    def background(j):
        return (23160 >> ((-j-1) % 15)) & 1
    def physical(z):
        return (z << 1) ^ (z | (z >> 1))

    # At inbound phase 13, the old sites j-9 through j-1 are reference.
    prefix = sum(background(4 + i) << i for i in range(9))
    def ingress(value):
        z = prefix | (value << 9)
        for _ in range(6):
            z = physical(z)
        return (z >> 6) & mask

    current = set(range(1, mask + 1, 2))
    lens = [len(current)]
    while True:
        image = {ingress(x | (u << width)) for x in current for u in range(8)}
        if image == current:
            break
        assert image < current
        current = image
        lens.append(len(current))
    assert lens == [131072, 3802, 788, 247, 93, 45, 28, 20, 17, 16]
    assert current == {903, 10823, 20199, 22343, 60199, 75015, 76199, 114311,
                       141895, 147271, 151271, 171591, 191271, 206087, 245383, 256807}
    driver = (1, 1, 0, 1, 0)
    # Front=4 at original temporal phase 3. White outputs at delays 1,4,6.
    for tail in range(8):
        ray = sum(background(j + 9) << (j-1) for j in (1, 2, 3)) | 8 | (tail << 4)
        white = []
        for t in range(7):
            g = driver[(t+3) % 5]
            if g == 0:
                white.append(ray & 1)
            ray = physical(ray) ^ g
        assert white == [0, 0, 1]

    visited = set(current)
    queue = sorted(visited)
    zero = {}
    for x in queue:
        zero[x] = set()
        for upper in range(32):
            z = x | (upper << width)
            nonzero = False
            for g in (0, 1, 1, 0, 1):
                nonzero |= bool((1-g) & z & 1)
                z = physical(z) ^ g
            nxt = z & mask
            if not nonzero:
                zero[x].add(nxt)
            if nxt not in visited:
                visited.add(nxt)
                queue.append(nxt)
    live = visited
    counts = [len(live)]
    while live:
        live = {x for x in live if zero[x] & live}
        counts.append(len(live))
    assert counts == [12770, 8064, 4028, 1980, 793, 189, 38, 13, 5, 1, 0]


def short_mixed_words():
    width=13
    mod=1<<width
    def push(states, driver):
        mask=[]
        for bit in map(int,driver):
            observed={(1-bit)*(v&1) for v in states}
            mask.append(str(next(iter(observed))) if len(observed)==1 else '?')
            states={((n<<1) ^ (n|(n>>1)) ^ bit) % mod
                    for v in states for n in (v,v+mod)}
        return states,''.join(mask)
    words=('11000000','10110000011000000')
    states=set(range(mod));sizes=[len(states)]
    while True:
        nxt=set().union(*(push(states,w)[0] for w in words))
        if nxt==states:break
        states=nxt;sizes.append(len(states))
    assert sizes == [8192,1401,952,835,782,728,686,674]
    assert [push(states,w)[1] for w in words] == ["00111111","00000111100111111"]


def check_mixed_depth():
    w = '111101100000010'
    initial = set(range(512))
    states = initial
    for _ in range(6):
        states, _ = nine_drive(states,w)
    end, profiles = nine_drive(states,w,True)
    assert len(states) == 38 and end == states and all(len(v) == 1 for v in profiles)
    u = ''.join(str(next(iter(v))) for v in profiles)
    assert u == '000001011111110'
    p = len(w)
    def as_int(word):return sum(int(b)<<j for j,b in enumerate(word))
    def rotate(v):return v>>1 | ((v&1)<<(p-1))
    root = (as_int(w),as_int(u))
    seen = {}
    pair = root
    while pair not in seen:
        seen[pair]=len(seen)
        a,b=pair
        pair = (rotate(a) ^ (a|b),a)
    assert (seen[pair],len(seen)-seen[pair])==(11,2145)
    pairs = {root}
    sizes=[]
    while pairs:
        sizes.append(len(pairs))
        next_pairs=set()
        for a,b in pairs:
            s=rotate(b)^a
            if s&b!=b:continue
            fixed=s&~b
            free=b
            while True:
                next_pairs.add((b,fixed|free))
                if not free:break
                free=(free-1)&b
        pairs=next_pairs
    assert sizes==[1,256,10944,23480,28349,23351,24727,26265,28297,23983,
                   17995,8172,5220,5640,1595,3872,2176,1440]


def cover(cylinders):
    """Represent a union of low-bit cylinders by a prefix-free cover."""
    kept = set()
    for x, width in sorted(cylinders, key=lambda item: item[1]):
        if any((x % (1 << k), k) in kept for k in range(width)):
            continue
        while width:
            high = 1 << (width - 1)
            sibling = (x ^ high, width)
            if sibling not in kept:
                break
            kept.remove(sibling)
            x %= high
            width -= 1
        kept.add((x, width))
    return frozenset(kept)


@lru_cache(None)
def preimage_word(y, width, wall):
    """Invert one positive ray step on a single finite output prefix."""
    if width == 0:
        return ((0, 0),)
    result = []
    for pair in range(4):
        x = pair << (width - 1)
        for j in range(width - 1, 0, -1):
            parent = ((y >> j) & 1) ^ bool((x >> j) & 3)
            x |= parent << (j - 1)
        if ((y & 1) ^ bool(x & 3)) == wall:
            result.append((x, width + 1))
    return result


def preimage(cylinders, wall):
    return cover({word for y, width in cylinders
                  for word in preimage_word(y, width, wall)})


def white_control_word():
    # Once the 184 whites have acted, there are at least 38 known bits.
    row = [int(j % 2 == 0) for j in range(38)]
    output = []
    for g in map(int, '1011011100001101000'):
        output.append((1 - g) * row[0])
        left = [g] + row[:-1]
        row = [a ^ (b | c) for a, b, c in zip(left, row, row[1:])]
    assert len(row) == 19
    assert sum(b << j for j, b in enumerate(row)) == 192425
    assert ''.join(map(str, output)) == '0000000000000000111'
    at_black = [1, 0, 1, 0, 1]
    first = [a ^ (b | c) for a, b, c in zip([1]+at_black,at_black,at_black[1:])]
    assert first[:3] == [0,0,1]


def verify_alternating_eight_returns():
    cylinders = {(1, 1)}
    counts = []
    for step in range(1, 58):
        cylinders = preimage(cylinders, step % 2)
        if step % 2 == 0:
            low = int(step % 8 == 0)
            cylinders = {(x, w) if w else (low, 1)
                         for x, w in cylinders if not w or x % 2 == low}
        if step % 8 == 0:
            counts.append((len(cylinders), max(w for _, w in cylinders)))
    assert counts == [(3, 5), (33, 13), (191, 21), (1032, 29),
                      (2655, 31), (3792, 37), (1689, 39)]
    assert not cylinders
    def evolve(n, duration):
        events = []
        for t in range(duration):
            if not t % 2 and n & 1:
                events.append(t)
            n = forced_right_step(n, t % 2)
        return n, events
    _, events = evolve(3837139, 57)
    assert events == list(range(0, 57, 8))


def verify_white_write_grammar():
    # All 17-white + 1-black inputs have a black within the first 14 sites.
    S = preimage({(0,14)}, 1)
    for _ in range(17):
        S = preimage(S,0)
    assert not S
    for n in range(2048):
        for _ in range(9):
            n = forced_right_step(n,1)
        assert n % 4 == 2
    white_control_word()
    # Same trap as the published reset paper, reproduced here for the new write word.
    states={192425}; todo=[192425]
    for v in todo:
        for e in range(16):
            n=v+(e<<19); obs=[]
            for g in (0,1,0,1):
                obs.append((1-g)*(n&1));n=forced_right_step(n,g)
            assert obs==[1,0,0,0]
            n%=1<<19
            if n not in states:
                states.add(n);todo.append(n)
    assert len(states)==29


if __name__ == '__main__':
    verify_uniform_mask_bound()
    print('§82: 3899 states, all 2^26 driver inequalities, unrestricted word potential')
    verify_five_phase_limits()
    print('§58: two rings; 25/75 phase-position tests; cyclic components 1 and 33')
    verify_fifteen_wave_front()
    print('§59: 7168 vertices, 16016 edges; displacement potential -279..0')
    verify_fifteen_wave_capture()
    print('§62: 16 ingress words; 12770 closure; no ten consecutive zero-label blocks')
    short_mixed_words()
    print('§78: invariant 674 states; exact masks for both words')
    check_mixed_depth()
    print('§63: pinned full trace; site-19 extension impossible at period 15')
    verify_white_write_grammar()
    print('§63: white-write grammar, all-ray contact bound and 29-state four-return trap')
    verify_alternating_eight_returns()
    print('§64: inverse depth-57 empty; seven eight-gaps attained by finite input 3837139')
