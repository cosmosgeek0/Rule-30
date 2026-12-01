#!/usr/bin/env python3
"""Essential finite certificates for the Rule 30 inverse-transducer paper.

Run with ordinary Python 3 (no third-party modules or data files):
    python3 rule30_inverse_verifier.py > verification.json

Conventions:
* RULE is indexed by 4*left + 2*center + right.
* Collision-graph cut words are written physical-left to physical-right;
  their newest symbol is appended on the right (the integer's low bit).
* Positive-ray integers put physical site +1 in bit 0. Their finite zero
  exterior is used only in the explicitly finite backward examples.
* Moving-left-edge integers put the black leftmost site in bit 0, with
  zero at all negative indices. This evolution is triangular.
* Inverse scan quotient classes are A=00, B=01, C={10,11}. The resetting
  words below reset these CLASSES, not necessarily the raw pair immediately.

This program exhausts the finite local certificates stated in the paper.
The paper separately proves how these imply the unbounded-period, uniform
patch, and unbounded-prefix results. This is not a formal proof checker and
does not establish nonperiodicity of the singleton center or win a prize.
No archived project verifier or other local analysis file is imported.
"""
from collections import Counter, deque
from itertools import product
import hashlib
import json

if not __debug__:
    raise SystemExit("Run without -O: this certificate uses assertions.")

RULE = (0, 1, 1, 1, 1, 0, 0, 0)


def local(left, center, right):
    return RULE[4 * left + 2 * center + right]


def cone(word, width):
    """Literal central cone of odd width, with high bit physically left."""
    assert width % 2 == 1
    row = [(word >> j) & 1 for j in range(width - 1, -1, -1)]
    while len(row) > 1:
        row = [local(row[j], row[j + 1], row[j + 2])
               for j in range(len(row) - 2)]
    return row[0]


def swap(state):
    u, v, r, s = state
    return v, u, s, r


def cyclic_components(adj):
    """Iterative Kosaraju on the entire supplied directed graph."""
    nodes = sorted(adj)
    reverse = {v: [] for v in nodes}
    for v in nodes:
        for w, _, _ in adj[v]:
            reverse[w].append(v)
    seen, finish = set(), []
    for root in nodes:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, 0)]
        while stack:
            v, i = stack[-1]
            if i == len(adj[v]):
                finish.append(v)
                stack.pop()
                continue
            stack[-1] = (v, i + 1)
            w = adj[v][i][0]
            if w not in seen:
                seen.add(w)
                stack.append((w, 0))
    seen.clear()
    result = []
    for root in reversed(finish):
        if root in seen:
            continue
        group = {root}
        seen.add(root)
        stack = [root]
        while stack:
            v = stack.pop()
            for w in reverse[v]:
                if w not in seen:
                    seen.add(w)
                    group.add(w)
                    stack.append(w)
        if len(group) > 1 or any(w == root for w, _, _ in adj[root]):
            result.append(group)
    return result


def valid_cut(word, width, residue):
    trailing = 0
    while trailing < width and (word >> trailing) & 1:
        trailing += 1
    return trailing == width or residue == trailing % 3


def collision_graph(k):
    width, mask = 2 * k, (1 << (2 * k)) - 1
    cuts = [(u, r) for u in range(1 << width) for r in range(3)
            if valid_cut(u, width, r)]
    states = [(u, v, r, s) for u, r in cuts for v, s in cuts if u != v]
    outputs = [cone(w, width + 1) for w in range(1 << (width + 1))]
    adj = {v: [] for v in states}
    for state in states:
        u, v, r, s = state
        for a, b in product((0, 1), repeat=2):
            if (a == 0 and r == 1) or (b == 0 and s == 1):
                continue
            uu, vv = 2 * u + a, 2 * v + b
            if outputs[uu] != outputs[vv] or (uu & mask) == (vv & mask):
                continue
            target = (uu & mask, vv & mask,
                      (r + 1) % 3 if a else 0,
                      (s + 1) % 3 if b else 0)
            assert target in adj
            parity = int(a == 0 and r == 2) ^ int(b == 0 and s == 2)
            adj[state].append((target, parity, (a, b)))
    return adj


def check_collision_graph(k):
    expected = {
        1: Counter({(3, 3, False): 2}),
        2: Counter({(3, 3, False): 2, (10, 12, False): 2,
                    (8, 8, True): 1}),
        3: Counter({(3, 3, False): 8, (8, 8, False): 2,
                    (14, 16, False): 2, (8, 8, True): 1,
                    (26, 30, True): 1}),
    }
    U, V = (27, 63, 2, 2), (31, 59, 2, 2)
    W, Z = swap(V), swap(U)
    X, Y = '1000011111', '1111111011'
    expected_paths = {
        (U, U, '011', '111', 1), (U, V, X, Y, 0),
        (V, Z, '111', '011', 1), (V, W, Y, X, 0),
        (W, U, '011', '111', 1), (W, V, X, Y, 0),
        (Z, Z, '111', '011', 1), (Z, W, Y, X, 0),
    }
    adj, census, paths, potential_data = collision_graph(k), [], [], []
    for group in cyclic_components(adj):
        internal = {u: [(v, e, ab) for v, e, ab in adj[u] if v in group]
                    for u in sorted(group)}
        swap_invariant = {swap(u) for u in group} == group
        edge_count = sum(len(edges) for edges in internal.values())
        census.append((len(group), edge_count, swap_invariant))
        if len(group) == 8:
            # Every reported eight-vertex component is an actual simple cycle.
            assert all(len(edges) == 1 for edges in internal.values())
            indegree = Counter(v for edges in internal.values() for v, _, _ in edges)
            assert all(indegree[v] == 1 for v in group)
        if len(group) != 26:
            continue
        assert k == 3 and swap_invariant and edge_count == 30
        potential = {min(group): 0}
        queue = deque(potential)
        while queue:
            u = queue.popleft()
            for v, e, _ in internal[u]:
                value = e ^ 1 ^ potential[u]
                if v in potential:
                    assert potential[v] == value
                else:
                    potential[v] = value
                    queue.append(v)
        assert len(potential) == 26
        assert all(potential[u] == potential[swap(u)] for u in group)
        assert all(e == (1 ^ potential[u] ^ potential[v])
                   for u in group for v, e, _ in internal[u])
        branches = {u for u in group if len(internal[u]) > 1}
        assert branches == {U, V, W, Z}
        for u in sorted(branches):
            for v, e, (a, b) in internal[u]:
                first, second, parity = str(a), str(b), e
                visited = {u}
                while v not in branches:
                    assert v not in visited and len(internal[v]) == 1
                    visited.add(v)
                    w, ee, (aa, bb) = internal[v][0]
                    first, second = first + str(aa), second + str(bb)
                    parity ^= ee
                    v = w
                paths.append((u, v, first, second, parity))
        assert set(paths) == expected_paths and len(paths) == 8
        potential_data = [(u, potential[u]) for u in sorted(group)]
    assert Counter(census) == expected[k]
    assert len(adj) == {1: 24, 2: 300, 3: 4284}[k]
    return {'k': k, 'states': len(adj), 'cyclic_components': sorted(census),
            'branch_paths': sorted(paths), 'parity_potential': potential_data}


def check_low_eight():
    # Cross-check the packed moving-frame update against literal local cells.
    def literal(word):
        bits = [(word >> i) & 1 for i in range(8)]
        return sum(local(bits[i-2] if i >= 2 else 0,
                         bits[i-1] if i >= 1 else 0, bits[i]) << i
                   for i in range(8))

    for word in range(256):
        assert literal(word) == ((4 * word) ^ ((2 * word) | word)) & 255
    image = set(range(1, 256, 2))
    images = [sorted(image)]
    for _ in range(8):
        image = {literal(word) for word in image}
        images.append(sorted(image))
    sizes = list(map(len, images))
    assert sizes == [128, 47, 23, 15, 10, 6, 4, 3, 2]
    assert image == {19, 123} and literal(19) == 123 and literal(123) == 19
    transitions = {0: (0, 2, 2), 1: (2, 0, 1)}  # quotient classes A,B,C
    quotient = lambda a, b: 2 if a else b
    for symbol, a, b in product((0, 1), repeat=3):
        emitted = symbol ^ (a | b)
        new_class = quotient(emitted, a)
        assert new_class == transitions[symbol][quotient(a, b)]
        assert emitted == int(new_class == 2)
    resets = {}
    for word in ('010', '011110'):
        state_set = {0, 1, 2}
        for symbol in word:
            state_set = {transitions[int(symbol)][s] for s in state_set}
        assert len(state_set) == 1
        resets[word] = sorted(state_set)
    assert '010' in format(19, '08b')[::-1]
    assert '011110' in format(123, '08b')[::-1]
    return {'image_sizes': sizes, 'image_sets': images,
            'final_swap': [[19, 123], [123, 19]], 'quotient_resets': resets}


STATES_S = (
    103, 407, 679, 871, 1191, 1431, 1639, 1703, 2215, 2727,
    3175, 3479, 3495, 3687, 3751, 4055, 4199, 4263, 4503,
    4775, 4967, 5015, 5287, 5527, 5735, 5799, 6055, 6247,
    6311, 6567, 6823, 7063, 7271, 7591, 7783, 7847, 8039)
EVENT_WORDS = {(0, 0): '001111', (0, 1): '011010',
               (1, 0): '010111', (1, 1): '000010'}


def low_bits(n, width):
    return [(n >> j) & 1 for j in range(width)]


def as_integer(bits):
    return sum(bit << j for j, bit in enumerate(bits))


def ray_cone_step(bits, wall):
    """Retain only exact outputs, dropping the unknown outermost cell."""
    return [local(wall if j == 0 else bits[j - 1], bits[j], bits[j + 1])
            for j in range(len(bits) - 1)]


def finite_ray_step(n, wall):
    return as_integer(ray_cone_step(low_bits(n, max(1, n.bit_length()) + 2), wall))


def check_event_closure():
    discovered, queue, edges = {4055}, deque([4055]), {}
    counts = Counter()
    sources_by_label = Counter()
    while queue:
        source = queue.popleft()
        assert source & 63 in (23, 39)
        label = int((source & 63) == 23)
        duration = 6 if label else 10
        sources_by_label[label] += 1
        targets = set()
        for high in range(1 << duration):
            bits = low_bits(source + (high << 13), 13 + duration)
            observations = []
            for t in range(duration):
                if t % 2 == 0:
                    assert bits[0] == int(t == 0)
                observations.append(bits[5])  # physical site +6, before update
                bits = ray_cone_step(bits, t % 2)
            assert len(bits) == 13 and bits[0] == 1
            target = as_integer(bits)
            assert target & 63 in (23, 39)
            pair = label, int((target & 63) == 23)
            assert ''.join(map(str, observations[-6:])) == EVENT_WORDS[pair]
            counts[pair] += 1
            targets.add(target)
        edges[source] = targets
        for target in sorted(targets - discovered):
            discovered.add(target)
            queue.append(target)
    assert tuple(sorted(discovered)) == STATES_S
    assert sources_by_label == Counter({0: 29, 1: 8})
    assert counts == Counter({(0, 0): 26624, (0, 1): 3072,
                              (1, 0): 448, (1, 1): 64})
    assert sum(counts.values()) == 30208
    assert all(target in discovered for targets in edges.values() for target in targets)
    encoded = ';'.join(str(x) + ':' + ','.join(map(str, sorted(edges[x])))
                       for x in sorted(edges)).encode()
    digest = hashlib.sha256(encoded).hexdigest()
    assert digest == 'a50139f6335ffe61eb433dd56253d0c09d2c2ae1a330264bdde8c87b69ddc2d5'
    return {'states': list(STATES_S), 'state_count': len(STATES_S),
            'sources_by_label': dict(sorted(sources_by_label.items())),
            'completions': sum(counts.values()),
            'branch_counts': [[list(pair), counts[pair]] for pair in sorted(counts)],
            'site6_words': [[list(pair), EVENT_WORDS[pair]] for pair in sorted(EVENT_WORDS)],
            'edge_sha256': digest}


def inverse_u(n):
    bits = [0] * (n.bit_length() + 2)
    for j in range(n.bit_length() - 1, -1, -1):
        bits[j] = ((n >> j) & 1) ^ (bits[j + 1] | bits[j + 2])
    result = as_integer(bits)
    assert result ^ ((result >> 1) | (result >> 2)) == n
    return result


def previous_finite(n):
    old = inverse_u(n >> 1)
    wall = (n & 1) ^ ((old & 1) | ((old >> 1) & 1))
    assert finite_ray_step(old, wall) == n
    return old, wall


def cascade_tick(state, symbol):
    new_state = []
    for a, b in state:
        symbol ^= a | b
        new_state.append((symbol, a))
    return tuple(new_state)


def ones_state(count, layers=10):
    state = ((0, 0),) * layers
    for _ in range(count):
        state = cascade_tick(state, 1)
    return state


def check_backward_histories():
    state3 = tuple((0, 0) if j % 2 == 0 else (1, 1) for j in range(10))
    assert ones_state(3) == state3 == ones_state(15)
    assert ones_state(5) == ones_state(17) and ones_state(7) == ones_state(19)
    bases = []
    for m, duration, initial, residue, current in (
            (8, 10, 243815, 6247, 267887463),
            (10, 6, 14922135, 4503, 1073193831)):
        assert current == 500583 + ((1 << m) - 1) * (1 << 20)
        assert current % (1 << 18) == 238439 and current % 8192 == 871
        run, reverse_drivers = current, []
        for _ in range(duration):
            run, driver = previous_finite(run)
            reverse_drivers.append(driver)
        drivers = list(reversed(reverse_drivers))
        assert run == initial and run % 8192 == residue and residue in STATES_S
        assert drivers == [t % 2 for t in range(duration)]
        events, run = [], initial
        for t in range(duration + 1):
            if t % 2 == 0 and run & 1:
                events.append(t)
            if t < duration:
                run = finite_ray_step(run, drivers[t])
        assert run == current and events == [0, duration]
        # Tie the cascade convention to complete finite U-inversions.
        state, decoded = ((0, 0),) * 10, [0] * 10
        for bit in map(int, format(current, 'b')):
            state = cascade_tick(state, bit)
            decoded = [2 * n + layer[0] for n, layer in zip(decoded, state)]
        direct = current
        for layer in range(10):
            direct = inverse_u(direct)
            assert decoded[layer] == direct
        bases.append({'m': m, 'duration': duration, 'initial': initial,
                      'initial_residue': residue, 'current': current,
                      'drivers': ''.join(map(str, drivers)), 'events': events})
    assert ones_state(3, 1) == ((0, 0),)
    outputs = []
    suffix = low_bits(6, 12)[::-1]  # nine zeroes, then 110, high-to-low
    assert ''.join(map(str, suffix)) == '000000000110'
    for m in range(3):
        state = ones_state(m, 1)
        for bit in suffix:
            state = cascade_tick(state, bit)
        Rm = 407 + (1 << 18) * ((1 << m) - 1)
        assert Rm % 8192 == 407 and (Rm >> 6) == 6 + (1 << 12) * ((1 << m) - 1)
        assert state[0][0] == inverse_u(Rm >> 6) & 1
        outputs.append(state[0][0])
    assert outputs == [1, 0, 0]
    return {'cascade_state3_equals_state15': state3,
            'cascade_period_after_third_one': 12, 'base_histories': bases,
            'Rm_inverse_low_bit_by_m_mod3': outputs}


SHARPNESS_START = (0, 25, 0, 1)
SHARPNESS_WORDS = {
    'A': ('00000011111000111000000000', '11011101101111111100011001'),
    'B': ('0000001110110000110111011101100000000',
          '1101110111011111000000111011000011001'),
    'R': ('000000111011000011001', '110111011101100000000'),
}


def ring_step(row):
    n = len(row)
    return [local(row[(j - 1) % n], row[j], row[(j + 1) % n])
            for j in range(n)]


def least_dyadic_period(row):
    n = len(row)
    assert n > 0 and n & (n - 1) == 0
    while n > 1 and row[:n // 2] == row[n // 2:n]:
        n //= 2
    return n


def periodic_predecessors(row):
    n, answers = len(row), []
    for initial in product((0, 1), repeat=2):
        a, b = initial
        predecessor = [0] * n
        for j in range(n - 1, -1, -1):
            emitted = row[j] ^ (a | b)
            predecessor[(j - 1) % n] = emitted
            a, b = emitted, a
        if (a, b) == initial:
            assert ring_step(predecessor) == row
            answers.append(predecessor)
    assert len({tuple(x) for x in answers}) == len(answers)
    return answers


def check_sharpness():
    paths = {}
    for name, (first, second) in SHARPNESS_WORDS.items():
        assert len(first) == len(second)
        state, parity = SHARPNESS_START, 0
        for a, b in zip(map(int, first), map(int, second)):
            u, v, r, s = state
            assert not ((a == 0 and r == 1) or (b == 0 and s == 1))
            assert cone(2 * u + a, 9) == cone(2 * v + b, 9)
            uu, vv = (2 * u + a) & 255, (2 * v + b) & 255
            assert uu != vv
            parity ^= int(a == 0 and r == 2) ^ int(b == 0 and s == 2)
            state = uu, vv, (r + 1) % 3 if a else 0, (s + 1) % 3 if b else 0
        assert state == (swap(SHARPNESS_START) if name == 'R' else SHARPNESS_START)
        assert parity == int(name == 'R')
        assert len(first) == {'A': 26, 'B': 37, 'R': 21}[name]
        paths[name] = {'length': len(first), 'endpoint': state, 'parity': parity}
    assert sum(path['length'] for path in paths.values()) == 84
    P = 1024
    b = 19 * (P - 21) % 26
    a, remainder = divmod(P - 21 - 37 * b, 26)
    assert remainder == 0 and (a, b) == (3, 25)
    q0 = SHARPNESS_WORDS['A'][0] * a + SHARPNESS_WORDS['B'][0] * b + SHARPNESS_WORDS['R'][0]
    q1 = SHARPNESS_WORDS['A'][1] * a + SHARPNESS_WORDS['B'][1] * b + SHARPNESS_WORDS['R'][1]
    assert len(q0) == len(q1) == P
    C = list(map(int, q0 + q1))
    images = [C]
    for _ in range(4):
        images.append(ring_step(images[-1]))
    periods = [least_dyadic_period(row) for row in images]
    assert periods == [2048, 2048, 2048, 2048, 1024]
    assert images[-1][:P] == images[-1][P:]
    assert periodic_predecessors(C) == []
    doubled = periodic_predecessors(C + C)
    assert len(doubled) == 2
    assert all(least_dyadic_period(row) == 4096 for row in doubled)
    return {'paths': paths, 'checked_path_letters': 84,
            'instance': {'P': P, 'a': a, 'b': b,
                         'forward_periods_C_to_F4C': periods,
                         'doubled_predecessor_period': 4096,
                         'number_of_doubled_predecessors': 2}}


def main():
    for left, center, right in product((0, 1), repeat=3):
        assert local(left, center, right) == left ^ (center | right)
    result = {
        'status': 'All stated finite certificate assertions passed.',
        'scope': 'Not a singleton nonperiodicity proof, prize claim, or formal verification.',
        'collision_graphs': [check_collision_graph(k) for k in (1, 2, 3)],
        'low_eight_synchronization': check_low_eight(),
        'width13_return_certificate': check_event_closure(),
        'finite_backward_histories': check_backward_histories(),
        'four_tick_sharpness': check_sharpness(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
