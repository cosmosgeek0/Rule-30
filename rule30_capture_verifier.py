#!/usr/bin/env python3
"""Independent finite certificates for the expanded white-wall capture chapter.

Run: python3 rule30_capture_verifier.py > capture_verification.json

Bit i of a ray integer denotes physical site i+1. Lists are physical
site 1, site 2, ... . Chronological controls have the earliest tick in
bit zero. Literal shrinking cones check every outer completion needed
for the nine-tick pinning and one-tick front rules. The eight canonical
capture cases use proved one-age criteria, not fitted finite tails.

This file uses only the standard library and imports no project files.
It supplements, and does not replace, rule30_inverse_verifier.py.
The infinite capture statements and the quantitative transfer require
the paper's mathematical arguments. This is not formal verification
or a proof of singleton center nonperiodicity.
"""
from itertools import product
import json

if not __debug__:
    raise SystemExit("Run without -O: this certificate uses assertions.")

RULE = (0, 1, 1, 1, 1, 0, 0, 0)


def local(a, b, c):
    return RULE[4*a + 2*b + c]


def shrinking(row, wall):
    return [local(wall if j == 0 else row[j-1], row[j], row[j+1])
            for j in range(len(row)-1)]


def finite_step(row, wall=0):
    return shrinking(row + [0, 0], wall)


def prefix_endpoint(row):
    correct = 0
    for j, bit in enumerate(row, 1):
        if bit != j % 2:
            break
        correct = j
    return correct if correct % 2 else correct - 1


def capture(row, L):
    if L % 2:
        return all(row[j-1] == j % 2 for j in range(1, L+1)), None
    if row[L-1]:
        return False, None
    r = next((r for r in range(1, len(row)-L+1) if row[L+r-1]), None)
    if r is None or r >= L:
        return False, r
    modulus = 1 << L
    formal = ((-1)**r * (1 << (r-1)) * pow(3, -1, modulus)) % modulus
    left = sum(row[j-1] << (L-1-j) for j in range(1, L))
    return left == formal, r


def finite_control(L):
    n = 1 << (L-1)
    reverse = []
    for _ in range(L):
        y = n >> 1
        bits = [0] * (y.bit_length()+2)
        for j in range(y.bit_length()-1, -1, -1):
            bits[j] = ((y >> j)&1) ^ (bits[j+1] | bits[j+2])
        old = sum(bit << j for j, bit in enumerate(bits))
        reverse.append((n&1) ^ ((old&1) | ((old>>1)&1)))
        n = old
    assert n == 0
    return sum(bit << j for j, bit in enumerate(reversed(reverse)))


def check():
    psi5 = lambda n: ((4*n) ^ ((2*n) | n)) & 31
    assert psi5(psi5(1)) == 19 and psi5(19) == 27 and psi5(27) == 19
    for outer in (0, 1):
        assert shrinking([0, 1, outer], 1) == [0, 1]
    for n in range(1 << 11):
        row = [(n >> j)&1 for j in range(11)]
        for _ in range(9):
            row = shrinking(row, 1)
        assert row == [0, 1]
    counts = {0: 0, 2: 0, 4: 0}
    for tail in product((0, 1), repeat=6):
        if tail[:2] == (0, 1):
            continue
        row = [1] + list(tail)
        assert prefix_endpoint(row) == 1
        after = shrinking(row, 0)
        predicted = 2*int(tail[:3] == (1,0,0))*(1+int(tail[3:5] == (0,1)))
        assert prefix_endpoint(after)-1 == predicted
        if predicted == 4:
            assert after[5] == 1
        counts[predicted] += 1
    expected = [(1,-1,0),(3,43,6),(5,-5,3),(11,59,6),
                (29,-197,8),(35,22311739,25),(85,-7249093,23),(251,697147,20)]
    center, full = [1], [1]
    for t in range(1,17):
        padded = [0,0]+full+[0,0]
        full = [local(padded[j],padded[j+1],padded[j+2]) for j in range(len(padded)-2)]
        center.append(full[t])
    cases = []
    for L, (W, N, h_expected) in enumerate(expected, 1):
        assert finite_control(L) == W
        row = [0]*(L-1)+[1]
        observations, fronts, captured_r, h = [], [], None, None
        limit = L-1+9*(L//2)
        for t in range(limit+1):
            if t >= L-1:
                fronts.append(prefix_endpoint(row))
            hit, r = capture(row, L)
            if hit:
                h, captured_r = t, r
                break
            observations.append(row[L-1])
            row = finite_step(row)
        assert h == h_expected
        value = sum(bit << t for t, bit in enumerate(observations)) - (L%2)*(1<<h)
        assert value == N
        assert all(((N >> t)&1) == center[t] for t in range(2*L))
        assert ((N >> (2*L))&1) != center[2*L]
        k, g = h-(L-1), 2*L-h
        assert fronts[0] == 1
        increments = [y-x for x,y in zip(fronts,fronts[1:])]
        assert all(d in (0,2,4) for d in increments)
        S = fronts[-1]-1-k
        if L%2:
            epsilon = fronts[-1]-L
            assert epsilon in (0,2) and g == 2+S-epsilon
        elif captured_r >= 2:
            J = L-captured_r
            assert g == 2+S+captured_r+int(J%2 == 0)
        else:
            epsilon = fronts[-1]-L
            assert epsilon in (1,3) and g == 2+S-epsilon
        prefix_time = h
        if not L%2:
            while prefix_endpoint(row) < L+1:
                row = finite_step(row)
                prefix_time += 1
            assert prefix_time == h+captured_r-1
        cases.append({'L':L,'W':W,'N':N,'h':h,'g':g,'k':k,
                      'r_at_capture':captured_r,'front_at_capture':fronts[-1],
                      'front_surplus':S,'checkerboard_capture_time':prefix_time})
    return {'status':'All stated finite capture certificates passed.',
            'scope':'Not a singleton nonperiodicity proof or formal verification.',
            'arrival_low5_cycle':[19,27], 'black_wall_inputs':2048,'front_local_cases':sum(counts.values()),
            'front_increment_counts':counts,'existing_eight_cases':cases}


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
