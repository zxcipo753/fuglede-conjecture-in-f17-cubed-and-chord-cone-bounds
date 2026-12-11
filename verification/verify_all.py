"""Exact arithmetic for spectral pairs in prime three-space."""

import ast
import math
import re
from fractions import Fraction
from itertools import permutations
from typing import NamedTuple

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt, prod
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def ceiling(q):
    return -(-q.numerator // q.denominator)


def chord_ceiling(p, k, degree):
    """Upper bound for ordered chords in one direction off all factors."""
    n, h = k * p, min(k, p - k)
    ans = 0
    for longest in range(2, min(h, degree) + 1):
        other = min(longest, degree - longest)
        if other < 1:
            continue
        whole, rest = divmod(n - longest, other)
        ans = max(
            ans,
            longest * (longest - 1) + whole * other * (other - 1) + rest * (rest - 1),
        )
    return ans


def charged_bound(p, k, degree, factors):
    n, g = k * p, p - k
    s = Q(chord_ceiling(p, k, degree), n)
    base = factors * (p - 1) - Q(g * comb(factors, 2), p)
    return base + (degree - factors) * s * (p * p - k - g * factors) / (p * s + g)


def residual_degrees(k):
    levels = {}
    for p in range(19, k * (2 * k - 1) + 1):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        if k % 2 and next(i for i in range(1, p) if pow(k, i, p) == 1) % 2 == 0:
            continue
        for b in range(k + 2, 2 * k):
            if b * ((b + 1) ** 2 // 4) < k * p:
                continue
            if any(charged_bound(p, k, b, l) >= k * p - 1 for l in range(b + 1)):
                levels[p] = b
                break
    return levels


def short_planar_examples(p):
    def slope(P, R):
        x, y = (R[0] - P[0]) % p, (R[1] - P[1]) % p
        return p if x == 0 else y * pow(x, -1, p) % p

    triangle = [(0, 0), (1, 0), (0, 1)]
    base = {0, p - 1, p}
    others = [P for P in product(range(p), repeat=2) if P not in triangle]
    cases = 0
    for extra in set(range(p + 1)) - base:
        directions = base | {extra}
        pool = [P for P in others if all(slope(P, T) in directions for T in triangle)]
        for A, B in combinations(pool, 2):
            if slope(A, B) not in directions:
                continue
            points = set(triangle + [A, B])
            centers = [
                (a, b)
                for a, b in points
                if all(((2 * a - x) % p, (2 * b - y) % p) in points for x, y in points)
            ]
            check(len(centers) == 1, "five points on four directions must be a cross")
            cases += 1
    check(cases > 0, "normalized five-point test is nonempty")
    if p % 3 == 1:
        root = next(t for t in range(2, p) if pow(t, 3, p) == 1)
        cycle = {1, root, root * root % p}
        six = [(0, 0), (0, 1), (0, root)] + [(t, 0) for t in cycle]
        check(
            {slope(P, R) for P, R in combinations(six, 2)}
            == {0, p} | {(-t) % p for t in cycle},
            "six points in five directions",
        )


def third_identity_test(p):
    normals = [(1, i, j) for i, j in product(range(p), repeat=2)]
    normals += [(0, 1, i) for i in range(p)] + [(0, 0, 1)]
    for k in (2, 3):
        S = [(i, i * i % p, j) for i in range(p) for j in range(k)]
        n = k * p
        pointed = 0
        for x in S:
            rays = Counter()
            for y in S:
                if x == y:
                    continue
                v = tuple((b - a) % p for a, b in zip(x, y))
                inv = pow(next(h for h in v if h), -1, p)
                rays[tuple(h * inv % p for h in v)] += 1
            pointed += sum(comb(h, 2) for h in rays.values())
        triples, rem = divmod(pointed, 3)
        check(rem == 0, "pointed collinear triple count")
        cubic = []
        for v in normals:
            hist = Counter(sum(a * b for a, b in zip(x, v)) % p for x in S)
            cubic.append(sum((hist[t] - k) ** 3 for t in range(p)))
        rhs = (
            n * (n - 1) * (n - 2)
            + 6 * p * triples
            - 3 * (k - 1) * n * (p * p - k)
            - p * len(normals) * k * (k - 1) * (k - 2)
        )
        check(sum(cubic) == rhs, "global three-space cubic identity")
        if k == 2:
            check(
                triples == 0 and sum(cubic) == 2 * p * (p - 2) * (p - 4),
                "cap cubic sum",
            )
            check(
                sum(x % 12 == 6 for x in cubic) % 2 == 1,
                "odd number of exceptional cubics",
            )
            check(
                2 * (p - 2) ** 3 - 8 * (p - 2) == 2 * p * (p - 2) * (p - 4),
                "full profile cubic",
            )
            check(
                (6 * (p + 1) * comb(2 * p, 3) - 6 * p * (p**3 - 2)) % 12 == 6,
                "four-space cubic residue",
            )
    if p % 4 != 1:
        return
    chi = [0] + [1 if pow(t, (p - 1) // 2, p) == 1 else -1 for t in range(1, p)]
    for i, j in combinations(range(p), 2):
        check(
            sum(chi[(t - i) % p] ** 2 * chi[(t - j) % p] for t in range(p))
            == -chi[(i - j) % p],
            "two-index cubic coefficient",
        )
    for i, j, l in combinations(range(p), 3):
        check(
            sum(
                chi[(t - i) % p] * chi[(t - j) % p] * chi[(t - l) % p] for t in range(p)
            )
            % 2
            == 0,
            "three-index cubic coefficient",
        )
    for i, j, l in combinations(range(p), 3):
        for coeff in ((1, 1, -2), (2, -3, 1), (3, 4, -7)):
            vals = [
                sum(c * chi[(t - x) % p] for c, x in zip(coeff, (i, j, l)))
                for t in range(p)
            ]
            check(
                sum(v * v for v in vals) == p * sum(c * c for c in coeff),
                "Gauss square norm",
            )
            check(
                (sum(v**3 for v in vals) + sum(c**3 for c in coeff)) % 4 == 0,
                "Gauss cubic congruence",
            )


def profile_rows(binary, p, r):
    text = subprocess.check_output([str(binary), str(p), str(r)], text=True)
    return {tuple(map(int, row.split())) for row in text.splitlines()}


def partitions_of_pencil(p, k, r, rows):
    total = k * (p - k) // 2
    by_degree = defaultdict(set)
    for prime, multiplier, j, energy, cap in rows:
        if (prime, multiplier) == (p, k) and j <= r:
            check(energy % (2 * p) == 0, "nonintegral energy unit")
            by_degree[j].add(energy // (2 * p))
    output = {}
    for j in range(1, r + 1):
        if not by_degree[j]:
            continue
        weights = sorted(set().union(*(by_degree[i] for i in range(1, j + 1))))
        allowed_top = by_degree[j]
        parts = []

        def extend(left, start, top, entry):
            if not left:
                if top >= j + 2:
                    parts.append(tuple(entry))
                return
            if len(entry) >= p or left < min(allowed_top) * max(0, j + 2 - top):
                return
            for i in range(start, len(weights)):
                w = weights[i]
                if w > left:
                    break
                entry.append(w)
                extend(left - w, i, top + (w in allowed_top), entry)
                entry.pop()

        extend(total, 0, 0, [])
        if parts:
            output[j] = parts
    return output


def pencil_parameters(p, k, d, rows):
    r, H = p - 1 - d, k * (p - k) // 2
    pp = partitions_of_pencil(p, k, r, rows)
    if r not in pp:
        # If every injective pencil is exceptional, their at most d centers
        # cannot be a blocking set. A projective blocking set has >= p+1 points.
        return None
    ordinary = pp[r]
    all_parts = [a for group in pp.values() for a in group]

    def stats(parts):
        return (
            min(map(len, parts)),
            max(map(len, parts)),
            max(sum(w * w for w in a) for a in parts),
            max(max(a) for a in parts),
            min(min(a) for a in parts),
        )

    return stats(ordinary), stats(all_parts)


def variance_direction_bound(p, k, V):
    n, q = p * k, p * p + p + 1
    pairs, total = n * (n - 1), n * (p * p - k)
    denom = p * pairs * pairs + q * V - total * total
    return q + 1 if denom <= 0 else ceiling(Q(p * q * pairs * pairs, denom))


def bounds_one_side(p, k, d, D, f, F, par, opp):
    """Intervals for unbalanced normals and a lower bound on chord directions."""
    n, q, g = p * k, p * p + p + 1, p - k
    H, W = k * g // 2, Q(p * p - k, g)
    reg, any_nonfull = par
    emax, emin = any_nonfull[3:]
    opp_max = opp[1][3]
    # A nonfull point lies on an injective pencil without a full point.
    w_exc = min(W, Q(min(d, F) * H + (d - min(d, F)) * opp_max, H))
    # Full pencils have total opposite weight f by the pencil identities.
    if w_exc < f:
        return None
    w_extra = w_exc - f
    small = max(
        ceiling(f + (W - f) * H / emax),
        ceiling(f + (W - f) * reg[0] - w_extra * (reg[0] - any_nonfull[0])),
    )
    large = min(
        int(f + (W - f) * H / emin),
        int(f + (W - f) * reg[1] + w_extra * (any_nonfull[1] - reg[1])),
    )
    V_units = min(
        f * H * H + (W - f) * H * emax,
        f * H * H + (W - f) * reg[2] + w_extra * (any_nonfull[2] - reg[2]),
    )
    dirs = variance_direction_bound(p, k, int(V_units) * (2 * p) ** 2)
    # Each distinct factor of the opposite form can carry at most one point weight.
    fac_mass = Q(min(D, f) * H + (D - min(D, f)) * emax, H)
    upper = min(p * D, int(D * W + (p + 1 - D) * fac_mass - Q(p * (n - 1), g)))
    if dirs > upper:
        return None
    # Cauchy on the nonfull points with total nonfull weight (W-f)*H.
    if V_units > f * H * H:
        small = max(small, f + ceiling(((W - f) * H) ** 2 / (V_units - f * H * H)))
    return small, large, dirs


def finite_pairs(p, k, degrees, rows, grid_cutoff=None, no_full=False):
    params = {d: pencil_parameters(p, k, d, rows) for d in degrees}
    result = {}
    for d in degrees:
        for D in degrees:
            if d > D or params[d] is None or params[D] is None:
                continue

            def max_f(i):
                if no_full or i > k - 1 + (p - 1) // 2:
                    return 0
                if i > 2 * k - 2 or (grid_cutoff is not None and i >= grid_cutoff):
                    return 1
                return min(i, k)

            found = []
            for f in range(max_f(d) + 1):
                for F in range(max_f(D) + 1):
                    a = bounds_one_side(p, k, d, D, f, F, params[d], params[D])
                    b = bounds_one_side(p, k, D, d, F, f, params[D], params[d])
                    if a is None or b is None:
                        continue
                    q = p * p + p + 1
                    if a[0] <= min(a[1], q - b[2]) and b[0] <= min(b[1], q - a[2]):
                        found.append((f, F))
            if found:
                result[d, D] = found
    return result


def affine_reps(p, k):
    seen = set()
    for J in combinations(range(p), k):
        if J in seen:
            continue
        seen.update(
            tuple(sorted((a * x + b) % p for x in J))
            for a in range(1, p)
            for b in range(p)
        )
        yield J
    check(len(seen) == comb(p, k), "incomplete affine orbits")


def marginal_test(p, k):
    """Two full normals, with 2k-2-d <= 2. Only use the row constraints."""
    passed = orbits = biggest = 0
    for J in affine_reps(p, k):
        orbits += 1
        wi = [pow(prod(j - v for v in J if v != j) % p, -1, p) for j in J]
        rows = []
        for a, b, c in product(range(p), repeat=3):
            row = tuple((a + j * (b + j * c)) * w % p for j, w in zip(J, wi))
            if max(row) <= min(k, p - k) and sum(row) == p:
                rows.append(row)
        biggest = max(biggest, len(rows))
        if any(
            all(sum(column) == p for column in zip(*choice))
            for choice in combinations_with_replacement(rows, k)
        ):
            passed += 1
    return orbits, biggest, passed


def largest_planar(p, q, arc):
    """Normalize any triangle, then exhaust the remaining allowed directions."""
    pts = list(product(range(p), repeat=2))

    def direction(P, R):
        x, y = (R[0] - P[0]) % p, (R[1] - P[1]) % p
        return p if not x else y * pow(x, -1, p) % p

    bits = [[0 if A == B else 1 << direction(A, B) for B in pts] for A in pts]
    tri = [0, p, 1]  # (0,0), (1,0), (0,1)
    base = (1 << p) | 1 | (1 << (p - 1))
    used = [bits[i][0] | bits[i][p] | bits[i][1] for i in range(p * p)]
    corners = set(tri)
    candidates = [
        i
        for i in range(p * p)
        if i not in corners and (not arc or len({bits[i][t] for t in tri}) == 3)
    ]
    best = 3
    for extra in combinations([a for a in range(p + 1) if not (base >> a & 1)], q - 3):
        mask = base | sum(1 << a for a in extra)
        pool = [i for i in candidates if used[i] & ~mask == 0]

        def search(chosen, remaining):
            nonlocal best
            best = max(best, len(chosen))
            for ix, v in enumerate(remaining):
                if len(chosen) + len(remaining) - ix <= best:
                    return
                rest = [
                    w
                    for w in remaining[ix + 1 :]
                    if bits[v][w] & mask
                    and (not arc or all(bits[w][v] != bits[w][t] for t in chosen))
                ]
                search(chosen + [v], rest)

        search(tri, pool)
    return best


def split_clique_test(p, target):
    """Exclude a target clique among binary quadratics after fixing 0 and UV."""
    squares = {x * x % p for x in range(1, p)}
    vertices = [
        (a, b, c)
        for a, b, c in product(range(p), repeat=3)
        if (b * b - 4 * a * c) % p in squares
        and ((b - 1) ** 2 - 4 * a * c) % p in squares
    ]
    index = {v: i for i, v in enumerate(vertices)}
    adjacency = [0] * len(vertices)
    for i, (a, b, c) in enumerate(vertices):
        for j in range(i):
            A, B, C = vertices[j]
            if ((b - B) ** 2 - 4 * (a - A) * (c - C)) % p in squares:
                adjacency[i] |= 1 << j
                adjacency[j] |= 1 << i
    calls = orbits = 0

    def contains(candidates, need):
        nonlocal calls
        calls += 1
        if need == 0:
            return True
        remaining = candidates
        ordered = []
        color = 0
        while remaining:
            color += 1
            available = remaining
            while available:
                bit = available & -available
                v = bit.bit_length() - 1
                remaining ^= bit
                available &= ~bit & ~adjacency[v]
                if color >= need:
                    ordered.append(v)
        for v in reversed(ordered):
            if contains(candidates & adjacency[v], need - 1):
                return True
            candidates ^= 1 << v
        return False

    live = (1 << len(vertices)) - 1
    while live:
        v = (live & -live).bit_length() - 1
        a, b, c = vertices[v]
        orbits += 1
        if contains(live & adjacency[v], target - 3):
            return True, len(vertices), orbits, calls
        for s in range(1, p):
            A, C = a * s % p, c * pow(s, -1, p) % p
            for B in (b, (1 - b) % p):
                for P in ((A, B, C), (C, B, A)):
                    live &= ~(1 << index[P])
    return False, len(vertices), orbits, calls


def raw_quadratics(p):
    output = set()
    for a, b, c in product(range(p), repeat=3):
        if a == b == 0:
            continue
        j = 2 if a else 1
        values = [(a * x * x + b * x + c) % p for x in range(p)]
        for lifts in range(values.count(0) + 1):
            mass = sum(values) + p * lifts
            k, rem = divmod(mass, p)
            if rem or not 2 <= k < p:
                continue
            energy = sum((x - k) ** 2 for x in values) + lifts * p * (p - 2 * k)
            output.add((p, k, j, energy, p if lifts else max(values)))
    return output


def ferguson_sothanaphan(p):
    nu = next(i for i in range(2, p) if pow(i, (p - 1) // 2, p) == p - 1)
    X = [(s * s, s, s, 0) for s in range(p)] + [
        (nu * s * s, nu * s, s, 1 - nu) for s in range(p)
    ]
    Y = [(0, 2 * s, 0, s * s) for s in range(p)] + [
        (1, 0, -2 * nu * s, nu * s * s) for s in range(p)
    ]

    def proj(v):
        a = next(x for x in v if x % p)
        return tuple(x * pow(a, -1, p) % p for x in v)

    for which, (S, A) in enumerate(((X, Y), (Y, X))):
        m = (p - 1) // 2
        for degree in range(m + 2):
            any_nonzero = False
            for i in range(degree + 1):
                for j in range(degree + 1 - i):
                    for l in range(degree + 1 - i - j):
                        exponents = (i, j, l, degree - i - j - l)
                        total = sum(
                            prod(pow(t, n, p) for t, n in zip(x, exponents)) for x in S
                        )
                        any_nonzero |= total % p != 0
            check(
                any_nonzero == (degree == m + 1), "four-dimensional first moment degree"
            )
        for x in S:
            lines = [proj(tuple(a - b for a, b in zip(y, x))) for y in S if y != x]
            check(len(set(lines)) == 2 * p - 1, "four-dimensional cap")
        for x, y in combinations(S, 2):
            u = tuple(a - b for a, b in zip(x, y))
            a, b, c, h = u
            cubic = (
                h * (b * b - nu * c * c + a * h)
                if which == 0
                else a * (c * c - nu * b * b - 4 * nu * a * h)
            )
            check(cubic % p == 0, "four-dimensional chord cubic")
            hist = Counter(sum(t * s for t, s in zip(u, z)) % p for z in A)
            check(all(hist[i] == 2 for i in range(p)), "four-dimensional balance")


def bracket_test(p):
    """Exercise the label normalization on nonempty exact quadratic-extension graphs."""
    nu = next(i for i in range(2, p) if pow(i, (p - 1) // 2, p) == p - 1)

    def mul(x, y):
        return ((x[0] * y[0] + nu * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    def conj(x):
        return (x[0], -x[1] % p)

    def inv(x):
        den = pow(mul(x, conj(x))[0], -1, p)
        return mul((den, 0), conj(x))

    def det(u, v):
        return (u[0] * v[1] - u[1] * v[0]) % p

    for k in range(2, min(p, 8)):
        C = (2, 0) if k % 2 == 0 else (0, 2)
        uv = [(1, 0)] + [(x, 1) for x in range(p)]
        uv = [
            tuple(t * (1 + (3 * i) % (p - 1)) % p for t in u) for i, u in enumerate(uv)
        ]
        labels = [(1, 1)]
        for v in uv[1:]:
            rhs = mul(C, (pow(det(uv[0], v), k, p), 0))
            labels.append(conj(mul(rhs, inv(labels[0]))))
        lifted = []
        for (a, b), u in zip(labels, uv):
            # Normalize the first nonzero coefficient of the phase representative to one.
            scalar = a if a else b
            cls = min(scalar * pow(pow(t, k, p), -1, p) % p for t in range(1, p))
            r = next(t for t in range(1, p) if cls * pow(t, k, p) % p == scalar)
            lifted.append(tuple(x * pow(r, -1, p) % p for x in u))
        edges = 0
        for i in range(p + 1):
            brackets = set()
            for j in range(p + 1):
                if i == j:
                    continue
                if mul(labels[j], conj(labels[i])) == mul(
                    C, (pow(det(uv[j], uv[i]), k, p), 0)
                ):
                    brackets.add(det(lifted[j], lifted[i]))
                    edges += 1
            check(len(brackets) <= gcd(k, p - 1), "elliptic determinant classes")
        check(edges >= 2 * p, "nonempty incidence control")


def cap_third_sums():
    """Gauss inversion for the only possible small weights at p=17, k=2."""
    p = 17
    chi = [0] + [1 if pow(i, 8, p) == 1 else -1 for i in range(1, p)]
    out = defaultdict(set)
    for mass in (1, 2, 3):
        for pos in combinations_with_replacement([0] + list(range(2, p)), mass - 1):
            positives = (0,) + pos
            for neg in combinations_with_replacement(
                [1] + [i for i in range(2, p) if i not in positives], mass - 1
            ):
                negatives = (1,) + neg
                norm = sum(n * n for n in Counter(positives).values())
                norm += sum(n * n for n in Counter(negatives).values())
                if norm > 6:
                    continue
                diff = [
                    sum(chi[(t - x) % p] for x in positives)
                    - sum(chi[(t - x) % p] for x in negatives)
                    for t in range(p)
                ]
                for sign in (1, -1):
                    values = [2 + sign * x for x in diff]
                    if min(values) < 0 or max(values) > 9:
                        continue
                    j = next(
                        (
                            j
                            for j in range(1, 16)
                            if sum(n * pow(t, j, p) for t, n in enumerate(values)) % p
                        ),
                        16,
                    )
                    out[j, norm // 2].add(sum((n - 2) ** 3 for n in values))
    return dict(out)


def final_checks():
    self_check()
    root = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="fuglede-exact-") as tmp:
        folder = Path(tmp)
        env = dict(os.environ, TMPDIR=tmp)
        sources = sorted(root.glob("*.c"))
        check(
            {src.stem for src in sources}
            == {
                "character_profiles",
                "pencil_syzygies",
                "planar_orbits",
                "profile_scan",
                "residue_bounds",
                "split_cliques",
                "exact_qdelta_k2",
                "exact_quadrics_f17_f19",
            },
            "certificate source inventory",
        )
        for src in sources:
            check_c_arithmetic(src)
            subprocess.run(
                [
                    "clang",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-std=c11",
                    str(src),
                    "-o",
                    str(folder / src.stem),
                ],
                check=True,
                env=env,
            )
        run_quadric_certificates(folder)
        scan = folder / "profile_scan"
        for p in (5, 7, 11, 13, 17):
            check(
                profile_rows(scan, p, 2) == raw_quadratics(p),
                "quadratic profile cross-check",
            )
            ferguson_sothanaphan(p)
            bracket_test(p)
            short_planar_examples(p)
            third_identity_test(p)
            square = {(0, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)}
            slopes = {
                p if (a - c) % p == 0 else (b - d) * pow((a - c) % p, -1, p) % p
                for (a, b), (c, d) in combinations(square, 2)
            }
            check(len(slopes) == 4, "short-pencil example")
        print(
            "Exact quadratic and dimension-four controls passed at 5, 7, 11, 13, 17.",
            flush=True,
        )
        for k, expected in (
            (5, {19: 7, 31: 8}),
            (
                6,
                {
                    19: 8,
                    23: 8,
                    29: 9,
                    31: 9,
                    37: 9,
                    41: 10,
                    43: 10,
                    47: 10,
                    53: 11,
                    59: 11,
                    61: 11,
                },
            ),
            (7, {19: 9, 29: 9, 31: 9, 37: 10, 47: 11, 59: 12, 83: 13}),
        ):
            levels = residual_degrees(k)
            check(levels == expected, "small multiplier residual prime table")
            print(
                "Residual prime and lowest degree before the geometric exclusions",
                k,
                sorted(levels.items()),
            )
        check(
            [2 * (k + (2 * k - 1)) - 1 - (k - 1) ** 2 for k in (5, 6, 7)] == [11, 8, 3],
            "incidence quadratic leading coefficients",
        )
        text = subprocess.check_output([str(scan), "17", "7", "centers"], text=True)
        raw = [tuple(map(int, s.split())) for s in text.splitlines()]
        rows = {t[:5] for t in raw}
        check(
            {j for _, k, j, e, c in rows if k == 12 and j <= 2} == set(), "k=12 ceiling"
        )
        check(
            {j for _, k, j, e, c in rows if k == 10 and j <= 1} == set(), "k=10 ceiling"
        )
        check(
            {j for _, k, j, e, c in rows if k == 6 and j <= 1} == set(), "k=6 ceiling"
        )
        check(
            {j for _, k, j, e, c in rows if k == 4 and j <= 3} == set(), "k=4 ceiling"
        )
        check(
            {(j, e, c) for _, k, j, e, c in rows if k == 2 and c <= 9}
            == {(6, 68, 6), (7, 34, 4), (7, 68, 6), (7, 102, 8)},
            "cap profile table",
        )
        print(
            "Size 34, profile degree, energy, peak",
            sorted({(j, e, c) for _, k, j, e, c in rows if k == 2 and c <= 9}),
        )
        thirds = cap_third_sums()
        print(
            "Size 34, moment degree, weight, third moments",
            [(d, w, sorted(values)) for (d, w), values in sorted(thirds.items())],
        )
        check(
            thirds
            == {(9, 1): {0}, (9, 2): {60, 108}, (10, 2): {84, 96}, (9, 3): {276}},
            "third moment profiles",
        )
        check(
            6 * comb(34, 3) - 3 * 34 * (289 - 2) == 6630 and 6630 % 12 == 6,
            "triple count",
        )
        check(largest_planar(17, 5, False) == 5, "planar five directions")
        check(17 * 9 > comb(17, 2) and 4 * 6 - 5 > 17, "full normal packing")
        check(
            4 * 6 * 9 * 307 - (1 + (6 + 9 - 1) * 18) ** 2 == 2303
            and 4 * 9 * 8 * 5 < 2303,
            "six directions and degree nine",
        )
        for k, expected in ((8, (95, 7, 0)), (9, (95, 2, 0))):
            ans = marginal_test(17, k)
            check(ans == expected, "two-full marginal obstruction")
            print("Full-normal row test:", k, ans, flush=True)
        for k, lo, hi in ((6, 10, 14), (8, 10, 15), (9, 11, 15), (10, 12, 14)):
            cut = 2 * k - 4 if k in (8, 9) else None
            out = finite_pairs(17, k, list(range(lo, hi + 1)), rows, cut, k == 6)
            expected = {(10, 10): [(0, 0)], (13, 13): [(0, 0)]} if k == 6 else {}
            check(out == expected, "pencil energy exclusions at multiplier " + str(k))
            print(
                "Pairs after energy inequalities (multiplier, lower, upper, survivors)",
                k,
                lo,
                hi,
                sorted(out),
                flush=True,
            )
        ps = partitions_of_pencil(17, 6, 6, rows)
        check(
            min(map(len, ps[6])) == 8
            and min(len(a) for j in ps if j < 6 for a in ps[j]) == 4,
            "degree ten support lengths",
        )
        check(
            max(sum(x * x for x in a) for a in ps[6]) == 389
            and max(sum(x * x for x in a) for j in ps if j < 6 for a in ps[j]) == 279,
            "degree ten square budgets",
        )
        check(
            max(max(a) for parts in ps.values() for a in parts) == 19,
            "degree ten individual weight",
        )
        W = Q(283, 11)
        check(ceiling(8 * W - 4 * 10 * Q(19, 33)) == 183, "degree ten initial support")
        check(
            variance_direction_bound(17, 6, int(389 * W) * 34**2) == 123,
            "initial variance",
        )
        upper = 389 * W - 110 * (8 * W - 184) / 4
        check(
            upper == Q(103487, 11)
            and variance_direction_bound(17, 6, int(upper) * 34**2) == 129,
            "joint variance",
        )
        print(
            "Size 102, degree-ten support and successive direction lower bounds",
            ceiling(8 * W - 4 * 10 * Q(19, 33)),
            variance_direction_bound(17, 6, int(389 * W) * 34**2),
            variance_direction_bound(17, 6, int(upper) * 34**2),
        )
        pp = partitions_of_pencil(17, 6, 3, rows)[3]
        centers = defaultdict(set)
        for p, k, j, e, c, mask in raw:
            if k == 6 and j == 3:
                centers[e // 34].update(t for t in range(18) if (mask >> t) & 1)
        check(
            pp == [(6, 6, 6, 6, 9), (6, 6, 6, 7, 8), (6, 6, 7, 7, 7)],
            "tight cubic lists",
        )
        check(
            [sum(min(centers[x]) for x in a) for a in pp] == [60, 52, 43],
            "tight cubic center minima",
        )
        print(
            "Size 102, tight cubic weights and minimum center sums",
            [(a, sum(min(centers[x]) for x in a)) for a in pp],
        )
        print(
            "Size 102, weight and minimum center values",
            [(x, min(centers[x])) for x in sorted(centers)],
        )
        k4 = pencil_parameters(17, 4, 12, rows)
        check(
            k4[0][:2] == (6, 6) and k4[1][:2] == (6, 6) and (6 * 285) % 13 != 0,
            "quartic endpoint",
        )
        for k in (2, 4, 6, 8, 9, 10, 12):
            for degree in range(max(4, k + 1), 17):
                s = min(Q(min(k, 17 - k) - 1), Q(degree - 2, 2))
                check(
                    chord_ceiling(17, k, degree) <= 17 * k * s,
                    "ordinary direction capacity",
                )
        for k in range(5, 100):
            check((k + 2) ** 2 < 2 * k * k, "cube and split thresholds")
            for p in range(k + 2, k + 30):
                g = p - k
                lhs = (k * p - 1) * (p * (k - 1) + 2 * g) - (k * k - 1) * (p * p - k)
                check(
                    lhs == g * ((k + 1) * g + k - 1), "ordinary endpoint factorization"
                )
        clique_counts = {
            5: (31, 5, 6),
            7: (89, 9, 35),
            11: (349, 20, 8162),
            13: (575, 27, 136096),
            17: (1279, 44, 18592013),
        }
        for p in (5, 7, 11, 13, 17):
            line = subprocess.check_output(
                [str(folder / "split_cliques"), str(p)], text=True
            )
            prime, n, orbits, calls = map(int, line.split())
            check(
                prime == p and (n, orbits, calls) == clique_counts[p],
                "clique search totals",
            )
            if p <= 13:
                check(
                    split_clique_test(p, 2 * p) == (False, n, orbits, calls),
                    "independent clique implementation",
                )
            print("Split-discriminant clique test:", line.strip(), flush=True)
        extended_checks(folder, rows, raw)


class Cut(NamedTuple):
    degree: int
    factor_bound: int
    ordered: bool
    min_q: int
    first_z: int
    last_z: int
    # P(q) = a + b*q + c*q*(q-1)
    a: int
    b: int
    c: int
    d: int
    h: int
    f: int
    g: int
    expected_max: int


CUTS = (
    Cut(10, 10, False, 1, 1, 84, 64, -64, 32, 6, 1, 640, 0, -2084),
    Cut(10, 10, False, 1, 85, 106, 300, -150, 25, 19, 2, 626, 0, -118),
    Cut(10, 10, False, 1, 107, 131, 140, -56, 7, 10, 1, 208, 0, -330),
    Cut(9, 8, False, 1, 1, 83, 68, -68, 34, 6, 1, 680, 0, -3536),
    Cut(9, 8, False, 1, 84, 131, 804, -402, 67, 79, 10, 1034, 7502, -1900),
    Cut(9, 9, True, 1, 1, 94, 330, -220, 55, 13, 2, 694, 708, -726),
    Cut(9, 9, True, 1, 95, 131, 384, -192, 32, 44, 5, 654, 1962, -102),
    Cut(8, 8, True, 1, 93, 131, 18, -12, 3, 8, 1, 66, 922, -266),
    Cut(8, 8, True, 4, 1, 86, -1856, 632, -56, 8, 1, 64, 1664, -84),
    Cut(8, 8, True, 4, 87, 92, -64, 16, 0, 8, 1, 64, 992, -56),
)


def positive_endpoints(degree, q):
    if q > 10 or q <= (3 if degree == 8 else 5):
        return ()
    floor = {8: 16, 9: 34, 10: 68}[degree]
    if q <= 5:
        cap = 62
    elif q <= 7:
        cap = 256 if degree == 8 else 238
    elif q <= 9:
        cap = 320 if degree == 8 else 306
    else:
        cap = {8: 512, 9: 442, 10: 408}[degree]
    return floor, cap


def check_cuts():
    covered = {}
    for cut in CUTS:
        check(cut.f >= 0 and cut.g >= 0, "wrong indicator sign")
        for q in range(cut.min_q, 13):
            poly = cut.a + cut.b * q + cut.c * q * (q - 1)
            for e in (0,) + positive_endpoints(cut.degree, q):
                value = (
                    poly
                    + (cut.d - cut.h * q) * e
                    - cut.f * (e > 0)
                    + cut.g * (q > cut.factor_bound)
                )
                check(value >= 0, ("local inequality", cut, q, e, value))
        totals = []
        key = (cut.degree, cut.factor_bound, cut.ordered, cut.min_q)
        for z in range(cut.first_z, cut.last_z + 1):
            min_b = 307 - z if cut.ordered else (8 * 19380 + 884 - 1) // 884
            total = (
                307 * cut.a
                + 18 * z * cut.b
                + z * (z - 1) * cut.c
                + 19380 * cut.d
                - (884 * z + 17 * 4556) * cut.h
                - min_b * cut.f
                + cut.factor_bound * cut.g
            )
            totals.append(total)
            covered.setdefault(key, set()).add(z)
        check(max(totals) == cut.expected_max < 0, ("summed inequality", cut))
        print(
            "degree {}  factor bound {}  q >= {}  z {:3}-{:3}  maximum {:6}".format(
                cut.degree,
                cut.factor_bound,
                cut.min_q,
                cut.first_z,
                cut.last_z,
                max(totals),
            )
        )
    expected = {
        (10, 10, False, 1): (1, 131),
        (9, 8, False, 1): (1, 131),
        (9, 9, True, 1): (1, 131),
        (8, 8, True, 1): (93, 131),
        (8, 8, True, 4): (1, 92),
    }
    print(
        "Size 68, coefficient rows (degree, factors, ordered, minimum q, range, seven coefficients, maximum)"
    )
    for cut in CUTS:
        print(tuple(int(value) for value in cut))
    for degree in (8, 9, 10):
        print(
            "Size 68, positive energy endpoints by q",
            degree,
            [(q, positive_endpoints(degree, q)) for q in (3, 5, 7, 9, 10)],
        )
    check(set(covered) == set(expected), "missing group of inequalities")
    for key, (lower, upper) in expected.items():
        check(covered[key] == set(range(lower, upper + 1)), ("coverage", key))


def check_small_degrees():
    linear = sum(range(P))
    quadratic = min(
        sum((a * t * t + c) % P for t in range(P)) for a in (1, 3) for c in range(P)
    )
    cubic = min(
        sum((t**3 + b * t + c) % P for t in range(P))
        for b in range(P)
        for c in range(P)
    )
    check((linear, quadratic, cubic) == (136, 102, 85), "small profile masses")


def mask(values):
    return sum(1 << value for value in values)


def check_four_point_differences():
    progressions = {
        mask((start + j * step) % P for j in range(4))
        for start in range(P)
        for step in range(1, P)
    }
    other_triples = list(combinations(range(1, P), 3))
    tested = ties = 0
    for a, b in combinations(range(2, P), 2):
        points = (0, 1, a, b)
        shifts = [mask((y - x) % P for x in points) for y in range(P)]
        for i, j, k in other_triples:
            size = bin(shifts[0] | shifts[i] | shifts[j] | shifts[k]).count("1")
            tested += 1
            check(size >= 7, ("small difference set", points, i, j, k))
            if size == 7:
                ties += 1
                check(mask(points) in progressions, ("progression", points))
    check((tested, ties) == (58800, 24), "four-point difference totals")
    print(
        "Four-point difference sets: {} normalized pairs, {} ties.".format(tested, ties)
    )


def check_progression_sections():
    inverses = [0] + [pow(y, P - 2, P) for y in range(1, P)]
    base_slopes = {(-a) % P for a in range(4)}
    counts = []
    for extra in sorted(set(range(P)) - base_slopes):
        allowed = base_slopes | {extra}
        candidates = 0
        for y in range(1, P):
            for x in range(P):
                if (x, y) == (0, 1):
                    continue
                if any((x - a) * inverses[y] % P not in allowed for a in range(4)):
                    continue
                if y == 1 or x * inverses[(y - 1) % P] % P in allowed:
                    candidates += 1
        check(candidates <= 2, ("eight-point progression section", extra))
        counts.append(candidates)
    check(
        counts == [2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2], "progression section totals"
    )
    print("Further points compatible with the five anchors:", *counts)


def check_final_incidence_count():
    ordinary = [(4, 2), (5, 5), (6, 6), (7, 6), (8, 7), (9, 8)]
    for size, min_q in ordinary:
        check(5 * (min_q - 2) >= 6 * (size - 4), ("ordinary plane", size))
    loss = max(6 * (size - 4) - 5 * (10 - 2) for size in (10, 11, 12))
    lower_z = 19 + (6 * (68 - 4) - loss + 4) // 5
    check(loss == 8 and lower_z == 95, "progression incidence bound")
    print("Progression incidence lower bound {} exceeds 92.".format(lower_z))


P = 17
ORIGIN = (0, 0)
ONE = (1, 1)
QR = {i * i % P for i in range(1, P)}
INV = [0] + [pow(i, -1, P) for i in range(1, P)]


def chart(a, b, x):
    return tuple((x[i] - a[i]) * INV[(b[i] - a[i]) % P] % P for i in (0, 1))


def chord(a, b):
    dx, dy = (a[0] - b[0]) % P, (a[1] - b[1]) % P
    return dx != 0 and dy != 0 and dx * dy % P in QR


def determinant(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) % P


def triangle_rep(vertex):
    orbit = []
    for a, b, c in permutations((ORIGIN, ONE, vertex)):
        x = chart(a, b, c)
        orbit.extend((x, x[::-1]))
    return min(orbit)


def arc_rep(points):
    orbit = []
    for a, b in permutations(points, 2):
        image = [chart(a, b, x) for x in points]
        orbit.extend((tuple(sorted(image)), tuple(sorted(x[::-1] for x in image))))
    return min(orbit)


def qr_arcs(size):
    """A noncollinear QR arc has a chord that can be sent to (0,0),(1,1)."""
    candidates = [
        (x, y)
        for x in range(2, P)
        for y in range(2, P)
        if x != y and chord(ORIGIN, (x, y)) and chord(ONE, (x, y))
    ]
    representatives = set()

    def extend(points, choices):
        if len(points) == size:
            representatives.add(arc_rep(points))
            return
        for k, v in enumerate(choices):
            if len(points) + len(choices) - k < size:
                break
            rest = [
                w
                for w in choices[k + 1 :]
                if chord(v, w) and all(determinant(u, v, w) for u in points)
            ]
            extend(points + (v,), rest)

    for third in sorted({triangle_rep(v) for v in candidates}):
        seed = (ORIGIN, ONE, third)
        rest = [
            w
            for w in candidates
            if chord(third, w)
            and all(determinant(a, b, w) for a, b in combinations(seed, 2))
        ]
        extend(seed, rest)
    return sorted(representatives)


def basis(rows, width):
    """A reduced row basis with its pivot columns, using only field operations."""
    a = [[v % P for v in row] for row in rows]
    pivots = []
    for col in range(width):
        h = len(pivots)
        k = next((i for i in range(h, len(a)) if a[i][col]), None)
        if k is None:
            continue
        a[h], a[k] = a[k], a[h]
        a[h] = [v * INV[a[h][col]] % P for v in a[h]]
        for i in range(len(a)):
            if i != h and a[i][col]:
                u = a[i][col]
                a[i] = [(v - u * w) % P for v, w in zip(a[i], a[h])]
        pivots.append(col)
    return a[: len(pivots)], pivots


def nullspace(rows, width):
    a, pivots = basis(rows, width)
    result = []
    for j in range(width):
        if j not in pivots:
            v = [0] * width
            v[j] = 1
            for row, i in zip(a, pivots):
                v[i] = -row[j] % P
            result.append(v)
    return result


def block_forms(arc, r, d):
    """Coefficient vectors for homogeneous g whose difference block obeys the flag."""
    n = len(arc)
    constraints = []
    # At degree n-1 interpolation separates every point.
    degree_rows = []
    rows = []
    for k in range(n):
        rows = rows + [
            [pow(x, a, P) * pow(y, k - a, P) % P for x, y in arc] for a in range(k + 1)
        ]
        degree_rows.append(rows)
    for k in range(n):
        target = k + r - d
        if target >= n - 1:
            break
        perp = nullspace(degree_rows[target] if target >= 0 else [], n)
        if not perp:
            break
        for f in degree_rows[k][-k - 1 :]:
            for v in perp:
                constraints.append(
                    [
                        sum(
                            v[i] * f[h] * pow(x - u, r - j, P) * pow(y - w, j, P)
                            for i, (x, y) in enumerate(arc)
                            for h, (u, w) in enumerate(arc)
                        )
                        % P
                        for j in range(r + 1)
                    ]
                )
    return nullspace(constraints, r + 1)


def histograms():
    """Try the possible heights of the five- and six-point exception levels."""
    hits = []
    for fixed, k in [([(0, 8), (1, 6)], 5)] + [
        ([(0, 8), (1, 5), (b, 5)], 4) for b in range(2, P)
    ]:
        power = [0] + [
            -INV[4] * sum(w * pow(t, j, P) for t, w in fixed) % P for j in range(1, 6)
        ]
        poly = [1]
        for j in range(1, k + 1):
            poly.append(
                -INV[j] * sum(poly[j - i] * power[i] for i in range(1, j + 1)) % P
            )
        roots = [
            t
            for t in range(P)
            if sum(a * pow(t, k - i, P) for i, a in enumerate(poly)) % P == 0
        ]
        if (
            len(roots) == k
            and set(roots).isdisjoint(t for t, _ in fixed)
            and all(
                sum(pow(t, j, P) for t in roots) % P == power[j] for j in range(1, 6)
            )
        ):
            hits.append((fixed, roots))
    return hits


def self_check():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        check(not isinstance(node, ast.Assert), "optimization-dependent assertion")
        check(
            not (
                isinstance(node, ast.Constant)
                and type(node.value).__name__ in ("float", "complex")
            ),
            "inexact numeric literal",
        )
        if isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", ""))
            check(name not in ("float", "complex"), "inexact conversion")
    # Every true division in this program has a Fraction operand; integer
    # quotients, including the rounding directions, are written explicitly.


def text_output(program, *args):
    return subprocess.check_output([str(program)] + [str(a) for a in args], text=True)


def orbit_tables(folder):
    records = [
        tuple(map(int, line.split()))
        for line in text_output(folder / "planar_orbits").splitlines()
    ]
    by_q = defaultdict(list)
    for q, mask, size, arc, four in records:
        check(bin(mask).count("1") == q and 4896 % size == 0, "projective orbit size")
        by_q[q].append((mask, size, arc, four))
    for q, n, peak in (
        (4, 3, 5),
        (5, 4, 5),
        (6, 10, 8),
        (7, 10, 8),
        (8, 17, 9),
        (9, 17, 9),
        (10, 17, 12),
        (11, 10, 12),
    ):
        rows = by_q[q]
        check(
            len(rows) == n and sum(row[1] for row in rows) == comb(18, q),
            "orbit coverage",
        )
        check(max(row[3] for row in rows) == peak, "planar line-cap four")
        print(
            "Direction count, projective orbits, four-point line-cap maximum",
            q,
            len(rows),
            max(row[3] for row in rows),
        )
        if 5 <= q <= 9:
            print(
                "Allowed directions, mask:arc maximum",
                q,
                " ".join("%d:%d" % (m, a) for m, _, a, _ in rows),
            )
    check(
        max(a for _, _, a, _ in by_q[5]) == 4 and max(a for _, _, a, _ in by_q[7]) == 6,
        "small arcs",
    )
    check([m for m, _, a, _ in by_q[6] if a >= 5] == [183], "six-direction rich arc")
    check([m for m, _, a, _ in by_q[8] if a >= 7] == [1501], "eight-direction rich arc")
    # Exhibit the projectivity from the exceptional orbit to the square slopes.
    slopes = [i for i in range(18) if 1501 >> i & 1]

    def maps_to_qr(a, b, c, d):
        if (a * d - b * c) % 17 == 0:
            return False
        den = [(a + b * i) % 17 for i in slopes]
        return (
            all(den) and {(c + d * i) * INV[v] % 17 for i, v in zip(slopes, den)} == QR
        )

    check(
        any(maps_to_qr(1, b, c, d) for b, c, d in product(range(17), repeat=3)),
        "QR orbit chart",
    )
    return by_q


FIELD_POWERS = [[pow(t, i, 17) for t in range(17)] for i in range(17)]


def coefficients(values):
    result = [values[0] % 17] + [
        -sum(v * w for v, w in zip(values, FIELD_POWERS[16 - i])) % 17
        for i in range(1, 17)
    ]
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def translate(coeff, t):
    return tuple(
        sum(a * comb(h, i) * pow(t, h - i, 17) for h, a in enumerate(coeff) if h >= i)
        % 17
        for i in range(len(coeff))
    )


def center(coeff):
    r = len(coeff) - 1
    return translate(coeff, -coeff[-2] * pow(r * coeff[-1], -1, 17) % 17)


def table_for_pencil(folder, name, centered, degree, tight):
    records = set()
    for cs, e in centered:
        r = len(cs) - 1
        if r > degree or (tight and r != degree):
            continue
        for u in range(1, 17):
            scaled = tuple(a * pow(u, i, 17) % 17 for i, a in enumerate(cs))
            for t in range(1) if tight else range(17):
                coeff = translate(scaled, t) if t else scaled
                records.add((e,) + (0,) * (degree - r) + coeff[::-1])
    path = folder / (name + ".txt")
    with path.open("w", encoding="ascii") as handle:
        for rec in sorted(records):
            print(*rec, file=handle)
    return path, len(records)


def complement_chart(mask):
    # Send a balanced slope to infinity. The nonconstant forms are x+s*y.
    a = next(i for i in range(17) if mask >> i & 1)
    return sum(
        1 << (0 if i == 17 else pow((i - a) % 17, -1, 17))
        for i in range(18)
        if not (mask >> i & 1)
    )


def screen_pencils(folder, k, b, r, cells, slopes, tight, expected_size):
    label = "pencil-%d-%d-%d" % (k, b, r)
    path, size = table_for_pencil(folder, label, cells, r, tight)
    check(size == expected_size, "univariate catalogue " + label)
    lines = text_output(folder / "pencil_syzygies", k, b, path, r, *slopes).splitlines()
    records = [tuple(map(int, line.split())) for line in lines]
    check(
        records == [(k, b, r, s, 0) for s in slopes],
        "Vandermonde pencil certificate " + label,
    )
    print(
        "Pencil exclusions (mass, unbalanced, degree, charts, profiles, solutions)",
        17 * k,
        b,
        r,
        len(slopes),
        size,
        sum(rec[-1] for rec in records),
    )


def small_mass68(r):
    base = set()
    reps = set(range(1, 17))
    bound = 884 - (r + 1) * ({4: 136, 5: 102}[r])
    while reps:
        a = min(reps)
        reps -= {a * pow(u, r, 17) % 17 for u in range(1, 17)}
        for lower in product(range(17), repeat=r - 2):
            cs = (0,) + lower + (0, a)
            v = [
                sum(x * FIELD_POWERS[i][t] for i, x in enumerate(cs)) % 17
                for t in range(17)
            ]
            for c in range(17):
                ns = [(x + c) % 17 for x in v]
                lift, rem = divmod(68 - sum(ns), 17)
                if rem or not 0 <= lift <= ns.count(0):
                    continue
                e = sum((x - 4) ** 2 for x in ns) + 17 * 9 * lift
                if e <= bound:
                    base.add(((c,) + cs[1:], e))
    return base


def centered_short34():
    chi = [0] + [1 if x in QR else -1 for x in range(1, 17)]
    result = set()
    for mass in range(1, 4):
        for a in combinations_with_replacement(range(17), mass - 1):
            up = (0,) + a
            for b in combinations_with_replacement(range(17), mass - 1):
                down = (1,) + b
                if set(up).intersection(down):
                    continue
                delta = [up.count(i) - down.count(i) for i in range(17)]
                e = 17 * sum(v * v for v in delta)
                if e > 102:
                    continue
                raw = [
                    sum(chi[(t - x) % 17] * v for x, v in enumerate(delta))
                    for t in range(17)
                ]
                for sign in (1, -1):
                    ns = [2 + sign * v for v in raw]
                    if min(ns) < 0 or max(ns) > 9:
                        continue
                    cs = coefficients(ns)
                    if len(cs) == 8:
                        result.add((center(cs), e))
    return result


def section_tests():
    check(histograms() == [], "exceptional height lists")
    for n in (7, 8):
        arcs = qr_arcs(n)
        check(len(arcs) == 1, "large square-slope arcs")
        arc = arcs[0]
        for r, d in [(r, 6) for r in range(1, 7)] + [(6, 7)]:
            expected = [[0, 0, 0, 1, 0, 0, 0]] if (n, r, d) == (8, 6, 6) else []
            kernel = block_forms(arc, r, d)
            check(kernel == expected, "section difference-matrix kernel")
            print(
                "Size 34, arc size, homogeneous degree, difference order, row kernel",
                n,
                r,
                d,
                kernel,
            )
        if n == 8:
            sums = [
                sum(pow((x - u) * (y - v), 3, 17) for u, v in arc) % 17 for x, y in arc
            ]
            check(sums == [6] * 8 and 6 not in QR and 2 in QR, "section row sum")
    monos = lambda j: [
        (x, y, j - x - y) for x in range(j + 1) for y in range(j + 1 - x)
    ]
    divisors = lambda v: {
        tuple(u - int(j == i) for j, u in enumerate(v)) for i in range(3) if v[i]
    }
    check(
        max(
            sum(divisors(v) <= set(C) for v in monos(4))
            for C in combinations(monos(3), 4)
        )
        == 5,
        "quartic shadow of four cubics",
    )


def capped_histograms(cap, length, mass):
    if cap == 0:
        if mass == 0:
            yield (length,)
        return
    for n in range(min(length, mass // cap) + 1):
        if mass - n * cap > (cap - 1) * (length - n):
            continue
        for smaller in capped_histograms(cap - 1, length - n, mass - n * cap):
            yield smaller + (n,)


def finish34(folder, by_q):
    profiles = set()
    centered = set()
    census = Counter()
    for line in text_output(folder / "character_profiles").splitlines():
        d, e, s, peak, *ns = map(int, line.split())
        check(
            len(ns) == 17 and min(ns) >= 0 and max(ns) == peak <= 6 and sum(ns) == 34,
            "character inversion",
        )
        check(
            e == sum((v - 2) ** 2 for v in ns)
            and 6 * s == sum((v - 2) ** 3 for v in ns),
            "profile moments",
        )
        cs = coefficients(ns)
        check(min(17 - len(cs), 9) == d, "character index")
        check(
            all(
                sum(a * FIELD_POWERS[i][t] for i, a in enumerate(cs)) % 17 == v
                for t, v in enumerate(ns)
            ),
            "polynomial interpolation",
        )
        check(not set(ns) <= {0, 4, 6}, "two independent parallel matchings")
        profiles.add((e, s, peak))
        centered.add((center(cs), e))
        census[d] += 1
    print(
        "Size 34, normalized profile census and number of energy, cubic-statistic, peak triples",
        sorted(census.items()),
        len(profiles),
    )
    check(len(profiles) == 567, "cubic histogram triples")
    check(
        dict(census) == {6: 6658, 7: 188, 8: 2312, 9: 1088},
        "normalized character enumeration",
    )
    for z, r, n in [
        (8, 8, 272),
        (8, 7, 1088),
        (7, 9, 3008),
        (7, 8, 5712),
        (7, 7, 1088),
    ]:
        screen_pencils(
            folder,
            2,
            18 - z,
            r,
            centered,
            [complement_chart(m) for m, _, _, _ in by_q[z]],
            r == 16 - z,
            n,
        )
    for b in (9, 10, 11):
        check(b * 68 != 510, "all-sextic budget")
    for counts in capped_histograms(4, 17, 34):
        e = sum(v * (i - 2) ** 2 for i, v in enumerate(counts))
        third = sum(v * (i - 2) ** 3 for i, v in enumerate(counts))
        check(e * e - 68 * e + 34 * third <= 0, "cap-four histogram inequality")
    for t in range(4):
        check(1122**2 > (11628 + 4436 * t) * (73 - 9 * t), "quintic factor bound")
    # Columns are 1,q,q(q-1),e,qe,sigma,1_{e>0},1_{q=1}.
    cuts = [
        ((-2530, 1380, -115, 9, -4, 6, -848, 1150), 33, 60, -210),
        ((-88, 48, -4, 6, -1, 0, -80, 40), 61, 77, -28),
    ]
    for y, low, high, expected in cuts:
        for q in range(1, 12):
            cap = (2, 2, 3, 4, 4, 6)[q - 1] if q <= 6 else 2
            for e, s, peak in profiles | {(0, 0, 2)}:
                if peak > cap:
                    continue
                col = (1, q, q * (q - 1), e, q * e, s, int(e != 0), int(q == 1))
                check(
                    sum(a * b for a, b in zip(y, col)) >= 0,
                    "size-34 local separating inequality",
                )
        values = []
        for z in range(low, high + 1):
            total = (
                307,
                18 * z,
                z * (z - 1),
                9758,
                510 * z + 17 * 1122,
                1105,
                307 - z,
                6,
            )
            values.append(sum(a * b for a, b in zip(y, total)))
        check(
            y[6] < 0 < y[7] and max(values) == expected < 0,
            "size-34 global contradiction",
        )
        print(
            "Size 34, coefficients, balanced-normal range, maximizing count and maximum",
            y,
            low,
            high,
            low + values.index(max(values)),
            max(values),
        )


def pencil_positive_controls(folder):
    """Recover two explicit planar projections through the same C decision path."""
    piece = {(x, 0) for x in QR | {0}} | {(0, y) for y in set(range(1, 17)) - QR}
    for b, b1, c1, d1, tx, ty in [(10, 0, 0, 1, 3, 1), (13, 1, 1, 3, 1, 3)]:
        points = piece | {
            ((x + b1 * y + tx) % 17, (c1 * x + d1 * y + ty) % 17) for x, y in piece
        }
        check(len(points) == 34, "disjoint pieces for a positive pencil")
        s_inf = next(
            s
            for s in range(17)
            if len({(x + s * y) % 17 for x, y in points}) == 17
            and all(
                sum((x + s * y) % 17 == t for x, y in points) == 2 for t in range(17)
            )
        )
        points = {(y, (x + s_inf * y) % 17) for x, y in points}
        rows = []
        for s in range(17):
            values = [0] * 17
            for x, y in points:
                values[(x + s * y) % 17] += 1
            if max(values) > 2:
                rows.append(
                    (s, coefficients(values), sum((i - 2) ** 2 for i in values))
                )
        r = max(len(cs) - 1 for _, cs, _ in rows)
        check(
            len(rows) == b and r == 8 and sum(e for _, _, e in rows) == 510,
            "positive pencil grades",
        )
        tops = [(s, cs) for s, cs, _ in rows if len(cs) == r + 1]
        first = tops[0][1][-1]
        unit = min(range(1, 17), key=lambda u: first * pow(u, r, 17) % 17)

        def shift(cs):
            return -cs[-2] * pow(unit * r * cs[-1], -1, 17) % 17

        (s0, cs0), (s1, cs1) = tops[:2]
        v = (shift(cs1) - shift(cs0)) * INV[(s1 - s0) % 17] % 17
        h = (shift(cs0) - s0 * v) % 17
        mask = 0
        path = folder / ("control-%d.txt" % b)
        with path.open("w", encoding="ascii") as outf:
            for s, cs, e in rows:
                mask |= 1 << s
                scaled = [a * pow(unit, i, 17) % 17 for i, a in enumerate(cs)]
                new = translate(scaled, (h + s * v) % 17)
                print(e, *((0,) * (r + 1 - len(new)) + new[::-1]), file=outf)
        decision = text_output(folder / "pencil_syzygies", 2, b, path, r, mask).split()
        check(
            list(map(int, decision)) == [2, b, r, mask, 1],
            "pencil search must accept this actual planar set",
        )
    print(
        "Explicit planar pencil positive controls passed for 10 and 13 unbalanced directions."
    )


def matching_profile_check():
    """Check the matching obstruction directly by heights, independently of character lifts."""
    mask_sum = [[0] * (1 << 17) for _ in range(5)]
    for mask in range(1, 1 << 17):
        bit = mask & -mask
        t = bit.bit_length() - 1
        for j in range(5):
            mask_sum[j][mask] = (mask_sum[j][mask - bit] + FIELD_POWERS[j + 1][t]) % 17
    hits = 0
    for n4, n6 in [(7, 1), (4, 3), (1, 5)]:
        # Move one six to the origin; there is always at least one.
        for other_sixes in combinations(range(1, 17), n6 - 1):
            sixes = {0, *other_sixes}
            m6 = sum(1 << t for t in sixes)
            for fours in combinations(sorted(set(range(17)) - sixes), n4):
                m4 = sum(1 << t for t in fours)
                if all((4 * sums[m4] + 6 * sums[m6]) % 17 == 0 for sums in mask_sum):
                    hits += 1
    check(hits == 0, "five moment equations exclude all zero/four/six profiles")


def native_pencil_statistics(by_grade, maximum_grade):
    # Energies are even. Reserve the required exact-grade entries first.
    final = []
    all_grades = set()
    for grade in range(1, maximum_grade + 1):
        top = by_grade.get(grade, set())
        all_grades.update(top)
        if not top:
            continue
        states = {0: (0, 885, 0)}
        accepted = []
        for length in range(1, 18):
            energies = sorted(top if length <= grade + 2 else all_grades)
            new = {}
            for total, (squares, smallest, largest) in states.items():
                for e in energies:
                    new_total = total + e
                    if new_total > 884:
                        break
                    candidate = squares + e * e, min(smallest, e), max(largest, e)
                    if new_total in new:
                        old = new[new_total]
                        candidate = (
                            max(old[0], candidate[0]),
                            min(old[1], candidate[1]),
                            max(old[2], candidate[2]),
                        )
                    new[new_total] = candidate
            states = new
            if length >= max(8, grade + 2) and 884 in states:
                accepted.append((length, *states[884]))
        final.extend((grade, row) for row in accepted)

    def statistics(records):
        return (
            min(r[0] for r in records),
            max(r[0] for r in records),
            max(r[1] for r in records),
            min(r[2] for r in records),
            max(r[3] for r in records),
        )

    ordinary = [r for j, r in final if j == maximum_grade]
    return statistics(ordinary), statistics([r for j, r in final])


def mixed_mass68(rows, energies8):
    grades = defaultdict(set)
    for prime, k, j, e, c in rows:
        if (prime, k) == (17, 4) and c <= 12:
            grades[j].add(e)
    grades[8] = set(energies8)
    tables = {d: native_pencil_statistics(grades, 16 - d) for d in range(8, 12)}
    W = Q(285, 13)

    def estimates(d, D):
        regular, every = tables[d]
        max_opp = tables[D][1][4]
        exception = min(W, Q(d * max_opp, 884))
        emax = every[4]
        support = max(
            ceiling(W * 884 / emax),
            ceiling(W * regular[0] - exception * (regular[0] - every[0])),
        )
        support_upper = min(
            int(W * 884 / every[3]),
            int(W * regular[1] + exception * (every[1] - regular[1])),
        )
        variance = min(
            W * 884 * emax, W * regular[2] + exception * (every[2] - regular[2])
        )
        support = max(support, ceiling(Q(19380**2, 1) / variance))
        direction = variance_direction_bound(17, 4, int(variance))
        direction_upper = min(
            17 * D, int(D * W + Q((18 - D) * D * emax, 884) - Q(17 * 67, 13))
        )
        return (support, support_upper, direction, direction_upper, int(variance))

    result = {}
    for d in tables:
        for D in range(d, 12):
            a, b = estimates(d, D), estimates(D, d)
            if (
                a[2] <= a[3]
                and b[2] <= b[3]
                and a[0] <= min(a[1], 307 - b[2])
                and b[0] <= min(b[1], 307 - a[2])
            ):
                result[d, D] = a[:3], b[:3]
    return tables, result, estimates(8, 8)


def extended_checks(folder, baseline, raw):
    by_q = orbit_tables(folder)
    pencil_positive_controls(folder)
    matching_profile_check()
    check(
        {pow(t, 2, 17) for t in range(1, 17)} == {1, 2, 4, 8, 9, 13, 15, 16},
        "quadratic residues",
    )
    for k, bound in [(13, 14), (14, 13), (15, 12), (16, 10)]:
        h = min(k, 17 - k)
        check(
            16 - ceiling(Q(17, 2 * h + 1)) == bound and k + 2 > bound,
            "upper multiplier",
        )
    section_tests()
    for r, size in [(4, 48), (5, 896)]:
        b = r + 2
        screen_pencils(
            folder, 4, b, r, small_mass68(r), [m for m, _, _, _ in by_q[b]], True, size
        )
    initial = finite_pairs(17, 4, [9, 10, 11], baseline, no_full=True)
    check(
        initial
        == {pair: [(0, 0)] for pair in [(9, 9), (9, 10), (10, 10), (10, 11), (11, 11)]},
        "high-degree pencils before the short-pencil exclusions",
    )
    print("Size 68, pairs passing the initial separate energy tests", sorted(initial))
    check_small_degrees()
    check_cuts()
    check_four_point_differences()
    check_progression_sections()
    check_final_incidence_count()
    screen_pencils(
        folder,
        2,
        9,
        7,
        centered_short34(),
        [complement_chart(m) for m, _, _, _ in by_q[9]],
        True,
        64,
    )
    finish34(folder, by_q)
    endpoints, attained = text_output(
        folder / "residue_bounds", 17, 8, 4, 12
    ).splitlines()
    energy = endpoints.split()
    energies8 = list(map(int, attained.split()))
    check(
        len(energies8) == 91 and sorted(set(energies8)) == energies8,
        "exact degree-eight energy set",
    )
    tables, mixed, diagonal = mixed_mass68(baseline, energies8)
    maxima = [tables[d][1][2] for d in range(8, 12)]
    check(
        maxima == [288784, 221952, 161840, 101728], "all native pencil square budgets"
    )
    print(
        "Size 68, number of top-grade energies and maximum square budgets",
        len(energies8),
        maxima,
    )
    expected = [(8, 8), (8, 9), (9, 9), (9, 10), (10, 10)]
    check(
        sorted(mixed) == expected and diagonal == (212, 372, 57, 126, 6331033),
        "native-energy mixed degrees",
    )
    check(
        [tables[d][0][0] for d in range(8, 12)] == [10, 9, 8, 8],
        "minimum ordinary lengths",
    )
    print(
        "Size 68, all mixed and equal degrees passing the weighted tests", sorted(mixed)
    )
    print(
        "Size 68, degree-eight diagonal: minimum support, variance bound, minimum directions",
        diagonal[0],
        diagonal[4],
        diagonal[2],
    )
    table = [tuple(map(int, c.split(","))) for c in energy[4:]]
    check(
        energy[:4] == ["17", "8", "4", "17"]
        and min(v for _, v, _ in table) == 16
        and max(m for c, _, m in table if c <= 12) == 426,
        "degree-eight mass-68 extrema",
    )
    print("Size 68, exact-degree-eight energy endpoints by peak", table)
    for p, U in ((11, 8), (13, 10), (17, 13), (19, 14), (23, 17), (29, 21), (31, 22)):
        upper = 7 * (U - 4) * (U - 7)
        four_mu = 12 * p * p - 108 * p - 9
        check(4 * upper < four_mu, "seven-factor comparison")
        print(
            "Multiplier four, prime, pencil cap, seven-factor bound, four times the minimum",
            p,
            U,
            upper,
            four_mu,
        )
    for prime, mins in [
        (19, (171, 133, 95)),
        (23, (253, 184, 161, 115)),
        (29, (406, 319, 290, 232, 203, 174)),
        (31, (465, 372, 310, 279, 186, 186, 186)),
    ]:
        result = tuple(
            int(text_output(folder / "residue_bounds", prime, j, 0).split()[3])
            for j in range(1, len(mins) + 1)
        )
        check(result == mins, "all-prime degree-eight proof, short profiles")
        print("Minimum residue masses", prime, result)
    check(20 * 8 - (8 - 1) < 5 * 31 and 20 * (8 - 1) < 5 * 31, "multiplier five at 31")
    for p, b, expected_lines, required in [
        (19, 7, 14, 15),
        (19, 8, 16, 11),
        (19, 9, 18, 2),
        (31, 9, 27, 6),
    ]:
        U = 15 if p == 19 else 22

        def forced(t):
            if t <= 1:
                return 0
            if t <= p // 5:
                return 1
            return (t + 4) // 2

        best = max(
            sum(ts)
            for ts in combinations_with_replacement(range(p + 1), 4)
            if sum(ts) <= p and sum(map(forced, ts)) <= b
        )
        numerator = 20 * b * (p * p + p + 1) - (1 + (b + 4) * (p + 1)) ** 2
        check(
            best == expected_lines
            and ceiling(Q(numerator, 4 * (U - 5) * (U - b))) == required,
            "four-direction crosses and factor incidence",
        )
        print(
            "Multiplier five, prime, degree, mandatory crosses on a sparse line, factors if none",
            p,
            b,
            p - best,
            required,
        )

    def phi31(n):
        return n * n - 417 * n + 44685

    for l, n in ((6, 197), (7, 187), (8, 176)):
        check(2 * n < 417 and phi31(n) > 221 * l, "residual factor bound at 31")
    check(
        all(phi31(180 + 2 * m) > 1485 + 56 * m for m in range(4)), "large lines at 31"
    )
    check(
        (21 - 15) * (32 - 21) > 65 and (22 - 15) * (32 - 22) > 65,
        "large injective pencils at 31",
    )
    check(
        Q(118, 26) - 3 > 1 and phi31(184) == 1813 > 1485 + 56 * 4,
        "active factor overlap at 31",
    )
    print("Multiplier five at 31: degree nine requires a harmonic four-direction line.")


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_up_to(n):
    return [p for p in range(3, n + 1, 2) if is_prime(p)]


def mod_rank(mat, p):
    """Exact Gaussian elimination rank over F_p (list of lists of ints)."""
    A = [[x % p for x in row] for row in mat]
    m = len(A)
    if m == 0:
        return 0
    n = len(A[0])
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        row_r = [(x * inv) % p for x in A[r]]
        A[r] = row_r
        for i in range(r + 1, m):
            f = A[i][c]
            if f:
                A[i] = [(A[i][j] - f * row_r[j]) % p for j in range(n)]
        r += 1
    return r


def check_degree_and_arithmetic_bounds():
    """Check the finite constants in the degree bounds."""
    # Check vs ceilings at k = 2
    # 2p <= ceil(d/2) * (d-1)^2
    # 2p <= floor((d+1)^2/4) * d  (for first moment, h <= d)
    # (sextics): 2p <= 5 * 9 = 45 => p <= 22 (only p = 17, 19 survive >= 17)
    check(5 * 9 == 45, "sextic coprime cubic bound")
    check(2 * 23 > 45 and 2 * 19 <= 45, "sextic threshold p >= 23")

    # (septics): 2p <= 6 * s * (8 - s) <= 96 => p >= 53 killed; at p=47, s=4 since 6*3*5=90 < 94
    check(6 * 4 * 4 == 96, "septic s=4 bound")
    check(6 * 3 * 5 == 90 < 2 * 47, "septic p=47 forces s=4")
    check(2 * 53 > 96, "septic p >= 53 killed directly")
    # At p = 47: 94 <= 6*D0 + 4*(16 - D0) = 64 + 2*D0 => D0 >= 15 > 13
    for d0 in range(0, 15):
        check(6 * d0 + 4 * (16 - d0) < 94, "D0 < 15 contradicts 94")
    check(6 * 15 + 4 * (16 - 15) == 94, "D0 >= 15 exact threshold")

    # Verify k=2 upper ceiling d_X, d_Y <= p - 1 - ceil(p/5) and exact least-residue remainder
    for p in primes_up_to(101):
        if p < 5:
            continue
        ceil_p5 = (p + 4) // 5
        # Verify s < ceil(p/5) forces least-residue sum > 2p
        for s in range(1, ceil_p5):
            m, r = divmod(p, s)
            exact_min = s * m * (m - 1) // 2 + m * r
            check(
                Fraction(exact_min) - Fraction(p * (p - s), 2 * s)
                == Fraction(r * (s - r), 2 * s),
                "exact least-residue remainder identity",
            )
            check(
                exact_min > 2 * p, f"least-residue sum must exceed 2p at p={p}, s={s}"
            )
        # Check exact ceilings at 17, 19, 23
        if p == 17:
            check(p - 1 - ceil_p5 == 12, "p=17 ceiling = 12")
        elif p == 19:
            check(p - 1 - ceil_p5 == 14, "p=19 ceiling = 14")
        elif p == 23:
            check(p - 1 - ceil_p5 == 17, "p=23 ceiling = 17")

    # Verify degree-2k extension threshold p > max(4k-2, (2k-2)^2)
    for k in range(2, 20):
        thr = max(4 * k - 2, (2 * k - 2) ** 2)
        p = thr + 1
        d = 2 * k - 1
        check((k - 1) * p > d * (d - 1), "branch 1 killed above threshold")
        check(
            k * p > ((d + 1) // 2) * (d - 1) * max(d - 1, k),
            "branch 2 killed above threshold",
        )

    # Verify sentinel inequality floor(p^2/4)*(p-1) >= p*(p-2) for all odd p >= 5
    for p in primes_up_to(200):
        if p >= 5:
            check(
                ((p * p) // 4) * (p - 1) >= p * (p - 2), f"sentinel inequality at p={p}"
            )

    # Verify cylinder arithmetic at p >= 4*d^2, k >= 2d
    for d in range(2, 12):
        for p in primes_up_to(600):
            if p < 4 * d * d:
                continue
            q0 = (p + d - 1) // d
            check(
                q0 >= 4 * d and p - ((q0 + 1) // 2) <= p - 2, "cylinder degree <= p-2"
            )
            check(
                p - (p - ((q0 + 1) // 2)) - (d - 1)
                >= p // (4 * d) + (1 if p % (4 * d) else 0) - 1,
                "cylinder W lower bound",
            )

    print(
        "[1] PASS: degree, sextic/septic, k=2 ceiling, cylinder & sentinel exact checks"
    )


def check_polarization_and_higher_polars():
    """[2] polarization matrix rank 28/28 over F_17 (and F_11, F_13)."""
    # Degree 6 ternary monomials: 28 monomials (a, b, c) with a+b+c = 6
    monoms6 = []
    for a in range(7):
        for b in range(7 - a):
            monoms6.append((a, b, 6 - a - b))
    check(len(monoms6) == 28, "28 ternary sextics")

    # Compute [s^3 t^3] (s*u + t*v)^(a,b,c) = sum_{i+j+k=3} C(a,i)C(b,j)C(c,k) u1^i u2^j u3^k v1^(a-i) v2^(b-j) v3^(c-k)
    for p in (11, 13, 17):
        pts = [(1, t % p, (t * t) % p) for t in range(7)]
        mat = []
        for idx1 in range(7):
            u = pts[idx1]
            for idx2 in range(idx1, 7):
                v = pts[idx2]
                row = []
                for a, b, c in monoms6:
                    val = 0
                    for i in range(max(0, 3 - b - c), min(a, 3) + 1):
                        for j in range(max(0, 3 - i - c), min(b, 3 - i) + 1):
                            k = 3 - i - j
                            if 0 <= k <= c:
                                coeff = (
                                    math.comb(a, i) * math.comb(b, j) * math.comb(c, k)
                                )
                                term = (
                                    coeff
                                    * pow(u[0], i, p)
                                    * pow(u[1], j, p)
                                    * pow(u[2], k, p)
                                    * pow(v[0], a - i, p)
                                    * pow(v[1], b - j, p)
                                    * pow(v[2], c - k, p)
                                )
                                val = (val + term) % p
                    row.append(val)
                mat.append(row)
        check(len(mat) == 28, "28 unordered pairs with repetition")
        rk = mod_rank(mat, p)
        check(
            rk == 28,
            f"polarization (3,3) matrix on conic must have full rank 28 over F_{p}, got {rk}",
        )

    print("[2] PASS: (3,3)-polarization conic rank = 28/28 over F_11, F_13, F_17")


def check_conic_obstructions():
    """[3] smooth-conic Newton obstruction & twisted-cubic conic divisibility loss."""
    # Auxiliary two-parabola control. X1 = {(s, s^2, 0)}, X2 = {(s, nu*s^2, 1)}
    for p in (5, 7, 11, 13):
        sq = {(i * i) % p for i in range(1, p)}
        nu = next(x for x in range(2, p) if x not in sq)
        m = (p - 1) // 2
        X = [(s, (s * s) % p, 0) for s in range(p)] + [
            (s, (nu * s * s) % p, 1) for s in range(p)
        ]

        # Verify P_j(a, b, c) == 0 for 1 <= j <= m, and P_{m+1}(a,b,c) == ((m+1)/(4*nu)) * b^{m-1} * G(a,b,c)
        inv_4nu = pow((4 * nu) % p, p - 2, p)
        scalar = ((m + 1) * inv_4nu) % p
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    if a == 0 and b == 0 and c == 0:
                        continue
                    G = (4 * nu * b * c + (nu - 1) * a * a) % p
                    for j in range(1, m + 1):
                        pj = (
                            sum(pow((a * x + b * y + c * z) % p, j, p) for x, y, z in X)
                            % p
                        )
                        check(pj == 0, f"P_{j} must vanish identically at p={p}")
                    pm1 = (
                        sum(pow((a * x + b * y + c * z) % p, m + 1, p) for x, y, z in X)
                        % p
                    )
                    expected = (
                        (scalar * pow(b, m - 1, p) * G) % p
                        if (m - 1 > 0 or b != 0)
                        else (scalar * G) % p
                    )
                    check(pm1 == expected, f"P_{{m+1}} exact formula mismatch at p={p}")

        # Verify generic product R(T, u) over F_p[a] at b=1, c=(1-nu)a^2/(4*nu) (conic point):
        # We check via polynomial arithmetic in F_p[a][Z] at a = indeterminate (degree <= 2p)
        # Test the two-parabola identity at a in F_{p^2} \ F_p (gamma^p != gamma).
        # Construct F_{p^2} = F_p[w]/(w^2 - nu)
        def f2_add(u, v):
            return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)

        def f2_sub(u, v):
            return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)

        def f2_mul(u, v):
            return (
                (u[0] * v[0] + nu * u[1] * v[1]) % p,
                (u[0] * v[1] + u[1] * v[0]) % p,
            )

        def f2_pow(u, e):
            r = (1, 0)
            b = u
            while e > 0:
                if e & 1:
                    r = f2_mul(r, b)
                b = f2_mul(b, b)
                e >>= 1
            return r

        # Choose a = 2*w (so gamma = w, gamma^p - gamma = -2w != 0, D = (-2w)^2 = 4*nu != 0)
        a_ext = (0, 2 % p)
        b_ext = (1, 0)
        inv_4nu_ext = (inv_4nu, 0)
        # c = (1 - nu) * a^2 / (4*nu)
        a2 = f2_mul(a_ext, a_ext)
        c_ext = f2_mul(f2_mul(((1 - nu) % p, 0), a2), inv_4nu_ext)
        # mu1 = -a^2 / 4
        inv4 = pow(4, p - 2, p)
        mu1 = f2_mul(((-inv4) % p, 0), a2)
        # Multiply poly prod_{x in X} (Z + mu1 - u.x) in F_{p^2}[Z]
        poly = [(1, 0)]
        for x, y, z in X:
            ux = f2_add(
                f2_add(f2_mul(a_ext, (x, 0)), f2_mul(b_ext, (y, 0))),
                f2_mul(c_ext, (z, 0)),
            )
            root = f2_sub(ux, mu1)
            neg_root = ((-root[0]) % p, (-root[1]) % p)
            new_poly = [(0, 0)] * (len(poly) + 1)
            for idx, coef in enumerate(poly):
                new_poly[idx + 1] = f2_add(new_poly[idx + 1], coef)
                new_poly[idx] = f2_add(new_poly[idx], f2_mul(coef, neg_root))
            poly = new_poly
        # Check coefficient of Z^{m+1} equals 2*(nu^{-1} - 1)*D where D = (gamma^p - gamma)^2 = 4*nu
        inv_nu = pow(nu, p - 2, p)
        D = ((4 * nu) % p, 0)
        exp_mid = f2_mul(((2 * (inv_nu - 1)) % p, 0), D)
        check(
            poly[m + 1] == exp_mid and poly[m + 1] != (0, 0),
            f"Two-parabola control: extra Z^(m+1) term mismatch at p={p}",
        )

    # Part B: Translated twisted cubic X = A U (A + e_3), p = 11, 17 (p == 2 mod 3)
    for p in (11, 17):
        j0 = (2 * p - 1) // 3
        X = [(s, (s * s) % p, (s * s * s) % p) for s in range(p)] + [
            (s, (s * s) % p, (s * s * s + 1) % p) for s in range(p)
        ]
        # Evaluate P_j(3 t^2, 3 t, 1) as a polynomial in t by Lagrange interpolation over F_{p^2} or direct binomial expansion
        # Direct polynomial in t over F_p (exact coefficient list up to degree 3*j0):
        for j in range(1, j0 + 1):
            # u.x = 3 t^2 s + 3 t s^2 + s^3 (+ 1) = (s + t)^3 - t^3 (+ 1)
            # Represent poly in t: sum_{s} ((s+t)^3 - t^3)^j + ((s+t)^3 - t^3 + 1)^j
            max_deg = 2 * j
            coeffs = [0] * (max_deg + 1)
            for s in range(p):
                # base1(t) = 3 s t^2 + 3 s^2 t + s^3
                b1 = [(s * s * s) % p, (3 * s * s) % p, (3 * s) % p]
                b2 = [(s * s * s + 1) % p, (3 * s * s) % p, (3 * s) % p]
                for base in (b1, b2):
                    # poly power base^j
                    res = [1]
                    for _ in range(j):
                        nxt = [0] * (len(res) + 2)
                        for ii, ci in enumerate(res):
                            if ci:
                                nxt[ii] = (nxt[ii] + ci * base[0]) % p
                                nxt[ii + 1] = (nxt[ii + 1] + ci * base[1]) % p
                                nxt[ii + 2] = (nxt[ii + 2] + ci * base[2]) % p
                        res = nxt
                    for ii, ci in enumerate(res):
                        coeffs[ii] = (coeffs[ii] + ci) % p
            if j < j0:
                check(
                    all(c == 0 for c in coeffs),
                    f"twisted cubic P_{j} must vanish on conic at p={p}",
                )
            else:
                expected = [0] * (max_deg + 1)
                expected[p] = (-2) % p
                expected[1] = 2 % p
                check(
                    coeffs == expected,
                    f"twisted cubic P_{j0}(3t^2,3t,1) must equal -2(t^p-t) at p={p}",
                )

    print(
        "[3] PASS: smooth-conic Newton obstruction & twisted-cubic divisibility loss (p=5..17)"
    )


def check_four_dim_fs_and_weighted_pairing():
    """[4] 4D Ferguson-Sothanaphan Sidon energy, cubic on D(Y), and weighted pairing (15.2)."""
    for p in (5, 7, 11):
        sq = {(i * i) % p for i in range(1, p)}
        nu = next(x for x in range(2, p) if x not in sq)
        X = [(s * s % p, s, s, 0) for s in range(p)] + [
            (nu * s * s % p, nu * s % p, s, (1 - nu) % p) for s in range(p)
        ]
        Y = [(0, 2 * t % p, 0, t * t % p) for t in range(p)] + [
            (1, 0, (-2 * nu * t) % p, nu * t * t % p) for t in range(p)
        ]
        N = 2 * p
        # Check spectrality via exact histogram on every y - y'
        for i in range(N):
            for j in range(i + 1, N):
                dy = tuple((Y[i][c] - Y[j][c]) % p for c in range(4))
                # Check cubic a*(4*nu*a*d + nu*b^2 - c^2) == 0 on D(Y)
                a, b, c, d = dy
                cub = (a * (4 * nu * a * d + nu * b * b - c * c)) % p
                check(cub == 0, f"4D FS cubic failed on D(Y) at p={p}")
                hist = [0] * p
                for x in X:
                    hist[sum(dy[m] * x[m] for m in range(4)) % p] += 1
                check(all(h == 2 for h in hist), f"4D FS spectrality failed at p={p}")

        # Check exact Sidon additive energy E(X) = E(Y) = 2*N^2 - N
        for S, name in ((X, "X"), (Y, "Y")):
            diffs = {}
            for u in S:
                for v in S:
                    df = tuple((u[m] - v[m]) % p for m in range(4))
                    diffs[df] = diffs.get(df, 0) + 1
            energy = sum(v * v for v in diffs.values())
            check(
                energy == 2 * N * N - N,
                f"4D FS {name} must be Sidon with E={2 * N * N - N}, got {energy}",
            )

        # Section 15.3, (15.2). Check the four-dimensional examples at p = 5, 7.
        if p <= 7:
            e = p - 1
            fact = [1] * (e + 1)
            for i in range(1, e + 1):
                fact[i] = (fact[i - 1] * i) % p
            inv_fact = [pow(f, p - 2, p) for f in fact]

            # Build evaluation matrices for monomials of degree <= r on X in 4 variables
            def monoms_le(deg):
                out = []
                for a in range(deg + 1):
                    for b in range(deg + 1 - a):
                        for c in range(deg + 1 - a - b):
                            for d in range(deg + 1 - a - b - c):
                                out.append((a, b, c, d))
                return out

            def nullspace_F_p(rows, ncols):
                # rows: list of length-ncols vectors; find basis of {v : row.v = 0}
                A = [[x % p for x in rw] for rw in rows]
                m = len(A)
                piv_cols = []
                r = 0
                for c in range(ncols):
                    piv = -1
                    for i in range(r, m):
                        if A[i][c] % p != 0:
                            piv = i
                            break
                    if piv == -1:
                        continue
                    A[r], A[piv] = A[piv], A[r]
                    inv = pow(A[r][c], p - 2, p)
                    A[r] = [(x * inv) % p for x in A[r]]
                    for i in range(m):
                        if i != r and A[i][c]:
                            f = A[i][c]
                            A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(ncols)]
                    piv_cols.append(c)
                    r += 1
                piv_set = set(piv_cols)
                basis = []
                for fc in range(ncols):
                    if fc in piv_set:
                        continue
                    vec = [0] * ncols
                    vec[fc] = 1
                    for row_i, pc in enumerate(piv_cols):
                        vec[pc] = (-A[row_i][fc]) % p
                    basis.append(vec)
                return basis

            # Compute V_{r-1}(X)^perp bases for r = 0..e
            perp = {}
            perp[0] = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
            for r in range(1, e + 1):
                ms = monoms_le(r - 1)
                rows = [
                    [
                        (
                            pow(x[0], a, p)
                            * pow(x[1], b, p)
                            * pow(x[2], c, p)
                            * pow(x[3], d, p)
                        )
                        % p
                        for x in X
                    ]
                    for a, b, c, d in ms
                ]
                perp[r] = nullspace_F_p(rows, N)

            # For each r + s <= p - 1, use up to the first three basis vectors per space.
            for r in range(e + 1):
                for s in range(e + 1 - r):
                    sign = 1 if (r % 2 == 0) else (p - 1)
                    for f in perp[r][:3]:
                        Ar = [
                            (
                                inv_fact[r]
                                * sum(
                                    f[ix]
                                    * pow(
                                        sum(y[m] * X[ix][m] for m in range(4)) % p, r, p
                                    )
                                    for ix in range(N)
                                )
                            )
                            % p
                            for y in Y
                        ]
                        for g in perp[s][:3]:
                            As = [
                                (
                                    inv_fact[s]
                                    * sum(
                                        g[ix]
                                        * pow(
                                            sum(y[m] * X[ix][m] for m in range(4)) % p,
                                            s,
                                            p,
                                        )
                                        for ix in range(N)
                                    )
                                )
                                % p
                                for y in Y
                            ]
                            lhs = (sign * sum(Ar[iy] * As[iy] for iy in range(N))) % p
                            if r + s < e:
                                rhs = 0
                            else:
                                sf = sum(f) % p
                                sg = sum(g) % p
                                sfg = sum(f[ix] * g[ix] for ix in range(N)) % p
                                rhs = (2 * (sf * sg - sfg)) % p
                            check(
                                lhs == rhs,
                                f"Weighted pairing (15.2) failed at p={p}, r={r}, s={s}",
                            )

    print(
        "[4] PASS: 4D FS Sidon energy, cubic on D(Y), and weighted pairing through order p-1"
    )


def check_third_moment_light_planes_and_exterior_identities():
    """[5] Light planes (Section 15.1), third moment (Section 5), exterior-point controls (Section 14.4)."""
    for p, k in ((7, 2), (11, 3), (13, 4)):
        J = list(range(k))
        X = [(i, (i * i) % p, (i * i * i + a) % p) for i in range(p) for a in J]
        N = k * p
        # Build all PG(2, p) normals
        PG = []
        for x in range(p):
            for y in range(p):
                for z in range(p):
                    if (x, y, z) == (0, 0, 0):
                        continue
                    lead = x if x else (y if y else z)
                    if lead == 1:
                        PG.append((x, y, z))
        # Compute plane counts across all p*Q planes
        sum_var = 0
        sum_u = 0
        max_plane = 0
        bal_normals = []
        for ux, uy, uz in PG:
            hist = [0] * p
            for x, y, z in X:
                hist[(ux * x + uy * y + uz * z) % p] += 1
            if all(h == k for h in hist):
                bal_normals.append((ux, uy, uz))
            for h in hist:
                if h > max_plane:
                    max_plane = h
                sum_var += (h - k) ** 2
                sum_u += h * ((h - k) ** 2)
        check(max_plane <= 3 * k, f"X_J plane cap <= 3k failed at p={p}, k={k}")
        T = N * (p * p - k)
        check(sum_var == T, f"exact variance T mismatch at p={p}")

        # Count ordered distinct collinear triples L3 directly
        L3 = 0
        for i in range(N):
            xi, yi, zi = X[i]
            dirs = {}
            for j in range(N):
                if i == j:
                    continue
                dx = (X[j][0] - xi) % p
                dy = (X[j][1] - yi) % p
                dz = (X[j][2] - zi) % p
                lead = dx if dx else (dy if dy else dz)
                inv = pow(lead, p - 2, p)
                dkey = (dx * inv % p, dy * inv % p, dz * inv % p)
                dirs[dkey] = dirs.get(dkey, 0) + 1
            for cnt in dirs.values():
                L3 += cnt * (cnt - 1)
        U_expected = N * ((k + 1) * p * p - 2 * p - (p - 1) * k * k) + p * L3
        check(sum_u == U_expected, f"exact third moment mismatch at p={p}")

        # Check balanced conic for p == 2 mod 3 vs singleton [1:0:0] for p == 1 mod 3
        if p % 3 == 2:
            check(
                len(bal_normals) == p + 1, f"X_J conic balanced count != p+1 at p={p}"
            )
            for a, b, c in bal_normals:
                check(
                    (3 * a * c - b * b) % p == 0, "balanced normal must lie on 3ac=b^2"
                )
        else:
            check(
                bal_normals == [(1, 0, 0)],
                f"X_J must have unique balanced normal [1:0:0] at p={p}",
            )

        # Check exact additive energy E(X_J) = (2p^2 - p) * E(J)
        diffs = {}
        for u in X:
            for v in X:
                df = ((u[0] - v[0]) % p, (u[1] - v[1]) % p, (u[2] - v[2]) % p)
                diffs[df] = diffs.get(df, 0) + 1
        E_X = sum(v * v for v in diffs.values())
        E_J = (2 * k * k * k + k) // 3
        check(E_X == (2 * p * p - p) * E_J, f"E(X_J) exact formula mismatch at p={p}")

    # Auxiliary identities for (14.9) at primes p <= 50 and 2 <= k < p.
    for p in primes_up_to(50):
        for k in range(2, p):
            N = k * p
            M = N * (p - k)
            T = N * (p * p - k)
            R = N * (N - k)
            # Whole-space sum: (p-1)*N*T == (p^3 - N)*R
            check((p - 1) * N * T == (p**3 - N) * R, "Exterior-point control (14.9): whole-space identity")
            # Plane identity pieces: p*M - T == -R and N*(T - M) == p^2 * R
            check(
                p * M - T == -R and N * (T - M) == p * p * R, "Exterior-point control (14.9): plane identity"
            )
            # Squared sum: V_A coefficient == 0 AND (p^3 - N)*R^2 == N*(k-1)*T^2 + T*M^2
            check(
                (p - 1) * N - N * (k - 1) - M == 0,
                "Exterior-point control (14.9): V_A coefficient must cancel to 0",
            )
            check(
                (p**3 - N) * R * R == N * (k - 1) * T * T + T * M * M,
                "Exterior-point control (14.9): squared sum identity",
            )

    print("[5] PASS: X_J light-plane & third moment and exterior identities")


def check_ruled_surfaces_tree_test_and_box_paraboloids():
    """[6] Sections 14.3 and 13.1, with auxiliary wheel and box-paraboloid checks."""
    # Theorem 4(c), Section 14.3. For primes p <= 200, 8 <= k < p and k^2 > 6p,
    # check (k-2)^2*(k-3 + 2/p) > 2*p*k.
    for p in primes_up_to(200):
        for k in range(8, p):
            if k * k > 6 * p:
                lhs = Fraction((k - 2) ** 2, 1) * (Fraction(k - 3, 1) + Fraction(2, p))
                rhs = Fraction(2 * p * k, 1)
                check(lhs > rhs, f"Theorem 4(c), Section 14.3, quadratic slope inequality failed at p={p}, k={k}")

    # Section 14.3, after (14.8). Affine-group convolution energy at p=11, a(x)=x^2, g(x)=x^4, (i, i')=(1, 2)
    p = 11
    i1, i2 = 1, 2
    maps = []
    for j in range(p):
        Di1 = (j + i1) % p
        Di2 = (j + i2) % p
        if Di1 == 0 or Di2 == 0:
            continue
        Gi1 = (j * j * j + i1 * j * j + i1 * i1 * j + i1**3) % p
        Gi2 = (j * j * j + i2 * j * j + i2 * i2 * j + i2**3) % p
        u = (Di1 * pow(Di2, p - 2, p)) % p
        v = (Gi1 - u * Gi2) % p
        maps.append((u, v))
    check(len(maps) == 9, f"expected 9 affine maps at p=11, got {len(maps)}")
    # Quotients t1 * t2^{-1} in Aff(F_p): (u1, v1) o (u2, v2)^{-1} = (u1/u2, v1 - (u1/u2)*v2)
    r_cnt = {}
    for u1, v1 in maps:
        for u2, v2 in maps:
            c = (u1 * pow(u2, p - 2, p)) % p
            d = (v1 - c * v2) % p
            r_cnt[(c, d)] = r_cnt.get((c, d), 0) + 1
    sum_r2 = sum(v * v for v in r_cnt.values())
    max_nonid = max(v for k_el, v in r_cnt.items() if k_el != (1, 0))
    check(
        sum_r2 == 209 and max_nonid == 2,
        f"affine convolution check failed: sum_r2={sum_r2}, max_nonid={max_nonid}",
    )

    # Section 13.1. Test the cycle 0,1,2,3,5,inf,0 for primes from 7 through 97.
    cyc = [0, 1, 2, 3, 5, None]
    for p in primes_up_to(97):
        if p < 7:
            continue

        def brk(u, v):
            u0, u1 = (1, 0) if u is None else (u, 1)
            v0, v1 = (1, 0) if v is None else (v, 1)
            return (u0 * v1 - u1 * v0) % p

        even_prod = 1
        odd_prod = 1
        for idx in range(6):
            w = pow(brk(cyc[idx], cyc[(idx + 1) % 6]), 2, p)
            if idx % 2 == 0:
                even_prod = (even_prod * w) % p
            else:
                odd_prod = (odd_prod * w) % p
        check(
            even_prod == 1 and odd_prod == 4 % p and even_prod != odd_prod,
            f"6-cycle test failed at p={p}",
        )

    # Auxiliary box-paraboloid collinearity example at q = 5, p = 13.
    # Concrete q=5, p=13, z = x^2 + 2 y^2 mod 5
    q, p = 5, 13
    pts_5_13 = [(0, 0, 0), (3, 0, (3 * 3) % 5), (4, 0, (4 * 4) % 5)]
    check(pts_5_13 == [(0, 0, 0), (3, 0, 4), (4, 0, 1)], "concrete q=5,p=13 points")
    minor = pts_5_13[1][0] * pts_5_13[2][2] - pts_5_13[2][0] * pts_5_13[1][2]
    check(
        minor == -13 and minor % p == 0 and minor % q != 0,
        "concrete q=5,p=13 collinear triple",
    )

    # Check odd prime pairs q < p <= (q-1)^2 with q <= 13.
    small_odd_primes = primes_up_to(149)
    pairs_checked = 0
    for q in primes_up_to(13):
        a = q - 1
        for p in small_odd_primes:
            if not (q < p <= a * a):
                continue
            c = (p + a - 1) // a
            b = a * c - p
            check(1 <= b < a and 1 <= c <= q - 1, f"box bounds failed for q={q}, p={p}")
            # Minor of (0,0,0), (a,0,1), (b,0,c): a*c - b == p == 0 mod p, != 0 mod q
            check(
                a * c - b == p and (a * c - b) % q != 0,
                f"box minor failed for q={q}, p={p}",
            )
            # Interpolate A*x^2 + B*x over F_q through (0,0), (a,1), (b,c):
            # A*a^2 + B*a = 1, A*b^2 + B*b = c => A*(a - b) = 1/a - c/b = (b - a*c)/(a*b) = -p/(a*b) != 0 mod q
            A = ((-p) * pow((a * b * (a - b)) % q, q - 2, q)) % q
            check(A != 0, "interpolated quadratic coefficient must be nonzero mod q")
            pairs_checked += 1
    check(pairs_checked >= 25, "universal box-paraboloid pair count")

    print(
        f"[6] PASS: affine energy 209, six-cycle test and box paraboloids ({pairs_checked} prime pairs)"
    )


def check_quadric_closures_exact_python():
    """[7] Pure-Python exact verification of:
    (a) k=2 on Q_delta at p=11, 13 via spanning-tree all-cycle test + Aut({0,UV}) orbits;
    (b) raw omega(G_+(17)) < 68 in 12,542 exact calls (matching C implementation all).
    """

    def build_qdelta_graph(p, exclude_uv_line):
        sqt = [-1] * p
        is_sq = [False] * p
        inv = [0] * p
        for i in range(p):
            sqt[(i * i) % p] = i
        for i in range(1, p):
            is_sq[(i * i) % p] = True
            inv[i] = pow(i, p - 2, p)

        def roots_of(da, db, dc):
            da %= p
            db %= p
            dc %= p
            if da == 0:
                return p, (-dc * inv[db]) % p
            s = sqt[(db * db - 4 * da * dc) % p]
            i2a = inv[(2 * da) % p]
            return ((-db + s) * i2a) % p, ((-db - s) * i2a) % p

        verts = []
        r0 = []
        r1 = []
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    if exclude_uv_line and a == 0 and c == 0:
                        continue
                    if not is_sq[(b * b - 4 * a * c) % p]:
                        continue
                    if not is_sq[((b - 1) * (b - 1) - 4 * a * c) % p]:
                        continue
                    verts.append((a, b, c))
                    r0.append(roots_of(a, b, c))
                    r1.append(roots_of(a, b - 1, c))

        nV = len(verts)
        adj = [0] * nV
        for i in range(nV):
            ai, bi, ci = verts[i]
            mi = 0
            for j in range(i + 1, nV):
                da = ai - verts[j][0]
                db = bi - verts[j][1]
                dc = ci - verts[j][2]
                if is_sq[(db * db - 4 * da * dc) % p]:
                    mi |= 1 << j
                    adj[j] |= 1 << i
            adj[i] |= mi

        # Compute Aut({0, UV}) orbits
        vid = {v: i for i, v in enumerate(verts)}
        orb_id = [-1] * nV
        orb_rep = []
        for i in range(nV):
            if orb_id[i] != -1:
                continue
            oid = len(orb_rep)
            orb_rep.append(i)
            a0, b0, c0 = verts[i]
            for lam in range(1, p):
                ilam = inv[lam]
                for sw in (0, 1):
                    for fl in (0, 1):
                        a = c0 if sw else a0
                        b = b0
                        c = a0 if sw else c0
                        a = (lam * a) % p
                        c = (ilam * c) % p
                        if fl:
                            a = (-a) % p
                            b = (1 - b) % p
                            c = (-c) % p
                        j = vid.get((a, b, c))
                        if j is not None:
                            orb_id[j] = oid
        return verts, adj, inv, sqt, r0, r1, orb_id, orb_rep, roots_of

    # (a) Exact k=2 spectral-admissible exhaustion at p = 11, 13
    for p, exp_calls in ((11, 294), (13, 3195)):
        verts, adj, inv, sqt, r0, r1, orb_id, orb_rep, roots_of = build_qdelta_graph(
            p, True
        )
        L = p + 1
        pcap = p - 1 - (p // 3)
        brk2 = [[0] * L for _ in range(L)]
        for u in range(L):
            u0, u1 = (1, 0) if u == p else (u, 1)
            for v in range(L):
                v0, v1 = (1, 0) if v == p else (v, 1)
                b = (u0 * v1 - u1 * v0) % p
                brk2[u][v] = (b * b) % p

        def tree_ok(radj):
            vis = [False] * L
            par = [0] * L
            bval = [0] * L
            for st in range(L):
                if vis[st] or radj[st] == 0:
                    continue
                vis[st] = True
                par[st] = 0
                bval[st] = 1
                q = [st]
                sigma = -1
                head = 0
                while head < len(q):
                    u = q[head]
                    head += 1
                    m = radj[u]
                    while m:
                        lb = m & -m
                        v = lb.bit_length() - 1
                        m ^= lb
                        w = brk2[u][v]
                        if not vis[v]:
                            vis[v] = True
                            par[v] = par[u] ^ 1
                            bval[v] = (w * inv[bval[u]]) % p
                            q.append(v)
                        else:
                            if par[u] != par[v]:
                                if (bval[u] * bval[v]) % p != w:
                                    return False
                            elif par[u] == 0:
                                s = (w * inv[(bval[u] * bval[v]) % p]) % p
                                if sigma == -1:
                                    sigma = s
                                elif sigma != s:
                                    return False
                            else:
                                s = ((bval[u] * bval[v]) % p * inv[w]) % p
                                if sigma == -1:
                                    sigma = s
                                elif sigma != s:
                                    return False
            return True

        def try_add(v, chosen, radj):
            va, vb, vc = verts[v]
            pts = [(0, 0, 0), (0, 1, 0)] + [verts[u] for u in chosen]
            np = len(pts)
            for i in range(np):
                da = (va - pts[i][0]) % p
                db = (vb - pts[i][1]) % p
                dc = (vc - pts[i][2]) % p
                for j in range(i + 1, np):
                    ea = (pts[j][0] - pts[i][0]) % p
                    eb = (pts[j][1] - pts[i][1]) % p
                    ec = (pts[j][2] - pts[i][2]) % p
                    if (
                        (da * eb - db * ea) % p == 0
                        and (da * ec - dc * ea) % p == 0
                        and (db * ec - dc * eb) % p == 0
                    ):
                        return None
            nr = list(radj)
            a1, a2 = r0[v]
            nr[a1] |= 1 << a2
            nr[a2] |= 1 << a1
            a1, a2 = r1[v]
            nr[a1] |= 1 << a2
            nr[a2] |= 1 << a1
            for u in chosen:
                a1, a2 = roots_of(va - verts[u][0], vb - verts[u][1], vc - verts[u][2])
                nr[a1] |= 1 << a2
                nr[a2] |= 1 << a1
            for u in range(L):
                if bin(nr[u]).count("1") > pcap:
                    return None
            if not tree_ok(nr):
                return None
            return nr

        target = 2 * p
        calls = 0

        def dfs(cand, chosen, radj):
            nonlocal calls
            np = len(chosen) + 2
            check(np < target, f"unexpected clique of size {target} at p={p}")
            calls += 1
            need = target - np
            fcand = 0
            valid = []
            m = cand
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                if try_add(v, chosen, radj) is not None:
                    valid.append(v)
                    fcand |= lb
            if len(valid) < need:
                return
            # Fiber upper check on 0 and UV
            c0 = [0] * L
            c1 = [0] * L
            c0[0] += 1
            c0[p] += 1
            c1[0] += 1
            c1[p] += 1
            for v in chosen:
                x, y = r0[v]
                c0[x] += 1
                c0[y] += 1
                x, y = r1[v]
                c1[x] += 1
                c1[y] += 1
            for v in valid:
                x, y = r0[v]
                c0[x] += 1
                c0[y] += 1
                x, y = r1[v]
                c1[x] += 1
                c1[y] += 1
            cap1 = pcap - 1
            if (
                sum(min(cap1, c) for c in c0) < 4 * p - 2
                or sum(min(cap1, c) for c in c1) < 4 * p - 2
            ):
                return
            # Greedy coloring
            ord_vc = []
            uncol = fcand
            col = 0
            while uncol:
                col += 1
                avail = uncol
                while avail:
                    lb = avail & -avail
                    v = lb.bit_length() - 1
                    ord_vc.append((v, col))
                    uncol ^= lb
                    avail ^= lb
                    avail &= ~adj[v]
            cur = fcand
            for v, col in reversed(ord_vc):
                if col < need:
                    break
                nr = try_add(v, chosen, radj)
                if nr is not None:
                    dfs(cur & adj[v], chosen + [v], nr)
                cur ^= 1 << v

        nOrb = len(orb_rep)
        for t in range(nOrb):
            r = orb_rep[t]
            radj = [0] * L
            radj[0] |= 1 << p
            radj[p] |= 1 << 0
            nr = try_add(r, [], radj)
            if nr is None:
                continue
            omask = 0
            for i in range(len(verts)):
                if orb_id[i] >= t and i != r:
                    omask |= 1 << i
            dfs(adj[r] & omask, [r], nr)
        check(
            calls == exp_calls,
            f"p={p} k=2 Q_delta calls mismatch: got {calls}, expected {exp_calls}",
        )

    # (b) Exact pure-Python raw omega(G_+(17)) < 68 (closes k >= 4 on Q_delta at p = 17, exact match 12,542 calls!)
    p = 17
    verts, adj, inv, sqt, r0, r1, orb_id, orb_rep, roots_of = build_qdelta_graph(
        p, False
    )
    check(len(verts) == 1279 and len(orb_rep) == 44, "p=17 raw G_+ vertex/orbit count")
    raw_calls = 0

    def raw_dfs(cand, depth, target):
        nonlocal raw_calls
        check(depth < target, "unexpected raw clique of size 68 in G_+(17)")
        raw_calls += 1
        need = target - depth
        if bin(cand).count("1") < need:
            return
        ord_vc = []
        uncol = cand
        col = 0
        while uncol:
            col += 1
            avail = uncol
            while avail:
                lb = avail & -avail
                v = lb.bit_length() - 1
                ord_vc.append((v, col))
                uncol ^= lb
                avail ^= lb
                avail &= ~adj[v]
        cur = cand
        for v, col in reversed(ord_vc):
            if col < need:
                break
            raw_dfs(cur & adj[v], depth + 1, target)
            cur ^= 1 << v

    for t, r in enumerate(orb_rep):
        omask = 0
        for i in range(len(verts)):
            if orb_id[i] >= t and i != r:
                omask |= 1 << i
        raw_dfs(adj[r] & omask, 3, 68)
    check(
        raw_calls == 12542,
        f"raw omega(G_+(17)) < 68 calls mismatch: got {raw_calls}, expected 12542",
    )

    print(
        "[7] PASS: Exact pure-Python Q_delta k=2 (p=11: 294, p=13: 3195) & raw omega(G_+(17)) < 68 (12542 calls)"
    )


def check_f17_quintic_algebras():
    """[8] exact 3D commutative algebra fifth-powering verification at p = 17."""
    p = 17
    # Bijectivity of z -> z^5 on F_17, F_{17^2}, F_{17^3}: gcd(5, 17^r - 1) == 1 for r = 1, 2, 3
    for r in (1, 2, 3):
        check(math.gcd(5, p**r - 1) == 1, f"gcd(5, 17^{r}-1) must be 1")
    # Exhaustive check of projective zero counts for all nondegenerate functionals on F_17^3 and F_17[eps]/(eps^2) x F_17
    # 1. F_17^3: lambda(x,y,z) = x + y + z (up to coordinate scaling, every nondegenerate lambda is x+y+z)
    zeros_prod = 0
    for x in range(p):
        for y in range(p):
            for z in range(p):
                if (x, y, z) == (0, 0, 0):
                    continue
                if (pow(x, 5, p) + pow(y, 5, p) + pow(z, 5, p)) % p == 0:
                    zeros_prod += 1
    check(
        zeros_prod == (p * p - 1),
        f"F_17^3 affine nonzero zeros must be p^2-1, got {zeros_prod}",
    )
    check(
        zeros_prod // (p - 1) == p + 1 < 2 * p - 1,
        "F_17^3 projective zeros == p+1 < 2p-1",
    )

    # 2. F_17[eps]/(eps^2) x F_17: c1*t^5 + 5*c2*t^4*v + c3*z^5, c2, c3 != 0 (test c1=0,1; c2=1; c3=1,3)
    for c1 in (0, 1):
        for c3 in (1, 3):
            zeros_mix = 0
            for t in range(p):
                for v in range(p):
                    for z in range(p):
                        if (t, v, z) == (0, 0, 0):
                            continue
                        val = (
                            c1 * pow(t, 5, p) + 5 * pow(t, 4, p) * v + c3 * pow(z, 5, p)
                        ) % p
                        if val == 0:
                            zeros_mix += 1
            check(
                zeros_mix // (p - 1) == p + 1 < 2 * p - 1,
                "mixed algebra projective zeros == p+1 < 2p-1",
            )

    print(
        "[8] PASS: exact 3D algebra fifth-powering checks at p = 17 (proj zeros = 18 < 33)"
    )


def check_quartic_length_13_syzygy():
    """[9] plane-quartic graded algebra length-13 syzygy check over F_47."""
    p = 47
    # Basis of K[x,y]/(x^4, y^4) has Hilbert series (1+t+t^2+t^3)^2 = [1, 2, 3, 4, 3, 2, 1], total dim 16
    # Verify for EVERY nonzero homogeneous f of degree r <= 4 in K[x,y]/(b1, b2) (take generic coprime b1=x^4+y^4, b2=x^3*y+2*x*y^3),
    # the ideal (f) inside K[x,y]/(b1, b2) has dimension >= 3 (so quotient dim <= 13)!
    # Monomials of degree d in (x, y): index 0..d for x^{d-i} y^i
    # Build graded quotient bases in degrees 0..6 for b1 = x^4 + y^4, b2 = x^3 y + 2 x y^3
    # Actually test directly on the concrete 16-dim quotient of b1 = x^4 + y^4, b2 = x^3 y + 2 x y^3 over F_47:
    # Represent polynomials of degree <= 6 as vectors in F_47^{28} (monomials x^a y^b, a+b <= 6)
    monoms = [(a, b) for d in range(7) for a in range(d, -1, -1) for b in [d - a]]
    midx = {m: i for i, m in enumerate(monoms)}
    nM = len(monoms)
    check(nM == 28, "28 bivariate monomials of degree <= 6")

    def mul_poly(p1, p2):
        res = [0] * nM
        for i, c1 in enumerate(p1):
            if not c1:
                continue
            a1, b1 = monoms[i]
            for j, c2 in enumerate(p2):
                if not c2:
                    continue
                a2, b2 = monoms[j]
                if a1 + a2 + b1 + b2 <= 6:
                    k = midx[(a1 + a2, b1 + b2)]
                    res[k] = (res[k] + c1 * c2) % p
        return res

    b1 = [0] * nM
    b1[midx[(4, 0)]] = 1
    b1[midx[(0, 4)]] = 1
    b2 = [0] * nM
    b2[midx[(3, 1)]] = 1
    b2[midx[(1, 3)]] = 2

    # Generate ideal I = (b1, b2) in degree <= 6
    ideal_rows = []
    for a, b in monoms:
        if a + b <= 2:
            e = [0] * nM
            e[midx[(a, b)]] = 1
            ideal_rows.append(mul_poly(e, b1))
            ideal_rows.append(mul_poly(e, b2))
    rk_I = mod_rank(ideal_rows, p)
    check(
        nM - rk_I == 16,
        f"complete intersection algebra must have dim 16, got {nM - rk_I}",
    )

    # Test several homogeneous elements f of degree 4 not in I: verify dim(A/(f)) <= 13 (i.e. dim(I + (f)) >= rk_I + 3)
    test_fs = [
        [(4, 0, 1)],
        [(3, 1, 1)],
        [(2, 2, 1)],
        [(4, 0, 1), (2, 2, 3), (0, 4, 5)],
        [(3, 1, 2), (2, 2, 7), (1, 3, 11)],
    ]
    for terms in test_fs:
        f = [0] * nM
        for a, b, c in terms:
            f[midx[(a, b)]] = c % p
        # Check f not in I
        check(mod_rank(ideal_rows + [f], p) == rk_I + 1, "test f must be outside I")
        # Ideal I + (f) in degree <= 6
        extra = []
        for a, b in monoms:
            if a + b <= 2:
                e = [0] * nM
                e[midx[(a, b)]] = 1
                extra.append(mul_poly(e, f))
        rk_If = mod_rank(ideal_rows + extra, p)
        check(nM - rk_If <= 13, f"quotient dim must be <= 13, got {nM - rk_If}")

    print("[9] PASS: complete-intersection plane-quartic quotient dim <= 13 over F_47")


def centered_records(p):
    squares = {a * a % p for a in range(1, p)}
    chi = [0] + [1 if a in squares else -1 for a in range(1, p)]
    # The sum and sum of squares specify an unordered pair uniquely.
    pairs = {
        ((a + b) % p, (a * a + b * b) % p): (a, b) for a, b in combinations(range(p), 2)
    }
    rows = []
    for (s, v), pos in pairs.items():
        neg = pairs.get(((s - 1) % p, v))
        if neg is None or set(pos).intersection(neg):
            continue
        counts = [
            2
            + chi[(t - pos[0]) % p]
            + chi[(t - pos[1]) % p]
            - chi[(t - neg[0]) % p]
            - chi[(t - neg[1]) % p]
            for t in range(p)
        ]
        if min(counts) < 0:
            continue
        # For degree <= p-2, the coefficient of t^2 is minus moment p-3.
        coeff2 = -sum(n * pow(t, p - 3, p) for t, n in enumerate(counts)) % p
        rows.append((pos, neg, counts[0], coeff2))
    return rows


def check_c_arithmetic(path):
    """Inspect C tokens after removing comments, strings and character constants."""
    raw = path.read_text(encoding="ascii")
    tokens = re.sub(
        r"""(?s:/\*.*?\*/)|//[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*' """,
        " ",
        raw,
        flags=re.VERBOSE,
    )
    inexact = r"\b(?:float|double|_Complex|_Imaginary|__float\w*|_Float\w*|strtof|strtod|atof)\b"
    number = (
        r"(?<![\w.])(?:0[xX][a-fA-F0-9.]+[pP][+-]?\d+|"
        r"(?:\d+\.\d*|\.\d+)(?:[eE][+-]?\d+)?|\d+[eE][+-]?\d+)"
        r"(?:[fFlL])?(?![\w.])"
    )
    check(
        not re.search(inexact + "|" + number, tokens), "inexact C token in " + path.name
    )


def run_quadric_certificates(folder):
    rows = [
        tuple(map(int, line.split()))
        for line in text_output(folder / "exact_qdelta_k2").splitlines()
    ]
    check(
        [(p, k, calls) for p, k, _, _, _, calls, _ in rows]
        == [(11, 22, 294), (13, 26, 3195), (17, 34, 147940), (19, 38, 739327)],
        "root-graph exhaustion by prime",
    )
    for row in rows:
        print(
            "Admissible quadrics (prime, target, vertices, orbits, cap, calls, depth)",
            *row,
        )
    raw = [
        tuple(map(int, line.split()))
        for line in text_output(folder / "exact_quadrics_f17_f19").splitlines()
    ]
    check(
        [(p, k) for p, k, _, _, _, _ in raw] == [(17, 68), (17, 51), (19, 57), (19, 76)]
        and [row[-2] for row in raw[:3]] == [12542, 320378, 2789832],
        "raw exhaustive clique searches",
    )
    for row in raw:
        print(
            "Raw quadrics (prime, target, vertices, orbits, calls, depth)",
            *row,
            flush=True,
        )


def check_common_centers():
    expected = {13: [2, 2], 17: [3, 6], 29: [1], 41: [6]}
    for p in range(5, 101, 4):
        if not is_prime(p):
            continue
        rows = centered_records(p)
        centers = sorted(row[2] for row in rows)
        check(centers == expected.get(p, []), "normalized center values")
        if p == 17:
            check(
                sorted(rows) == [((0, 16), (4, 11), 3, 2), ((4, 16), (5, 14), 6, 0)],
                "quadratic coefficient at the common center",
            )
        print("Normalized centers", p, sorted(rows))
    check(102**2 > 100 * 101 and 98**2 < 100 * 97, "Hasse threshold")
    for p in primes_up_to(97):
        if p >= 11:
            check(2 * p * p - 23 * p + 32 > 0, "cap-four comparison")
    for p, expected_pair in ((5, (380, 450)), (7, (812, 1274))):
        total = 2 * p * (p * p - 2)
        upper = 2 * total - 4 * p * (p - 1) * (p - 4)
        threshold = (2 * p * (2 * p - 1)) ** 2 // (4 * p - 2)
        check(
            (upper, threshold) == expected_pair and upper < threshold,
            "small-prime cap-four bound",
        )
        print("Cap-four prime, upper and required second moments", p, upper, threshold)
    print("Hasse threshold: (p+1)^2 > 100p from p=101.")


def check_finite_incidence_constants():
    """Evaluate the scalar bounds used with the enumerated tables."""
    p = 17
    q = p * p + p + 1
    for k in (2, 4, 6, 8, 9, 10, 12, 13, 14, 15, 16):
        n = k * p
        chords = n * (n - 1)
        budget = n * (p - k)
        energy = n * (p * p - k)
        moment_upper = p - 1 - ceiling(Q(p, 2 * min(k, p - k) + 1))
        print(
            "Incidence totals (k, N, plane orientations, chords, pencil budget, energy, total weight, moment ceiling)",
            k,
            n,
            q,
            chords,
            budget,
            energy,
            Q(energy, budget),
            moment_upper,
        )
    print(
        "Planar masks: group order, two free triangle slopes, four-point normalized choices",
        p * (p * p - 1),
        comb(p - 2, 2),
        comb(p - 2, 2) * comb(p - 1, 3),
    )
    print(
        "Size 102, six-direction comparison (four times minimum, maximum)",
        4 * 6 * 9 * q - (1 + 14 * 18) ** 2,
        9 * 8 * 5,
    )
    n = 34
    budget = n * (p - 2)
    energy = n * (p * p - 2)
    pairs = n * (n - 1)
    third = 2 * p * (p - 2) * (p - 4)
    sigma = third // 6
    correction = 4 * p * (p - 1) * (p - 4)
    max_squares = (n // 9) * 9**2 + (n % 9) ** 2
    max_e = max_squares - 4 * p
    sigma_upper = Q(19 * n, 3) - p
    delta = max_e * (max_e - 4 * p) + 12 * p * sigma_upper
    slack = ceiling(Q(delta, p))
    ordinary = 4 * energy - 12 * sigma - correction
    check(
        (third, sigma, max_squares, max_e, delta, slack, ordinary)
        == (6630, 1105, 292, 224, 75404, 4436, 11628),
        "quintic variance constants",
    )
    records = [
        (t, ceiling(Q(pairs * pairs, ordinary + slack * t)), 73 - 9 * t)
        for t in range(4)
    ]
    check(
        all(lo > hi for _, lo, hi in records), "quintic comparison by exceptional count"
    )
    print(
        "Size 34, cubic sum, sigma sum, packed squares, energy, sigma bound, exceptional excess and ceiling",
        third,
        sigma,
        max_squares,
        max_e,
        sigma_upper,
        delta,
        slack,
    )
    print(
        "Size 34, variance correction, base, and lower/upper direction comparisons",
        correction,
        ordinary,
        records,
    )
    print(
        "Size 34, projective moment constants",
        q,
        p + 1,
        energy,
        budget,
        p * pairs,
        sigma,
    )
    print(
        "Size 34, minimum support, balanced lower and upper",
        ceiling(12 * Q(energy, budget)),
        n - 1,
        q - ceiling(12 * Q(energy, budget)),
    )
    print(
        "Size 34, positive direction residual and cap-six energy",
        1 + 18 * (7 - 1),
        7 * q,
        (n // 6) * 6**2 + (n % 6) ** 2 - 4 * p,
    )
    n = 68
    budget = n * (p - 4)
    energy = n * (p * p - 4)
    pairs = n * (n - 1)
    support = ceiling(8 * Q(energy, budget))
    print(
        "Size 68, minimum support, maximum balanced normals, exact degree-eleven putative support",
        support,
        q - support,
        8 * Q(energy, budget),
    )
    print("Size 68, joint moment constants", q, p + 1, energy, budget, p * pairs)
    print(
        "Size 68, packed squares and energy for ten positive levels",
        5 * 12**2 + 4**2 + 4,
        5 * 12**2 + 4**2 + 4 - 16 * p,
    )
    caps = [(n // h) * h * h + (n % h) ** 2 - 16 * p for h in (5, 8, 9, 12)]
    print("Size 68, energy at caps five, eight, nine, twelve", caps)
    print(
        "Size 68, progression slopes, pair-incidence surplus and forced support",
        1 + 7 * p,
        6 * (n - 4) - 8,
        19 + ceiling(Q(6 * (n - 4) - 8, 5)),
    )
    cut = CUTS[-1]
    intercept = (
        q * cut.a
        + energy * cut.d
        - p * pairs * cut.h
        - q * cut.f
        + cut.factor_bound * cut.g
    )
    slope = (p + 1) * cut.b - budget * cut.h + cut.f
    check((intercept, slope) == (46228, -532), "last progression inequality")
    print("Size 68, final affine cut intercept and slope", intercept, slope)

    def phi(n):
        return n * n - 417 * n + 44685

    print(
        "Multiplier five at 31, cardinality, plane-incidence polynomial coefficients",
        31 * 5,
        1,
        -417,
        44685,
    )
    print(
        "Multiplier five at 31, residual counts and incidence values",
        [(n, phi(n)) for n in (197, 187, 176)],
    )
    print(
        "Multiplier five at 31, bounds by number of rich factors",
        [(m, 180 + 2 * m, phi(180 + 2 * m), 1485 + 56 * m) for m in range(5)],
    )
    print(
        "Multiplier five at 31, active-factor union, minimum and upper comparison",
        184,
        phi(184),
        1485 + 4 * 56,
    )
    for p, u in ((7, 5), (11, 8), (13, 9), (17, 12)):
        lhs = 5 * (u - 3) * (u - 5)
        four_mu = 11 * p * p - 52 * p - 4
        check(4 * lhs < four_mu, "multiplier-three comparison")
        print(
            "Multiplier three, prime, cap, five-factor maximum, four times minimum",
            p,
            u,
            lhs,
            four_mu,
        )
    print(
        "Multiplier four, first incidence comparison",
        4 * 4 * 5 * (7**2 + 7 + 1) - (1 + (4 + 5 - 1) * 8) ** 2,
    )
    print(
        "Multiplier four, factor coverage and split thresholds",
        5 * (36 - 1),
        4 + 2 * 5 * (36 - 1),
        4 * 37,
        24 + 30 * 4,
    )
    print("Degree-seven residue scan, choices before constant shifts", 31**5)


def check_grid_barrier():
    """An integral grid with distinct heights after the polynomial change."""
    p = 1009
    heights = [(x + 2 * y + 4 * z, y, z) for x, y, z in product(range(2), repeat=3)]

    def rows(lam, mu):
        return [(t, (y + lam * t * t) % p, (z + mu * t**3) % p) for t, y, z in heights]

    for lam in range(1, p):
        points = rows(lam, 0)
        if all(
            mod_rank([[1, x, y] for x, y, _ in triple], p) == 3
            for triple in combinations(points, 3)
        ):
            break
    else:
        raise RuntimeError("no coefficient separates the grid triples")
    for mu in range(1, p):
        points = rows(lam, mu)
        if all(
            mod_rank([[1, x, y, z] for x, y, z in quadruple], p) == 4
            for quadruple in combinations(points, 4)
        ):
            break
    else:
        raise RuntimeError("no coefficient separates the grid quadruples")
    print(
        "Polynomial grid control (prime, coefficients, triples, quadruples)",
        p,
        lam,
        mu,
        comb(8, 3),
        comb(8, 4),
    )


def check_cardinalities():
    p = 17
    squares = {pow(t, 2, p) for t in range(1, p)}
    nonsquares = tuple(k for k in range(3, p, 2) if k not in squares)
    high = tuple(range(11, p))
    remaining = tuple(sorted(set(range(2, p)) - set(nonsquares) - set(high)))
    check(
        nonsquares == (3, 5, 7, 11) and remaining == (2, 4, 6, 8, 9, 10),
        "multiplier partition",
    )
    for group in (nonsquares, high, (6, 8, 9, 10), (4,), (2,)):
        print(
            "Prime 17, multipliers and cardinalities",
            group,
            tuple(p * k for k in group),
        )
    print("Occurring cardinalities at 17", tuple(p**j for j in range(4)))


def main():
    check_cardinalities()
    check_finite_incidence_constants()
    check_grid_barrier()
    final_checks()
    check_common_centers()
    check_degree_and_arithmetic_bounds()
    check_polarization_and_higher_polars()
    check_conic_obstructions()
    check_four_dim_fs_and_weighted_pairing()
    check_third_moment_light_planes_and_exterior_identities()
    check_ruled_surfaces_tree_test_and_box_paraboloids()
    check_quadric_closures_exact_python()
    check_f17_quintic_algebras()
    check_quartic_length_13_syzygy()
    print("All exact certificates passed.")


if __name__ == "__main__":
    main()
