#!/usr/bin/env python3
"""Finite checks for independent-face cohomology and affine avoidance.

Run with Python 3.8 or later. These exact, standard-library computations
test examples and inequalities. The general proofs are in the paper.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


def check(statement, detail):
    if not statement:
        raise AssertionError(detail)


def units(width):
    return tuple(tuple(int(row == col) for col in range(width)) for row in range(width))


def reduced(rows, prime):
    basis = {}
    for vector in rows:
        values = list(vector)
        for pos in range(len(values)):
            entry = values[pos]
            if not entry:
                continue
            if pos not in basis:
                scale = pow(entry, -1, prime)
                basis[pos] = tuple(scale * coeff % prime for coeff in values)
                break
            values = [(coeff - entry * base) % prime for coeff, base in zip(values, basis[pos])]
    return basis


def quotient(vector, basis, prime):
    values = list(vector)
    for pos in sorted(basis):
        values = [(coeff - values[pos] * base) % prime for coeff, base in zip(values, basis[pos])]
    return tuple(coeff for pos, coeff in enumerate(values) if pos not in basis)


def direction(vector, prime):
    lead = next((value for value in vector if value), 0)
    if lead:
        return tuple(value * pow(lead, -1, prime) % prime for value in vector)
    return ()


def truncated(forms, bounds, prime):
    terms = {(0,) * len(bounds): 1}
    for form in forms:
        updated = Counter()
        for powers, value in terms.items():
            for pos, coeff in enumerate(form):
                if coeff and powers[pos] + 1 < bounds[pos]:
                    new = powers[:pos] + (powers[pos] + 1,) + powers[pos + 1:]
                    updated[new] += value * coeff
        terms = {key: value % prime for key, value in updated.items() if value % prime}
    return terms


def exterior(forms, prime):
    terms = {(): 1}
    for form in forms:
        updated = Counter()
        for blade, value in terms.items():
            for pos, coeff in enumerate(form):
                if coeff and pos not in blade:
                    sign = (-1) ** sum(other > pos for other in blade)
                    updated[tuple(sorted(blade + (pos,)))] += sign * coeff * value
        terms = {key: value % prime for key, value in updated.items() if value % prime}
    return terms


def inverse(matrix, prime):
    width = len(matrix)
    work = [list(left + right) for left, right in zip(matrix, units(width))]
    for pos in range(width):
        pivot = next(index for index in range(pos, width) if work[index][pos])
        work[pos], work[pivot] = work[pivot], work[pos]
        factor = pow(work[pos][pos], -1, prime)
        work[pos] = [factor * value % prime for value in work[pos]]
        for index, row in enumerate(work):
            if index != pos:
                work[index] = [(value - row[pos] * base) % prime
                               for value, base in zip(row, work[pos])]
    return tuple(tuple(row[width:]) for row in work)


def coordinates(row, dual, prime):
    return tuple(sum(left * right for left, right in zip(row, col)) % prime for col in zip(*dual))


@lru_cache(None)
def exponents(degree, bounds):
    if not bounds:
        return ((),) if degree == 0 else ()
    return tuple((first,) + tail for first in range(min(degree + 1, bounds[0]))
                 for tail in exponents(degree - first, bounds[1:]))


def sparse_rank(columns, prime):
    basis = {}
    for column in columns:
        values = column.copy()
        while values:
            pos = min(values)
            entry = values[pos]
            if pos not in basis:
                scale = pow(entry, -1, prime)
                basis[pos] = {index: value * scale % prime for index, value in values.items()}
                break
            for index, value in basis[pos].items():
                residue = (values.get(index, 0) - entry * value) % prime
                if residue:
                    values[index] = residue
                else:
                    values.pop(index, None)
    return len(basis)


def face_data(points, width, prime, degree):
    data = {}
    for size in range(width + 1):
        for face in combinations(range(len(points)), size):
            vectors = tuple(points[index][0] for index in face)
            if len(reduced(vectors, prime)) != size:
                continue
            basis = vectors
            for vector in units(width):
                if len(reduced(basis + (vector,), prime)) > len(basis):
                    basis += (vector,)
            bounds = tuple(points[index][1] for index in face) + (degree + 1,) * (width - size)
            data[face] = basis, inverse(basis, prime), bounds
    return data


@lru_cache(None)
def cohomology(points, width, prime, degree, wedge):
    """Return the dimensions in all cochain degrees, including the empty face."""
    if degree < 0 or wedge < 0 or wedge > width:
        return (0,) * (width + 1)
    data = face_data(points, width, prime, degree)
    spaces = [dict() for size in range(width + 1)]
    for face, (_, _, bounds) in data.items():
        space = spaces[len(face)]
        for powers in exponents(degree, bounds):
            for blade in combinations(range(len(face), width), wedge):
                space[face, powers, blade] = len(space)
    differentials = []
    for size, space in enumerate(spaces[:-1]):
        columns = [{} for key in space]
        for face, (basis, _, bounds) in data.items():
            if len(face) != size:
                continue
            for pos in range(len(points)):
                target = tuple(sorted(face + (pos,)))
                if target not in data:
                    continue
                _, dual, caps = data[target]
                images = tuple(coordinates(vector, dual, prime) for vector in basis)
                sign = (-1) ** target.index(pos)
                wedges = {blade: exterior((images[index][size + 1:] for index in blade), prime)
                          for blade in combinations(range(size, width), wedge)}
                for powers in exponents(degree, bounds):
                    forms = (vector for vector, mult in zip(images, powers) for step in range(mult))
                    poly = truncated(forms, caps, prime)
                    for blade, terms in wedges.items():
                        column = columns[space[face, powers, blade]]
                        for monomial, coeff in poly.items():
                            for relative, value in terms.items():
                                absolute = tuple(index + size + 1 for index in relative)
                                row = spaces[size + 1][target, monomial, absolute]
                                column[row] = sign * coeff * value % prime
        if differentials:
            for column in differentials[-1]:
                image = Counter()
                for index, coeff in column.items():
                    for row, value in columns[index].items():
                        image[row] += coeff * value
                check(not any(value % prime for value in image.values()), ('square', points, degree, wedge))
        differentials.append(columns)
    ranks = [0] + [sparse_rank(matrix, prime) for matrix in differentials] + [0]
    return tuple(len(space) - ranks[pos] - ranks[pos + 1] for pos, space in enumerate(spaces))


def project(points, inside, prime):
    basis = reduced(inside, prime)
    images = []
    for vector, weight in points:
        image = direction(quotient(vector, basis, prime), prime)
        if image:
            images.append((image, weight))
    return tuple(images)


def heaviest(points):
    weights = {}
    for vector, weight in points:
        weights[vector] = max(weight, weights.get(vector, 0))
    return tuple(weights.items())


def pivot_options(points, prime, pos, degree, wedge, level):
    """Find transitions for which the new cohomology group is nonzero."""
    vector, weight = points[pos]
    width = len(vector)
    rest = points[:pos] + points[pos + 1:]
    options = set()

    def contracted(fixed, new_degree, new_wedge, new_level):
        if min(new_level, new_degree, new_wedge) < 0 or new_level > width - len(fixed):
            return False
        inside = tuple(row for row, mult in fixed)
        images = project(rest, inside, prime)
        jet = sum(mult - 1 for row, mult in fixed)
        return any(cohomology(images, width - len(inside), prime, new_degree - shift,
                              new_wedge)[new_level] for shift in range(min(new_degree, jet) + 1))

    if any(row == vector for row, mult in rest):
        if cohomology(rest, width, prime, degree, wedge)[level]:
            options.add('free')
        if contracted((points[pos],), degree, wedge, level - 1):
            options.add('parallel')
        return options
    if cohomology(rest, width, prime, degree - weight, wedge)[level]:
        options.add('paid')
    if contracted((points[pos],), degree, wedge - 1, level):
        options.add('wedge')
    for size in range(2, min(level + 1, width) + 1):
        for fixed in combinations(rest, size):
            inside = tuple(row for row, mult in fixed)
            basis = reduced(inside, prime)
            if len(basis) != size or any(quotient(vector, basis, prime)):
                continue
            if any(not any(quotient(vector, reduced(smaller, prime), prime))
                   for smaller in combinations(inside, size - 1)):
                continue
            if contracted(fixed, degree, wedge, level - size):
                options.add('span')
            if contracted(fixed, degree - weight, wedge, level + 1 - size):
                options.add('shift')
    return options


def check_complexes():
    examples = [
        (units(2) + ((1, 1),), (1, 1, 1)),
        (units(2) + ((1, 1), (1, 2)), (1, 2, 1, 2)),
        (units(2) + ((1, 0), (1, 1)), (2, 1, 1, 2)),
        (units(3) + ((1, 1, 1),), (1, 1, 1, 1)),
        (units(3) + ((1, 1, 0), (1, 2, 1)), (1, 2, 1, 2, 1)),
    ]
    tested = 0
    used = set()
    for prime in (5, 7):
        for vectors, weights in examples:
            points = tuple(zip(vectors, weights))
            width = len(vectors[0])
            pivots = [index for index, (row, weight) in enumerate(points)
                      if any(row == other and weight <= mult for pos, (other, mult) in enumerate(points)
                             if pos != index)] or range(len(points))
            for degree, wedge in product(range(4), range(3)):
                dims = cohomology(points, width, prime, degree, wedge)
                check(min(dims) >= 0, ('cohomology', dims))
                if not wedge:
                    surplus = degree - sum(mult for row, mult in heaviest(points))
                    expected = comb(width - 1 + surplus, surplus) if surplus >= 0 else 0
                    check(dims[0] == expected, ('ordinary divisibility', points, degree, dims))
                for level, count in enumerate(dims):
                    if count:
                        for pos in pivots:
                            options = pivot_options(points, prime, pos, degree, wedge, level)
                            check(options, ('pivot', points, prime, degree, wedge, level, pos))
                            used.update(options)
                            tested += 1
        for shift, middle in (((1, 0, 0), 1), ((1, 1, 0), 1), ((1, 2, 3), 0)):
            points = tuple((row, 1) for row in units(4) + ((1, 1, 1, 0), shift + (1,)))
            check(cohomology(points, 4, prime, 2, 1)[1] == middle, ('pair', prime, shift))
    check(tested == 414, ('pivot count', tested))
    check(used == {'free', 'parallel', 'paid', 'wedge', 'span', 'shift'}, used)
    print('Independent-face complexes:', tested, 'pivot implications; all six options represented')


def price2(weight):
    return min(weight + 1, 4) if weight else 0


def check_charges():
    for weight in range(1, 9):
        for other in range(1, 9):
            check(price2(weight + other) <= price2(weight) + price2(other), (weight, other))
    for singles, doubles in product(range(9), repeat=2):
        mass = singles + 2 * doubles
        if mass:
            largest = 2 if doubles else 1
            check(2 * singles + 3 * doubles - price2(mass) >= mass - largest, (singles, doubles))
            if mass > 4:
                check(2 * singles + 3 * doubles - price2(mass) > mass - largest, ('strict', mass))
    for index, shifted in ((0, 0), (1, 0), (1, 1)):
        rank = 1 + 2 * index + shifted
        for prime in (5, 7, 11):
            inside = rank + shifted
            loss = prime * (1 + index) + shifted
            check(loss + inside - 4 * rank == prime - 3 + (prime - 6) * index - shifted, 'slack')
            if prime == 5:
                check(loss - 2 * rank == 3 + index - shifted, 'five simple')
                check(3 * (loss + inside) - 10 * rank == 8 + index - shifted, 'five weighted')
    print('Prices: merger cases and extreme rays checked')


def expanded(points):
    return tuple(row for row, weight in points for step in range(weight))


def is_minimal_zero(points, width, prime):
    caps = (prime,) * width
    forms = expanded(points)
    if truncated(forms, caps, prime):
        return False
    return all(truncated(forms[:pos] + forms[pos + 1:], caps, prime)
               for pos, row in enumerate(forms) if not pos or forms[pos - 1] != row)


def root_checks(points, prime):
    """Test every root and return those for which the diagonal index must be positive."""
    width = len(points[0][0])
    mass = sum(weight for row, weight in points)
    initial_price = sum(price2(weight) for row, weight in points)
    check(2 * mass - initial_price == sum(weight == 2 for row, weight in points), 'initial potential')
    vectors = tuple(row for row, weight in points)
    positive = []
    for root, weight in points:
        basis = (root,)
        for row in units(width):
            if len(reduced(basis + (row,), prime)) > len(basis):
                basis += (row,)
        dual = inverse(basis, prime)
        complement = (coordinates(row, dual, prime) for row in expanded(points) if row != root)
        terms = truncated(complement, (prime,) * width, prime)
        check(min(power[0] for power in terms) == prime - weight, ('first coefficient', root))
        images = heaviest(project(points, (root,), prime))
        indices = [index for index in range((mass - prime) // prime + 1)
                   if cohomology(images, width - 1, prime, mass - prime - prime * index, index)[index]]
        check(indices, ('resolution', root, points))
        if min(indices):
            positive.append(root)
        found = False
        for rank in range(1, width + 1):
            for others in combinations((row for row in vectors if row != root), rank - 1):
                inside = (root,) + others
                if len(reduced(inside, prime)) != rank:
                    continue
                outside = project(points, inside, prime)
                distinct = len(points) - len(outside)
                loss = mass - sum(mult for row, mult in heaviest(outside))
                counts = Counter(expanded(outside))
                drop = initial_price - sum(price2(mult) for mult in counts.values())
                check(drop >= loss + distinct, ('price drop', points, inside))
                if any(rank <= 1 + 2 * index + shifted and distinct >= rank + shifted
                       and loss >= prime * (1 + index) + shifted
                       for index in indices for shifted in range(index + 1)):
                    found = True
        check(found, ('root inequalities', prime, points, root))
    return positive


def check_small_lists():
    for prime in (5, 7):
        vectors = ((1, 0),) + tuple((value, 1) for value in range(prime))
        counts = Counter()
        for weights in product(range(3), repeat=prime + 1):
            points = tuple((row, mult) for row, mult in zip(vectors, weights) if mult)
            if is_minimal_zero(points, 2, prime):
                counts[sum(weights), weights.count(2)] += 1
                root_checks(points, prime)
        expected = {(6, 0): 1, (9, 4): 30} if prime == 5 else {(8, 0): 1, (13, 6): 56}
        check(counts == expected, ('rank two', prime, counts))
        print(f'Rank two, prime {prime}: {3 ** (prime + 1)} lists; {sum(counts.values())} minimal zeros')
    samples = {
        5: [(1, 0, 4), (1, 3, 2), (1, 4, 2), (1, 1, 3), (1, 4, 1), (1, 3, 0)],
        7: [(1, 3, 2), (1, 4, 1), (1, 0, 1), (1, 3, 0), (1, 2, 3), (1, 0, 0),
            (1, 6, 3), (1, 1, 1), (1, 4, 3)],
    }
    for prime, vectors in samples.items():
        points = tuple((row, 2) for row in vectors[:-1]) + ((vectors[-1], 1),)
        check(is_minimal_zero(points, 3, prime), ('sample', prime))
        positive = root_checks(points, prime)
        check(vectors[0] in positive, ('positive index', prime))
        check(len(positive) == {5: 5, 7: 7}[prime], ('positive index count', prime, positive))
        print(f'Rank three, prime {prime}: {len(positive)} roots requiring a positive diagonal index')


def projective(width, prime):
    return tuple(row for row in product(range(prime), repeat=width) if direction(row, prime) == row)


def check_bases():
    for prime in (5, 7):
        count = 0
        for basis in combinations(projective(3, prime), 3):
            if len(reduced(basis, prime)) == 3:
                count += 1
                check(truncated(basis, (prime - 1,) * 3, prime), ('two bases', prime, basis))
        check(count == (prime ** 2 + prime + 1) * (prime ** 2 + prime) * prime ** 2 // 6, count)
        print(f'Normalized unordered 3x3 bases, prime {prime}: {count}')


def simultaneous_dimension(vectors, width, degree, prime):
    maps = []
    for row in vectors:
        basis = reduced((row,), prime)
        maps.append(tuple(quotient(unit, basis, prime) for unit in units(width)))
    columns = []
    for powers in exponents(degree, (prime,) * width):
        column = {}
        for index, images in enumerate(maps):
            forms = (form for form, mult in zip(images, powers) for step in range(mult))
            for monomial, coeff in truncated(forms, (prime,) * (width - 1), prime).items():
                column[index, monomial] = coeff
        columns.append(column)
    return len(columns) - sparse_rank(columns, prime)


def check_divisibility():
    prime = 5
    space = projective(3, prime)
    planes = []
    for normal in space:
        members = [row for row in space if not sum(left * right for left, right in zip(row, normal)) % prime]
        planes.append(tuple(members[:2]))
    subspaces = [()] + [(row,) for row in space] + planes + [units(3)]
    samples = [units(3), units(3) + ((1, 1, 1),), units(3) + ((1, 1, 1), (1, 2, 3)),
               units(3) + ((1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 4, 0))]
    strict_count = 0
    for vectors in samples:
        points = tuple((row, 1) for row in vectors)
        margins = {}
        for inside in subspaces:
            projected = heaviest(project(points, inside, prime))
            margins[inside] = len(vectors) - len(projected) - 2 * len(inside)
        strict = max(value for inside, value in margins.items() if inside) < 0
        strict_count += strict
        for inside in subspaces:
            width = 3 - len(inside)
            projected = tuple(row for row, weight in heaviest(project(points, inside, prime)))
            best = max(value for larger, value in margins.items()
                       if len(reduced(inside + larger, prime)) == len(larger))
            for degree in range(4 * width + 1):
                dimension = simultaneous_dimension(projected, width, degree, prime)
                if dimension:
                    total = degree + 4 * len(inside)
                    check(total >= len(vectors) + 2 * len(inside) - best, ('degree', vectors, inside, total))
                    if strict and not inside:
                        check(total == len(vectors) and dimension == 1, ('rigidity', vectors, dimension))
                    break
            else:
                raise AssertionError(('missing socle', inside))
    check(strict_count == 1, strict_count)
    circuit = units(4) + ((1, 1, 1, 1),)
    check([simultaneous_dimension(circuit, 4, degree, 5) for degree in range(6)]
          == [0, 0, 0, 0, 0, 1], 'five-circuit rigidity')
    print('Simultaneous divisibility:', len(samples) * len(subspaces), 'list/subspace tests')


def check_paired_rows():
    rng = Random(198110)
    for extra in (3, 4, 5, 6):
        width = 6 * extra
        rows = tuple(tuple(rng.randrange(5) for pos in range(width)) for index in range(extra))
        columns = tuple(zip(*rows))
        distance = min(sum(bool(sum(left * right for left, right in zip(word, column)) % 5)
                           for column in columns) for word in projective(extra, 5))
        check(distance >= 2 * extra - 2, ('support', extra, distance))
        witness = truncated((row[:extra] for row in rows), (3,) * extra, 5)
        check(witness, ('paired product', extra))
        print('Paired grid:', width, 'variables,', extra, 'extra rows, combination distance', distance)
    check(64 < 125 and 2 < 5, 'linear-size union bound')


def check_deletions():
    for vectors, limit in ((units(3), 7), (units(4) + ((1, 1, 1, 1),), 5)):
        width = len(vectors[0])
        profiles = list(product(range(1, limit + 1), repeat=len(vectors)))
        survivors = set()
        for counts in profiles:
            if max(counts) < 5 and truncated(expanded(zip(vectors, counts)), (5,) * width, 5):
                survivors.add(counts)
        check((1,) * len(vectors) in survivors, 'simple support')
        tested = 0
        for counts in profiles:
            if counts in survivors:
                continue
            ranges = (range(1, value + 1) for value in counts)
            for kept in product(*ranges):
                if kept not in survivors:
                    continue
                changed = [pos for pos, (old, new) in enumerate(zip(counts, kept)) if new < old]
                if any(kept[:pos] + (kept[pos] + 1,) + kept[pos + 1:] in survivors for pos in changed):
                    continue
                rank = len(reduced((vectors[pos] for pos in changed), 5))
                check(sum(kept) >= len(vectors) + 2 * rank + 1, ('deletions', counts, kept))
                tested += 1
        check(tested, 'no deletion tests')
        print(f'Rank {width}: {tested} minimal deletion profiles')



def check_affine_pencils():
    """Translate the two axis lines to the origin, retaining every remaining offset."""
    for p in (5, 7):
        points = tuple(product(range(p), repeat=2))
        lines = {}
        for t, b in product(range(p), repeat=2):
            lines[t, b] = sum(1 << i for i, (x, y) in enumerate(points) if (x - t*y - b) % p == 0)
        axes = lines[0, 0] | sum(1 << i for i, (_, y) in enumerate(points) if y == 0)
        full = (1 << len(points)) - 1
        for offsets in product(range(p), repeat=p-1):
            cover = axes
            for t, b in enumerate(offsets, 1):
                cover |= lines[t, b]
            check((cover == full) == (not any(offsets)), ('affine pencil', p, offsets))
        print(f'Affine pencils over F_{p}: {p ** (p-1)} offset lists up to translation')


def check_pencil_boundary():
    """All plane multisets in the range of Theorem 3. Use a binary coefficient array."""
    from itertools import combinations_with_replacement
    for p in (5, 7):
        slopes = range(p + 1)  # p is the factor y
        counts = Counter()
        for m in range(p + 2):
            for factors in combinations_with_replacement(slopes, m):
                if any(b >= p for b in Counter(factors).values()):
                    continue
                poly = [1]
                for slope in factors:
                    # Ordinary coefficients indexed by the exponent of y.
                    a, b = (0, 1) if slope == p else (1, -slope)
                    poly = [(a*x + b*y) % p for x, y in zip(poly + [0], [0] + poly)]
                zero = not any(poly[max(0, m-p+1):p])
                check(zero == (len(set(factors)) == p+1), ('plane', p, factors))
                counts[zero] += 1
        check(counts[True] == 1, counts)
        print(f'Plane boundary over F_{p}: {sum(counts.values())} lists, one zero product')

    p = 5
    extra = tuple(v for v in projective(3, p) if v not in units(3))
    planes = [frozenset(v for v in projective(3, p) if sum(x*y for x, y in zip(v, normal)) % p == 0)
              for normal in projective(3, p)]
    tested = failures = 0
    for n in range(5):
        for more in combinations(extra, n):
            labels = units(3) + more
            # A simple rank-three list of size at most seven satisfies (5.3).
            directions = frozenset(labels)
            pencil = any(plane <= directions for plane in planes)
            zero = not truncated(more, (p-1,) * 3, p)
            check(zero == pencil, ('rank three pencil', p, labels))
            tested += 1
            failures += zero
    check(failures == 3, failures)
    print(f'Simple rank-three boundary over F_5: {tested} completions, {failures} pencils')


def plane_determinant(rows, p):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return (a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)) % p


def kernel_dimension(basis, p, degree):
    """Strip the first basis xyz, then multiply by the three remaining forms modulo x_i^(p-1)."""
    poly = Counter()
    for route in product(range(3), repeat=3):
        term = 1
        for row, pos in zip(basis, route):
            term *= row[pos]
        poly[tuple(route.count(i) for i in range(3))] += term
    terms = [(powers, value % p) for powers, value in poly.items() if value % p]
    columns = []
    for i in range(degree+1):
        for j in range(degree+1-i):
            k = degree-i-j
            columns.append({(i+a, j+b): v for (a, b, c), v in terms
                            if max(i+a, j+b, k+c) < p-1})
    return len(columns) - sparse_rank(columns, p)


def check_critical_degree():
    """Rank three, modulo rescaling the three coordinates. No assumption of disjoint bases."""
    from itertools import permutations
    xyz = units(3)
    for p in (7, 11):
        space = projective(3, p)
        index = {row: j for j, row in enumerate(space)}
        # Generate the graphic example independently, in every ordered basis of its six labels.
        edges = xyz + ((1, p-1, 0), (1, 0, p-1), (0, 1, p-1))
        graphic = set()
        scales = tuple((1, a, b) for a, b in product(range(1, p), repeat=2))
        action = [tuple(index[direction(tuple(x*y % p for x, y in zip(v, scale)), p)]
                        for v in space) for scale in scales]
        for first in permutations(edges, 3):
            second = tuple(v for v in edges if v not in first)
            if not plane_determinant(first, p) or not plane_determinant(second, p):
                continue
            dual = inverse(first, p)
            ids = [index[direction(coordinates(v, dual, p), p)] for v in second]
            graphic.update(tuple(sorted(t[j] for j in ids)) for t in action)
        seen = set()
        counts = Counter()
        for ids in combinations(range(len(space)), 3):
            if ids in seen:
                continue
            basis = tuple(space[i] for i in ids)
            if not plane_determinant(basis, p):
                continue
            orbit = {tuple(sorted(t[i] for i in ids)) for t in action}
            seen.update(orbit)
            distinct = set(xyz + basis)
            four = any(all(not plane_determinant((u, v, w), p) for w in (a, b))
                       for u, v, a, b in combinations(distinct, 4))
            kind = 'plane' if four else 'graphic' if ids in graphic else 'neither'
            check(kernel_dimension(basis, p, p-4) == 0, ('lower degree', p, basis))
            dim = kernel_dimension(basis, p, p-3)
            check(dim == int(four or ids in graphic), ('critical degree', p, basis, kind, dim))
            counts[kind] += 1
        check(len(seen) == (p*p+p+1)*(p*p+p)*p*p//6, ('coverage', p, len(seen)))
        check(all(counts[k] for k in ('plane', 'graphic', 'neither')), counts)
        print(f'Critical degree over F_{p}: {len(seen)} triples, {sum(counts.values())} orbits',
              dict(counts))


def critical_nullity(forms, p):
    """Use the entire truncated product, including the coordinate factors."""
    n = len(forms[0])
    poly = truncated(forms, (p,)*n, p)
    mons = exponents(p-3, (p,)*n)
    columns = []
    for mon in mons:
        col = {}
        for term, value in poly.items():
            powers = tuple(a+b for a, b in zip(mon, term))
            if max(powers) < p:
                col[powers] = value
        columns.append(col)
    return len(mons) - sparse_rank(columns, p)


def check_lifts():
    """Two plane configurations after projection. The second need not lift."""
    p = 7
    xy = ((1, 1, 0, 0), (1, -1, 0, 0))
    count = 0
    for a, b, c, d in ((0, 0, 0, 0),) + tuple(projective(4, p)):
        forms = units(4) + xy + ((a, b, 1, 1), (c, d, 1, -1))
        dim = critical_nullity(forms, p)
        check(dim == 1 + int(not any((a, b, c, d))), ('lift', forms, dim))
        count += 1
    print(f'Rank-four lifts over F_{p}: {count} representatives, one two-dimensional kernel')


@lru_cache(None)
def evaluation_grid(n, p):
    """Coordinate offsets are normalized to zero. All tests include the axes."""
    powers = [mon for d in range(p-2) for mon in exponents(d, (p,)*n)]
    table = []
    for pt in product(range(1, p), repeat=n):
        row = {}
        for i, mon in enumerate(powers):
            value = 1
            for u, j in zip(pt, mon):
                value = value * pow(u, j, p) % p
            row[i] = value
        table.append((pt, row))
    return len(powers), table


def evaluation_nullity(rows, offsets, p):
    dim, grid = evaluation_grid(len(rows[0]), p)
    data = (row for pt, row in grid
            if all((b + sum(x*y for x, y in zip(form, pt))) % p
                   for form, b in zip(rows, offsets)))
    return dim - sparse_rank(data, p)


def check_affine_evaluation():
    """Determine the rank on the actual complement without forming a product."""
    p = 7
    tested = Counter()
    for a, b in combinations(range(1, p), 2):
        forms = ((1, a), (1, b))
        for offsets in product(range(p), repeat=2):
            check(evaluation_nullity(forms, offsets, p) == int(not any(offsets)),
                  ('four directions', forms, offsets))
            tested['plane'] += 1
    graphic = ((1, -1, 0), (1, 0, -1), (0, 1, -1))
    # Dilation of all coordinates preserves rank and scales every offset.
    for offsets in ((0,)*3,) + tuple(projective(3, p)):
        check(evaluation_nullity(graphic, offsets, p) == int(not any(offsets)),
              ('graphic', offsets))
        tested['graphic'] += 1
    for a, b, c, d in ((0, 0, 0, 0), (1, 0, 0, 0), (1, 3, 2, 6)):
        forms = ((1, 1, 0, 0), (1, -1, 0, 0), (a, b, 1, 1), (c, d, 1, -1))
        for e, f in product((0, 1), repeat=2):
            expected = int(e == 0) + int(not any((a, b, c, d, f)))
            check(evaluation_nullity(forms, (e, 0, f, 0), p) == expected,
                  ('plane pair', forms, e, f))
            tested['plane pairs'] += 1
    print(f'Affine evaluation over F_{p}:', dict(tested))


def check_partial_pencils():
    """At the plane bound, test every intermediate positive degree and multiplicity."""
    from itertools import combinations_with_replacement
    for p, highest in ((5, 2), (7, 3)):
        counts = Counter()
        for d in range(1, highest + 1):
            for slopes in combinations_with_replacement(range(p+1), p+1-d):
                if max(Counter(slopes).values()) + d > p-1:
                    continue
                forms = [(1, -s) if s < p else (0, 1) for s in slopes]
                poly = truncated(forms, (p, p), p)
                cols = [{i+a: value for (a, b), value in poly.items()
                         if i+a < p and d-i+b < p} for i in range(d+1)]
                dim = d+1 - sparse_rank(cols, p)
                check(dim == int(len(set(slopes)) == len(slopes)), ('partial', p, slopes))
                counts[d] += 1
        print(f'Partial pencils over F_{p} by degree:', dict(counts))


def check_fano():
    """Rank of evaluation through degree four on every translated Fano complement over F_8."""
    # Bits are coefficients in the basis 1,t,t^2 with t^3=t+1.
    def mul(a, b):
        z = 0
        for _ in range(3):
            if b & 1:
                z ^= a
            a = (a << 1) ^ (11 if a & 4 else 0)
            b >>= 1
        return z

    times = [[mul(i, j) for j in range(8)] for i in range(8)]
    inv = [0] + [row.index(1) for row in times[1:]]
    powers = [[1] for _ in range(8)]
    for i in range(8):
        for _ in range(4):
            powers[i].append(times[i][powers[i][-1]])
    mons = [a for d in range(5) for a in exponents(d, (5, 5, 5))]
    rows = []
    for x, y, z in product(range(1, 8), repeat=3):
        row = [times[times[powers[x][i]][powers[y][j]]][powers[z][k]] for i, j, k in mons]
        rows.append((x ^ y, x ^ z, y ^ z, x ^ y ^ z, row))
    # Translation normalizes the three coordinate offsets. Dilation makes the first
    # remaining nonzero offset 1. The zero tuple is the concurrent case.
    tested = 0
    for offsets in product(range(8), repeat=4):
        if next((a for a in offsets if a), 1) != 1:
            continue
        a, b, c, d = offsets
        basis = {}
        for l1, l2, l3, l4, row in rows:
            if l1 == a or l2 == b or l3 == c or l4 == d:
                continue
            for i in range(len(mons)):
                if row[i] == 0:
                    continue
                if i not in basis:
                    scale = times[inv[row[i]]]
                    basis[i] = [scale[x] for x in row]
                    break
                scale = times[row[i]]
                row = [x ^ scale[y] for x, y in zip(row, basis[i])]
            if len(basis) == len(mons):
                break
        check(len(mons)-len(basis) == int(not any(offsets)), ('Fano', offsets))
        tested += 1
    check(tested == 586, tested)
    print(f'Fano evaluation over F_8: {tested} offset classes')


if __name__ == '__main__':
    check_charges()
    check_complexes()
    check_small_lists()
    check_bases()
    check_divisibility()
    check_paired_rows()
    check_deletions()
    check_affine_pencils()
    check_pencil_boundary()
    check_critical_degree()
    check_partial_pencils()
    check_lifts()
    check_affine_evaluation()
    check_fano()
    print('All finite checks passed.')
