"""Search every integer in (start, start + length] for Erdős problem 647.

If d divides n-k and d*d < n-k, the divisors a of d and the divisors
(n-k)//a are disjoint. Thus 2*tau(d) > k+2 rules out n. After this sieve
we lower-bound tau(n-k) by factoring out small primes and, where needed,
use Fermat's theorem to certify a remaining factor composite. Any survivors
still need the full problem test.
"""

import argparse
from functools import cache
from math import gcd, isqrt


@cache
def tau(value):
    return sum(2 - (i * i == value) for i in range(1, isqrt(value) + 1)
               if value % i == 0)


def prime_list(limit):
    primes = []
    for value in range(2, limit + 1):
        if all(value % p for p in primes if p <= isqrt(value)):
            primes.append(value)
    return primes


SHIFTS = range(1, 97)


def build_wheel(lower):
    modulus, classes = 1, [0]
    for factor in (8, 9, 5, 7, 11, 13, 17, 19, 23, 29):
        next_modulus = modulus * factor
        if next_modulus ** 2 >= lower - max(SHIFTS):
            break
        next_classes = []
        for a in classes:
            for r in range(a, next_modulus, modulus):
                if all(2 * tau(gcd(next_modulus, r-k)) <= k+2 for k in SHIFTS):
                    next_classes.append(r)
        classes = next_classes
        modulus = next_modulus
    return modulus, classes


def failed_shift(n, primes):
    """Return k for which provable divisor factors already exceed k+2."""
    for k in SHIFTS:
        remaining = n-k
        known_count = 1
        for p in primes:
            exponent = 0
            while remaining % p == 0:
                remaining //= p
                exponent += 1
            known_count *= exponent+1
        if remaining == 1:
            lower_bound = 1
        elif isqrt(remaining) ** 2 == remaining:
            lower_bound = 3
        elif 2 * known_count > k+2:
            lower_bound = 2
        elif 4 * known_count > k+2 and pow(2, remaining-1, remaining) != 1:
            # A non-square composite has at least four distinct divisors.
            lower_bound = 4
        else:
            lower_bound = 2
        if known_count * lower_bound > k+2:
            return k
    return None


def search(start, length, prime_limit):
    lower, upper = start + 1, start + length
    modulus, classes = build_wheel(lower)
    primes = [p for p in prime_list(prime_limit) if modulus % p]
    inverses = {p: pow(modulus, -1, p) for p in primes}
    total = 0
    survivors = []
    print(f"wheel: {len(classes)} classes mod {modulus}", flush=True)
    for r in classes:
        first = lower + (r - lower) % modulus
        if first > upper:
            continue
        count = (upper - first) // modulus + 1
        total += count
        keep = bytearray(b'\x01') * count
        eligible = []
        for k in SHIFTS:
            d = gcd(r-k, modulus)
            if 4 * tau(d) > k+2:
                eligible.append((k, isqrt(lower-k-1) // d))
        for p in primes:
            offsets = {(k-first) * inverses[p] % p for k, cap in eligible if p <= cap}
            for offset in offsets:
                if offset < count:
                    keep[offset::p] = bytes(1 + (count-1-offset) // p)
        index = keep.find(b'\x01')
        while index != -1:
            survivors.append(first + index*modulus)
            index = keep.find(b'\x01', index+1)
    print(f"{total} integers after wheel; {len(survivors)} after sieving", flush=True)
    return survivors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('start', type=int)
    parser.add_argument('length', type=int)
    parser.add_argument('--primes', type=int, default=311)
    args = parser.parse_args()
    if args.start < max(SHIFTS) or args.length < 1:
        parser.error('start must be at least 96 and length must be positive')
    survivors = search(args.start, args.length, args.primes)
    for limit in (29, 311, 9973):
        if not survivors:
            break
        primes = prime_list(limit)
        survivors = [n for n in survivors if failed_shift(n, primes) is None]
        print(f'{len(survivors)} remain after divisor tests with primes up to {limit}', flush=True)
    print(f'Searched ({args.start}, {args.start + args.length}].')
    if survivors:
        print('Unresolved:', sorted(survivors))


if __name__ == '__main__':
    main()
