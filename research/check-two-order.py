"""Exhaust the leading-strata avoidance proof for dimensions through four."""
from itertools import permutations, product


def direct(n, beta, allowed_x, allowed_y, difference):
    for x in range(1, 1 << n):
        x_first = (x & -x).bit_length() - 1
        if not (allowed_x >> x_first) & 1:
            continue
        y = difference ^ x
        first = min((j for j in range(n) if (y >> j) & 1), key=beta.__getitem__, default=None)
        if first is not None and (allowed_y >> first) & 1:
            return False
    return True


def branch_test(n, beta, allowed_x, allowed_y, difference):
    r = [(difference >> j) & 1 for j in range(n)]
    d = [(allowed_y >> j) & 1 for j in range(n)]
    suffix = [j for j in range(n) if (allowed_x >> j) & 1]
    rank_to_d = dict(zip(beta, d))
    rank_to_d[n + 1] = 0

    def special(i, force_first):
        return (
            r[i] == 0
            and d[i] == 0
            and (not force_first or not any(r[j] for j in range(i) if beta[j] < beta[i]))
            and not any(d[j] for j in range(i + 1, n) if beta[j] < beta[i])
        )

    if all(special(i, True) for i in suffix):
        return True

    for i0 in suffix:
        if not all(special(i, True) for i in suffix if i < i0):
            continue
        minima = [j for j in range(i0) if r[j]]
        p = min((beta[j] for j in minima), default=n + 1)
        if any(d[j] for j in range(i0 + 1, n) if beta[j] <= p):
            continue
        first = min(p, beta[i0]) if r[i0] == 0 else p
        if rank_to_d[first]:
            continue
        p_next = min(p, beta[i0]) if r[i0] else p
        if not rank_to_d[p_next]:
            return True
        q = next((j for j in range(i0 + 1, n) if r[j] and beta[j] < p_next), n)
        if all(r[i] == 0 and beta[i] < p_next for i in suffix if i0 < i <= q):
            return True
    return False


def main():
    total = 0
    for n in range(1, 5):
        count = 0
        for beta in permutations(range(1, n + 1)):
            for allowed_x, allowed_y, difference in product(range(1 << n), repeat=3):
                expected = direct(n, beta, allowed_x, allowed_y, difference)
                actual = branch_test(n, beta, allowed_x, allowed_y, difference)
                assert expected == actual, (n, beta, allowed_x, allowed_y, difference)
                count += 1
        total += count
        print("Dimension {}: {:,} exact comparisons".format(n, count))
    print("Total: {:,}".format(total))


if __name__ == "__main__":
    main()
