"""COPY (not independent) of add_table and no_vector_res from solver/madividedresrows.py, only to reproduce the 381-node claim."""
import math
def add_table(fs):
    """Addition on the element numbers of `Grp fs` (Lean's `Indexed`: mixed radix, first factor most significant)."""
    n = math.prod(fs)

    def dec(a):
        out = []
        for f in reversed(fs):
            out.append(a % f)
            a //= f
        return out[::-1]

    def enc(xs):
        a = 0
        for y, f in zip(xs, fs):
            a = a * f + y
        return a
    return [[enc([(y + z) % f for y, z, f in zip(dec(a), dec(b), fs)]) for b in range(n)] for a in range(n)]


def no_vector_res(n, add, c, Q, t, k, s, M):
    """Mirror of Lean's `noVectorRes` (`true`: no vector); also the node count."""
    nodes = [0]

    def cut(rem, sm, sq):
        return Q - sq < 0 or rem * (Q - sq) < (s - sm) ** 2 or rem * c < abs(s - sm)

    def go(top, x0, rem, pre, sm, sq, ab):
        nodes[0] += 1
        if rem == 0:
            ok = (sm == s and sq == Q and ab <= k and (k - ab) % 2 == 0
                  and all(sum(pre[y] * pre[add[y][g]] for y in range(n)) == t for g in range(1, n)))
            return not ok
        if cut(rem, sm, sq):
            return True
        return all(Q - sq < y * y or (y - x0) % M != 0 or go(top, x0, rem - 1, pre + [y], sm + y, sq + y * y, ab + abs(y))
                   for y in range(-top, top + 1))

    if cut(n, 0, 0):
        return True, 1
    ok = all(Q < y * y or go(abs(y), y, n - 1, [y], y, y * y, abs(y)) for y in range(-c, c + 1))
    return ok, nodes[0]


if __name__ == "__main__":
    add = add_table([2, 5])
    for kk in (126, 125):
        print("bound", kk, no_vector_res(10, add, 14, 1521, 1512, kk, 123, 3))
    print("c=15 (control, must be False)", no_vector_res(10, add, 15, 1521, 1512, 125, 123, 3))
    print("M=1 bound 125", no_vector_res(10, add, 14, 1521, 1512, 125, 123, 1))
