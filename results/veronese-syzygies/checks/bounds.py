"""Finite arithmetic cross-check for the Veronese index paper."""
from math import comb


def check(d):
    u = d + 1
    limit = min(d - 4, (d + 5) // 2)
    last = 2*d + 1 + limit
    assert last == min(3*d - 3, (5*d + 7) // 2)
    assert (last == 3*d - 3) == (d <= 13)
    assert last >= 2*d + 3 and (d == 6 or last >= 2*d + 4)
    for c in range(limit + 1):
        r = 2*u + c
        assert c <= d - 4 and r <= 3*d - 2
        assert r + 2 < 3*(u + 3)
        assert r - (c + 4) <= 2*d - 2
        assert u + c - 1 < 3*(u - 3)
        for a in (3, 4):
            assert u + c + a + 2 < 2*(u + 2)
        size = u + c - 1
        assert size <= 2*u - 6
        for a in (5, 6):
            if u >= 8:
                assert size < 4*(u-5) and size+a+4 < 3*(u+2)
            else:
                assert 2*size+a+1 < 3*(u+2)
        for a in (7, 8):
            assert 2*size+a+1 < ((a+1)//2)*(u+2)
        for z in range(2, c+1):
            assert z*(d+4) > d+4+3*z and z*(d-4) > c+1
        for v in range(1, c+1):
            assert v*(d-2-v) >= d-3 and v*(d-1-v) >= d-2
        for j in range(c+1):
            for p in (1, 2, 3):
                if j == 0 and p == 2:  # zero negative hypercohomology
                    continue
                third = d+4 if j <= 1 and p == 1 else d+2
                assert 2*c-j < third+p+1
        for h in range(c+1):
            s = r - h
            assert s - 2*(d-1) >= 4 and s - (d-1) > d
            if 2*h > d+3:
                assert h == c and s == 2*d+2 and s+2 < 2*(d+3) and s+4 == 2*(d+3)
            if h <= c-3:
                assert h+3 < d+5
            for j in range(1, h+1):
                k = s - 2*j
                assert k >= 1 and k + 3*j <= 3*d - 2
                if j == 1:
                    assert comb(d+2, 2) - 4 - k > comb(d-1, 2)
                    continue
                a = d - j
                points = comb(j, 2) + j*a + a*a
                dual = points - comb(a+2, 2)
                assert dual == comb(d-1, 2) + j - 2
                assert comb(d+2, 2) - 2*j - 2 - k >= dual + 2
        for j in range(1, c+1):
            for v in (1, 2):
                assert comb(d+2, 2) - 1 - (3*d-2-3*j) + v > comb(j-1+v, 2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization to enable assertions.")
    for degree in range(6, 101):
        check(degree)
    print("PASS for degrees 6 through 100")
