"""Finite rational falsification tests for the informal exchange theorem."""
from fractions import Fraction as F
from itertools import product
import unittest


def mul(a, b):
    x,y,z,t = a
    u,v,w,r = b
    return x*u+y*w, x*v+y*r, z*u+t*w, z*v+t*r


def star(a):
    x,y,z,t = a
    return x,z,y,t


def test_pair(a, b, density):
    def tau(x):
        return density[0]*x[0]+density[1]*x[3]
    ab = mul(star(a), b)
    return tau(mul(star(a), a))*tau(mul(star(b), b)), tau(mul(ab, star(ab)))


class Exchange(unittest.TestCase):
    def test_normalized_closure(self):
        p = (1,0,0,0)
        straight, mixed = test_pair(p,p,(F(1,2),)*2)
        self.assertEqual((straight,mixed), (F(1,4), F(1,2)))
        self.assertEqual(2*(straight-mixed), -F(1,2))

    def test_unnormalized_and_nontracial(self):
        matrices = list(product(range(-1,2), repeat=4))
        for d in [(1,1),(1,3)]:
            for a,b in product(matrices,repeat=2):
                p,q = test_pair(a,b,d)
                self.assertGreaterEqual(p,q)

    def test_rotated_hidden_direction(self):
        # Rotation sends the second basis vector to (3/5,4/5).
        p = tuple(F(x,25) for x in (9,12,12,16))
        self.assertEqual(mul(p,p),p)
        straight,mixed = test_pair(p,p,(1,0))
        self.assertEqual(mixed,F(9,25))
        self.assertLess(straight,mixed)


if __name__ == '__main__':
    unittest.main()
