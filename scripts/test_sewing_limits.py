"""Exact finite sections of the paired-cut model. No numerical tolerances."""
from fractions import Fraction as Q
from itertools import combinations
import unittest


def insertion(p, q):
    # Matrix element between |i,i*> and |j,j*>. The relative boost
    # multiplies the second copy by (-1)**j. The left factor swaps
    # partners with amplitude -gamma/2 and the right factor swaps them.
    if p == q:
        return -Q(1, 2)
    if p ^ q != 1:
        return Q()
    gamma = Q(1) if p < 2 else Q(1, 2)
    return ((-1)**(p+q)-1)*(-gamma/2)


def cut(indices):
    return sum(insertion(i,j) for i in indices for j in indices)


class Sewing(unittest.TestCase):
    def test_basis_obstruction(self):
        # Coordinates of v_F in the original product basis, pair by pair.
        for mask in range(256):
            labels = [i for i in range(8) if mask & (1 << i)]
            def q(v):
                return sum(a*a*((i == j) - (i == (j ^ 1)) - 1)
                           for (i,j),a in v.items())
            self.assertEqual(q({(i,i): Q(1) for i in labels}), 0)
            # U swaps j. Each + eigenvector is (|2k> + |2k+1>)/sqrt(2).
            v = {(2*k+i,2*k+j): Q(1,2) for k in labels
                 for i in (0,1) for j in (0,1)}
            self.assertEqual(q(v), -len(labels))

    def test_nonadditive(self):
        self.assertEqual(cut([0])+cut([1]), -1)
        self.assertEqual(cut([0,1]), 1)

    def test_every_subset(self):
        for n in range(9):
            for group in combinations(range(8),n):
                singles=sum((i^1) not in group for i in group)
                self.assertEqual(cut(group),int(0 in group and 1 in group)-Q(singles,2))

    def test_two_exhaustions(self):
        previous=set()
        for n in range(1,26):
            pairs=set(range(2*n))
            skew=pairs|set(range(2*n,4*n,2))
            self.assertTrue(previous < skew)
            self.assertEqual(cut(pairs),1)
            self.assertEqual(cut(skew),1-Q(n,2))
            previous=skew

    def test_extreme_weights(self):
        for a in (Q(1),Q(1,3),Q(1,101)):
            for r in range(2,10):
                for outside in (a,Q(1)):
                    for inside in (a,Q(1)):
                        self.assertLessEqual(outside/(outside+(r-1)*inside),
                                             1/(1+(r-1)*a))


if __name__ == '__main__':
    unittest.main()
