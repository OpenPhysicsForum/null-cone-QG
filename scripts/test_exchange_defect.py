"""Exact finite tests for the unnormalized exchange defect."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from unittest import TestCase


def defect(weights):
    w=sorted(weights)
    return max(sum(w[len(w)-r:])*(1-sum(w[:r])) for r in range(len(w)+1))


def diagonal_search(w):
    # b*b is the low-weight projection. a maps its source into the range
    # of b. Enumerate every possible source and initial space of b equally
    # sized, without assuming which eigenvalues are optimal.
    best=0
    for r in range(len(w)+1):
        sums=[sum(subset) for subset in combinations(w,r)]
        best=max(best,max(x*(1-y) for x in sums for y in sums))
    return best


class Defect(TestCase):
    def test_extremizers_and_fixed_mass(self):
        for n in range(1,6):
            for values in combinations_with_replacement(range(5),n):
                w=[Q(x,3) for x in values]
                self.assertEqual(diagonal_search(w),defect(w))
                self.assertGreaterEqual(defect(w),defect([sum(w)/n]*n))

    def test_normalized_trace(self):
        for n in range(1,65):
            self.assertEqual(defect([Q(1,n)]*n),Q(n*n//4,n*n))

    def test_small_defect_bounds_rank(self):
        for m in [Q(1,3),Q(1),Q(11,5),Q(5),Q(9)]:
            for n in range(1,41):
                gap=defect([m/n]*n)
                if m<Q(1,2):
                    self.assertEqual(gap,m*(1-m))
                    continue
                if n>m:
                    self.assertGreaterEqual(gap,(1-(m/n)**2)/4)
                for eps in [Q(0),Q(1,10),Q(2,9),Q(249,1000)]:
                    if gap<=eps:
                        self.assertLessEqual(n*n*(1-4*eps),m*m)
