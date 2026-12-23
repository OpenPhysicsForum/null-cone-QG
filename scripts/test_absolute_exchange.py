"""Independent exact finite checks for both signs of the exchange defect."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from unittest import TestCase


def signs(w):
    w=sorted(w)
    n=len(w)
    top=lambda r:sum(w[n-r:])
    return (max(top(r)*(1-sum(w[:r])) for r in range(n+1)),
            max(top(r)*top(n-r)+max(top(r)-1,0)*sum(w[:r]) for r in range(n+1)))


def partial_maps(w):
    # For rank r of b and rank k of a, the overlap of their ranges has
    # max(0,r+k-n) to min(r,k) common basis directions. Enumerate all
    # input subsets of a carried to those common directions.
    n=len(w)
    hi=lo=0
    for r in range(n+1):
        for k in range(n+1):
            for j in range(max(0,r+k-n),min(r,k)+1):
                for support in combinations(w,k):
                    p0=sum(support)
                    for shared in combinations(support,j):
                        q=sum(shared)
                        for incoming in combinations(w,r):
                            p=p0*sum(incoming)
                            hi=max(hi,q-p)
                            lo=max(lo,p-q)
    return hi,lo


def threshold(m):
    if m<Q(1,2):return m*(1-m)
    if m<=1:return Q(1,4)
    if m<=Q(4,3):return m*m/4
    return m*(m-1)


class AbsoluteExchange(TestCase):
    def test_partial_maps(self):
        for n in range(1,5):
            for values in combinations_with_replacement(range(4),n):
                w=[Q(x,3) for x in values]
                self.assertEqual(partial_maps(w),signs(w))
                flat=[sum(w)/n]*n
                self.assertTrue(all(a>=b for a,b in zip(signs(w),signs(flat))))

    def test_uniform_family(self):
        for m in [Q(1,4),Q(1,2),Q(3,4),Q(1),Q(5,4),Q(4,3),Q(3,2),Q(2),Q(4)]:
            for n in range(1,34):
                actual=max(signs([m/n]*n))
                self.assertLessEqual(actual,threshold(m))
                self.assertGreaterEqual(actual,threshold(m)-m*m/(4*n*n))

    def test_normalization(self):
        self.assertEqual(signs([Q(1),Q(1)]),(0,2))
        self.assertEqual(signs([Q(1,2),Q(1,2)]),(Q(1,4),Q(1,4)))
