"""Exact finite tests for the least visible state weight in exchange."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from unittest import TestCase


def defect(weights):
    w=sorted(weights)
    return max(sum(w[len(w)-r:])*(1-sum(w[:r])) for r in range(len(w)+1))


class WeightFloor(TestCase):
    def test_uniform_lower_bound(self):
        tested=0
        for n in range(1,6):
            for v in combinations_with_replacement(range(13),n):
                w=[Q(x,10) for x in v]
                if sum(w)<Q(1,2):
                    continue
                self.assertGreaterEqual(4*defect(w)+min(w)**2,1)
                tested+=1
        self.assertGreater(tested,8000)

    def test_sharp_odd_spectra(self):
        for n in range(1,32,2):
            self.assertEqual(4*defect([Q(1,n)]*n),1-Q(1,n*n))

    def test_small_mass_escape(self):
        for n in (2,16,64):
            self.assertEqual(defect([Q(1,10)]+[0]*(n-1)), Q(1,10))

    def test_two_state_normalization(self):
        for k in range(1,20):
            ratio=2**k
            self.assertEqual(defect([1,ratio]),0)
            self.assertGreater(defect([Q(99,100),Q(99*ratio,100)]),0)
            self.assertEqual(defect([Q(1,1+ratio),Q(ratio,1+ratio)]),Q(ratio,1+ratio)**2)
