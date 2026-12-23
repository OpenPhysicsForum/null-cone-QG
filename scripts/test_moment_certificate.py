"""Exact arithmetic for calibrated trace moments. No tolerance rounding."""
from fractions import Fraction as F
from unittest import TestCase
from itertools import combinations_with_replacement


def moments(w):
    return tuple(sum(x**j for x in w) for j in range(1,5))


def defect(w):
    w=sorted(w)
    return max(sum(w[len(w)-r:])*(1-sum(w[:r])) for r in range(len(w)+1))


def bound(z,delta):
    if delta<0:
        raise ValueError('negative uncertainty')
    def ratio(c):
        error=(1+abs(c))**2*delta
        bottom=z[2]-2*c*z[1]+c*c*z[0]
        top=z[3]-2*c*z[2]+c*c*z[1]
        if bottom<=error:
            raise ValueError('unresolved denominator')
        return max(0,(top-error)/(bottom+error)),(top+error)/(bottom-error)
    return ratio(F(1,6))[0]*max(0,1-ratio(F(2,3))[1])


class MomentTest(TestCase):
    def test_sharp_example(self):
        a=[F(1,2)]*2
        b=[F(2,3),F(1,6),F(1,6)]
        self.assertEqual(moments(a)[:2],moments(b)[:2])
        self.assertEqual(defect(a),F(1,4))
        self.assertEqual(defect(b),F(5,9))
        self.assertEqual(bound(moments(b),0),defect(b))
        self.assertGreater(bound(moments(b),F(1,1000)),F(1,2))

    def test_nearby_spectra(self):
        for n in range(1,5):
            for w in combinations_with_replacement([F(k,6) for k in range(9)],n):
                z=moments(w)
                delta=F(1,1000)
                center=[x+(-1)**j*delta for j,x in enumerate(z)]
                try:
                    lo=bound(center,delta)
                except ValueError:
                    continue
                self.assertLessEqual(lo,defect(w))

    def test_unresolved_denominator(self):
        with self.assertRaises(ValueError):
            bound(moments([F(2,3)]),0)
