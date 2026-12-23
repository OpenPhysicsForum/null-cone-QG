"""Finite checks of the two-copy area test. All weights relative to s=1."""
import math
import unittest


def ratio(masses, weights):
    pairs = list(zip(masses, weights, strict=True))
    return sum(m*w*w for m,w in pairs)/sum(m*w for m,w in pairs)**2


class AreaResolution(unittest.TestCase):
    def test_mass_threshold(self):
        for m in (.5, 1, 1.5):
            self.assertAlmostEqual(ratio([m,2],[1,1e-20]),1/m)

    def test_continuous_interval_midpoints(self):
        for lower in (.25,.5,1,2):
            mass = math.exp(2*max(0,1/lower-1))
            for lam in (lower,2*lower,10):
                for center in (.001,1,2.5,3,1e6):
                    for k in (8,128):
                        weights = [1.]
                        for j in range(k):
                            s=2+(j+.5)/k
                            weights.append(math.exp((s-1)*(1/lam-1)-(s*s-1)/(2*lam*center)))
                        self.assertLessEqual(max(weights),mass)
                        self.assertLessEqual(ratio([mass]+[1/k]*k,weights),1+1e-13)

    def test_shrinking_width_exposes_interval(self):
        k=1024
        weights=[math.exp(-1-1.5**2/.0002)]+[math.exp(-2-(j+.5)/k-((j+.5)/k-.5)**2/.0002) for j in range(k)]
        self.assertGreater(ratio([1]+[1/k]*k,weights),25)

    def test_endpoint(self):
        for b in (.1,1,10):
            for s in (0.,.5,1,3):
                self.assertAlmostEqual(-s-(s-b)**2/(2*b),-b/2-s*s/(2*b))
