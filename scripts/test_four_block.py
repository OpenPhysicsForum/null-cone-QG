"""Finite matrix tests for the orientation of the exchange."""
from itertools import product
from unittest import TestCase


def overlaps(a, b):
    s = x = y = 0
    for i,j,k,l in product(range(2), repeat=4):
        v = a[i][j]*b[k][l]
        s += abs(v)**2
        x += v.conjugate()*a[k][j]*b[i][l]
        y += v.conjugate()*a[i][l]*b[k][j]
    return s,x,y


class Sewing(TestCase):
    def test_exchange_distinguishes_inputs_and_outputs(self):
        for i,j,k,l in product(range(2), repeat=4):
            def unit(u,v):
                return [[int(r==u and c==v) for c in range(2)] for r in range(2)]
            self.assertEqual(overlaps(unit(i,j),unit(k,l)), (1,int(i==k),int(j==l)))

    def test_complex_contraction(self):
        a,b = [[1,2j],[1-1j,0]], [[2+1j,1],[1j,-1]]
        s,x,_ = overlaps(a,b)
        mixed = sum(abs(sum(a[i][j].conjugate()*b[i][l] for i in range(2)))**2
                    for j,l in product(range(2),repeat=2))
        self.assertAlmostEqual(mixed,x)
        self.assertLessEqual(mixed,s)
