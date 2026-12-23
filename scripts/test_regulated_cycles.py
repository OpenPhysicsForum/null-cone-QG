"""Finite restrictions of the paired, boost-commuting regulator in the note."""
import unittest
from fractions import Fraction as Q
from itertools import combinations


def cut(m):
    return {(j,k) for j in range(1,31*m+2)
            for k in range(64 if j<=m else 2)}


def expectation(labels):
    # Basis coordinates of vec(R I R) are 1 on the retained pairs.
    # O maps (i,i) to (partner(i),partner(i)) with coefficient -1/2.
    value=Q(0)
    for j,k in labels:
        value -= Q(1,2)
        if k < 2 and (j,1-k) in labels:
            boost = -1 if k==0 else 1
            partner_boost = -boost
            value += -Q(1,2)*(boost*partner_boost-1)
    return value


class RegulatedCycles(unittest.TestCase):
    def test_every_union_in_finite_section(self):
        for size in range(1,7):
            for indices in combinations(range(1,7),size):
                labels={(j,k) for j in indices for k in range(64)}
                self.assertEqual(expectation(labels),-30*size)

    def test_common_regulator(self):
        previous=set()
        for m in range(1,26):
            labels=cut(m)
            self.assertTrue(previous < labels)
            self.assertTrue(all((m,k) in labels for k in range(64)))
            self.assertEqual(len(labels),124*m+2)
            self.assertEqual(expectation(labels),1)
            previous=labels

    def test_complete_cycle_and_partial_cycle_weights(self):
        self.assertEqual(expectation({(1,0),(1,1)}),1)
        self.assertEqual(expectation({(1,0)}),-Q(1,2))
        self.assertEqual(expectation({(1,k) for k in range(64)}),-30)


if __name__=='__main__':
    unittest.main()
