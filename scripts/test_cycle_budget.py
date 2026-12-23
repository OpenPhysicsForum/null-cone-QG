"""Exact primal/dual certificates for uniform approximation on all subunions."""
from fractions import Fraction as Q
from itertools import product
import unittest


def certify(target, budget, coefficients, witness):
    # The F-th bit mask is a subset of complete cycles.
    assert len(target) == len(witness) == 2**len(coefficients)
    assert sum(map(abs, coefficients)) <= budget
    assert sum(map(abs, witness)) <= 1
    errors = [abs(q - sum(c for j,c in enumerate(coefficients) if mask & (1<<j)))
              for mask,q in enumerate(target)]
    adjoint = [sum(w for mask,w in enumerate(witness) if mask & (1<<j))
               for j in range(len(coefficients))]
    lower = sum(w*q for w,q in zip(witness,target)) - budget*max(map(abs,adjoint))
    assert max(errors) == lower
    return lower


class CycleBudgets(unittest.TestCase):
    def test_pair_with_interference(self):
        for i in range(61):
            budget = Q(i,9)
            x = -min(budget/2,Q(5,3))
            witness = [0,0,0,-1] if budget <= Q(10,3) else [0,Q(1,3),Q(1,3),Q(-1,3)]
            optimum = certify([0,-1,-1,-4],budget,[x,x],witness)
            self.assertEqual(optimum,max(4-budget,Q(2,3)))

    def test_complete_cycles(self):
        for count, budget in product(range(1,10),[Q(0),Q(77,3),Q(60),Q(180),Q(300)]):
            target = [-30*mask.bit_count() for mask in range(1<<count)]
            pay = min(30*count,budget)
            witness = [0]*len(target)
            if budget < 30*count:
                witness[-1] = -1
            optimum = certify(target,budget,[-Q(pay,count)]*count,witness)
            self.assertEqual(optimum,max(0,30*count-budget))
