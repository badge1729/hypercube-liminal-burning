import Hypercube

open LiminalBurning

-- Check the advertised domain and both horizons independently of the README.
example (n k : Nat) (hn : 160 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    Lives n k (n - 2) ∧ ¬ Lives n k (n - 1) :=
  linear_capacity n k hn hk hkn

#print axioms LiminalBurning.linear_capacity
