import Main
import FordLuca.Final

/-!
# Unconditional: every value of Carmichael's function is taken at least twice

Conjecture of Banks–Friedlander–Luca–Pappalardi–Shparlinski (Acta Arith. 122, 2006); Ford–Luca (Integers 11A, 2011)
proved it under GRH for Dirichlet L-functions. GRH is `LFunction_ne_zero_of_half_lt_re` from grh-lean (Alpöge's
proof). The deduction `FordLuca.conj1_of_GRH` follows Ford–Luca's Theorem 1, but proves their Conjecture 2 by a
different route (no Ford–Konyagin–Luca prime-chain theorem, no Oesterlé constant): see PrimeCubes/FordLuca.
-/

open ArithmeticFunction

theorem carmichael_value_taken_twice :
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m ≠ n ∧ carmichael m = carmichael n :=
  FordLuca.conj1_of_GRH (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2)
