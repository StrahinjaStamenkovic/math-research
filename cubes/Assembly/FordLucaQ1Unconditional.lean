import Main
import FordLuca.Q1

/-! # Ford–Luca Question 1 with the Dirichlet-GRH hypothesis discharged by `grh-compact` -/

theorem ford_luca_question_one {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ FordLuca.F q = p ^ a :=
  FordLuca.q1_of_GRH (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2) hp ha

/-- A lower bound for the number of exact Question 1 witnesses in a finite interval. -/
theorem ford_luca_question_one_many {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hlarge : 2 ^ 78 ≤ p ^ a) :
    let M := p ^ a
    let b := Nat.log 2 M
    8 * M * b < (FordLuca.q1Witnesses p a ((M * (8 * b)) ^ 2)).card :=
  FordLuca.q1_many_of_GRH (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2) hp ha hlarge
