import FordLuca.Q1TableData
import FordLuca.Witness

/-! # Kernel checks of Pocklington rows and coverage for Ford–Luca Question 1 -/

namespace FordLuca

def q1Pairs (block : ℕ) : List (ℕ × ℕ) :=
  ((List.range' (block * 1024) 1024).filter (fun p => 2 ≤ p && noSmallDiv p)).flatMap fun p =>
    ((List.range' 2 28).filter (fun a => decide (p ^ a < 2 ^ 30))).map (p, ·)

def q1BlockOK (block : ℕ) : Bool :=
  (q1Rows block).all (fun (p, a, k, b) => validRow a p k b) &&
    ((q1Rows block).map (fun (p, a, _, _) => (p, a)) == q1Pairs block)

-- Separate declarations let the kernel release its reduction cache between blocks.
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem q1Block0 : q1BlockOK 0 = true := by decide +kernel
private theorem q1Block1 : q1BlockOK 1 = true := by decide +kernel
private theorem q1Block2 : q1BlockOK 2 = true := by decide +kernel
private theorem q1Block3 : q1BlockOK 3 = true := by decide +kernel
private theorem q1Block4 : q1BlockOK 4 = true := by decide +kernel
private theorem q1Block5 : q1BlockOK 5 = true := by decide +kernel
private theorem q1Block6 : q1BlockOK 6 = true := by decide +kernel
private theorem q1Block7 : q1BlockOK 7 = true := by decide +kernel
private theorem q1Block8 : q1BlockOK 8 = true := by decide +kernel
private theorem q1Block9 : q1BlockOK 9 = true := by decide +kernel
private theorem q1Block10 : q1BlockOK 10 = true := by decide +kernel
private theorem q1Block11 : q1BlockOK 11 = true := by decide +kernel
private theorem q1Block12 : q1BlockOK 12 = true := by decide +kernel
private theorem q1Block13 : q1BlockOK 13 = true := by decide +kernel
private theorem q1Block14 : q1BlockOK 14 = true := by decide +kernel
private theorem q1Block15 : q1BlockOK 15 = true := by decide +kernel
private theorem q1Block16 : q1BlockOK 16 = true := by decide +kernel
private theorem q1Block17 : q1BlockOK 17 = true := by decide +kernel
private theorem q1Block18 : q1BlockOK 18 = true := by decide +kernel
private theorem q1Block19 : q1BlockOK 19 = true := by decide +kernel
private theorem q1Block20 : q1BlockOK 20 = true := by decide +kernel
private theorem q1Block21 : q1BlockOK 21 = true := by decide +kernel
private theorem q1Block22 : q1BlockOK 22 = true := by decide +kernel
private theorem q1Block23 : q1BlockOK 23 = true := by decide +kernel
private theorem q1Block24 : q1BlockOK 24 = true := by decide +kernel
private theorem q1Block25 : q1BlockOK 25 = true := by decide +kernel
private theorem q1Block26 : q1BlockOK 26 = true := by decide +kernel
private theorem q1Block27 : q1BlockOK 27 = true := by decide +kernel
private theorem q1Block28 : q1BlockOK 28 = true := by decide +kernel
private theorem q1Block29 : q1BlockOK 29 = true := by decide +kernel
private theorem q1Block30 : q1BlockOK 30 = true := by decide +kernel
private theorem q1Block31 : q1BlockOK 31 = true := by decide +kernel

end

set_option maxRecDepth 4096 in
theorem q1TableChecked {block : ℕ} (h : block < 32) : q1BlockOK block = true := by
  interval_cases block
  · exact q1Block0
  · exact q1Block1
  · exact q1Block2
  · exact q1Block3
  · exact q1Block4
  · exact q1Block5
  · exact q1Block6
  · exact q1Block7
  · exact q1Block8
  · exact q1Block9
  · exact q1Block10
  · exact q1Block11
  · exact q1Block12
  · exact q1Block13
  · exact q1Block14
  · exact q1Block15
  · exact q1Block16
  · exact q1Block17
  · exact q1Block18
  · exact q1Block19
  · exact q1Block20
  · exact q1Block21
  · exact q1Block22
  · exact q1Block23
  · exact q1Block24
  · exact q1Block25
  · exact q1Block26
  · exact q1Block27
  · exact q1Block28
  · exact q1Block29
  · exact q1Block30
  · exact q1Block31

end FordLuca
