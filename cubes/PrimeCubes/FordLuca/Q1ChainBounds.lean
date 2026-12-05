import FordLuca.Q1Harmonic
import FordLuca.Q1ChainData

/-! # Kernel-checked harmonic chain bounds for the intermediate ranges -/

open Finset
open scoped Classical

namespace FordLuca

private def scaledChainBound (H : ℕ) (data : ℕ → ℕ) (b : ℕ) : ℕ :=
  data (if b ≤ H.sqrt then b else H.sqrt + H / b)

private def q1Bound := scaledChainBound (256 ^ 2) chainData256
private def checkSmall (b : ℕ) : Bool := decide (chainNumerator (2 ^ 24) q1Bound b ≤ q1Bound b)
private def checkQuotient (j : ℕ) : Bool := checkSmall (256 ^ 2 / j)

private def rootTerm (i : ℕ) : ℕ := 2 ^ 24 / (i + 1) + 1
private def edgeTerm (b i : ℕ) : ℕ := q1Bound (b / (2 * (i + 1))) / (2 * (i + 1)) + 1

-- Keep the sums abstract while the slice equalities are composed.
private theorem partialSum_exists (f : ℕ → ℕ) (s n : ℕ) :
    ∃ v : ℕ, v = ∑ i ∈ range n, f (s + i) := ⟨_, rfl⟩

private noncomputable def partialSum (f : ℕ → ℕ) (s n : ℕ) : ℕ :=
  Classical.choose (partialSum_exists f s n)

private theorem partialSum_eq (f : ℕ → ℕ) (s n : ℕ) :
    partialSum f s n = ∑ i ∈ range n, f (s + i) :=
  Classical.choose_spec (partialSum_exists f s n)

private theorem q1Numerator_eq (b : ℕ) :
    chainNumerator (2 ^ 24) q1Bound b =
      partialSum rootTerm 0 b + partialSum (edgeTerm b) 0 (b / 2) := by
  simp only [partialSum_eq, Nat.zero_add]
  rfl

private theorem singletonQuotient (j : ℕ)
    (h : chainNumerator (2 ^ 24) q1Bound (256 ^ 2 / j) ≤ q1Bound (256 ^ 2 / j)) :
    (List.range' j 1).all checkQuotient = true := by
  simp only [List.range'_one, List.all_cons, List.all_nil, Bool.and_true,
    checkQuotient, checkSmall, decide_eq_true_eq, h]

private theorem sumChunks {f : ℕ → ℕ} {s m n l r : ℕ}
    (h₁ : partialSum f s m = l) (h₂ : partialSum f (s + m) n = r) :
    partialSum f s (m + n) = l + r := by
  simp only [partialSum_eq] at *
  rw [sum_range_add]
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using congrArg₂ (· + ·) h₁ h₂

private theorem allChunks {f : ℕ → Bool} {s m n : ℕ}
    (h₁ : (List.range' s m).all f = true) (h₂ : (List.range' (s + m) n).all f = true) :
    (List.range' s (m + n)).all f = true := by
  rw [← List.range'_append_1 (s := s) (m := m) (n := n)]
  simp only [List.all_append, h₁, h₂, Bool.and_self]

-- Bound each kernel reduction by checking disjoint slices in separate declarations.
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checkSmallPart0 : (List.range' 0 111).all checkSmall = true := by decide +kernel
private theorem checkSmallPart111 : (List.range' 111 46).all checkSmall = true := by decide +kernel
private theorem checkSmallPart157 : (List.range' 157 35).all checkSmall = true := by decide +kernel
private theorem checkSmallPart192 : (List.range' 192 29).all checkSmall = true := by decide +kernel
private theorem checkSmallPart221 : (List.range' 221 26).all checkSmall = true := by decide +kernel
private theorem checkSmallPart247 : (List.range' 247 10).all checkSmall = true := by decide +kernel

private theorem q1Root65536_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_3 : partialSum rootTerm 6144 2048 = 4827196 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_4 : partialSum rootTerm 8192 2048 = 3744556 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_5 : partialSum rootTerm 10240 2048 = 3059744 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_6 : partialSum rootTerm 12288 2048 = 2587151 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_7 : partialSum rootTerm 14336 2048 = 2241237 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_8 : partialSum rootTerm 16384 2048 = 1977041 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_9 : partialSum rootTerm 18432 2048 = 1768635 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_10 : partialSum rootTerm 20480 2048 = 1600028 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_11 : partialSum rootTerm 22528 2048 = 1460805 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_12 : partialSum rootTerm 24576 2048 = 1343898 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_13 : partialSum rootTerm 26624 2048 = 1244327 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_14 : partialSum rootTerm 28672 2048 = 1158513 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_15 : partialSum rootTerm 30720 2048 = 1083788 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_16 : partialSum rootTerm 32768 2048 = 1018122 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_17 : partialSum rootTerm 34816 2048 = 959970 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_18 : partialSum rootTerm 36864 2048 = 908109 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_19 : partialSum rootTerm 38912 2048 = 861566 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_20 : partialSum rootTerm 40960 2048 = 819586 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_21 : partialSum rootTerm 43008 2048 = 781484 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_22 : partialSum rootTerm 45056 2048 = 746799 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_23 : partialSum rootTerm 47104 2048 = 715044 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_24 : partialSum rootTerm 49152 2048 = 685899 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_25 : partialSum rootTerm 51200 2048 = 659044 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_26 : partialSum rootTerm 53248 2048 = 634183 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_27 : partialSum rootTerm 55296 2048 = 611166 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_28 : partialSum rootTerm 57344 2048 = 589753 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_29 : partialSum rootTerm 59392 2048 = 569814 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_30 : partialSum rootTerm 61440 2048 = 551127 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root65536_31 : partialSum rootTerm 63488 2048 = 533698 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_0 : partialSum (edgeTerm 65536) 0 2048 = 7091650720 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_1 : partialSum (edgeTerm 65536) 2048 2048 = 34112653 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_2 : partialSum (edgeTerm 65536) 4096 2048 = 13383908 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_3 : partialSum (edgeTerm 65536) 6144 2048 = 8152745 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_4 : partialSum (edgeTerm 65536) 8192 2048 = 4368469 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_5 : partialSum (edgeTerm 65536) 10240 2048 = 3240028 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_6 : partialSum (edgeTerm 65536) 12288 2048 = 2587151 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_7 : partialSum (edgeTerm 65536) 14336 2048 = 2241237 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_8 : partialSum (edgeTerm 65536) 16384 2048 = 989033 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_9 : partialSum (edgeTerm 65536) 18432 2048 = 884826 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_10 : partialSum (edgeTerm 65536) 20480 2048 = 800526 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_11 : partialSum (edgeTerm 65536) 22528 2048 = 730913 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_12 : partialSum (edgeTerm 65536) 24576 2048 = 672467 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_13 : partialSum (edgeTerm 65536) 26624 2048 = 622668 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_14 : partialSum (edgeTerm 65536) 28672 2048 = 579778 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge65536_15 : partialSum (edgeTerm 65536) 30720 2048 = 542409 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal65536 : partialSum rootTerm 0 65536 = 195782467 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 63488) q1Root65536_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 61440) q1Root65536_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 59392) q1Root65536_2
      (sumChunks (f := rootTerm) (s := 6144) (m := 2048) (n := 57344) q1Root65536_3
      (sumChunks (f := rootTerm) (s := 8192) (m := 2048) (n := 55296) q1Root65536_4
      (sumChunks (f := rootTerm) (s := 10240) (m := 2048) (n := 53248) q1Root65536_5
      (sumChunks (f := rootTerm) (s := 12288) (m := 2048) (n := 51200) q1Root65536_6
      (sumChunks (f := rootTerm) (s := 14336) (m := 2048) (n := 49152) q1Root65536_7
      (sumChunks (f := rootTerm) (s := 16384) (m := 2048) (n := 47104) q1Root65536_8
      (sumChunks (f := rootTerm) (s := 18432) (m := 2048) (n := 45056) q1Root65536_9
      (sumChunks (f := rootTerm) (s := 20480) (m := 2048) (n := 43008) q1Root65536_10
      (sumChunks (f := rootTerm) (s := 22528) (m := 2048) (n := 40960) q1Root65536_11
      (sumChunks (f := rootTerm) (s := 24576) (m := 2048) (n := 38912) q1Root65536_12
      (sumChunks (f := rootTerm) (s := 26624) (m := 2048) (n := 36864) q1Root65536_13
      (sumChunks (f := rootTerm) (s := 28672) (m := 2048) (n := 34816) q1Root65536_14
      (sumChunks (f := rootTerm) (s := 30720) (m := 2048) (n := 32768) q1Root65536_15
      (sumChunks (f := rootTerm) (s := 32768) (m := 2048) (n := 30720) q1Root65536_16
      (sumChunks (f := rootTerm) (s := 34816) (m := 2048) (n := 28672) q1Root65536_17
      (sumChunks (f := rootTerm) (s := 36864) (m := 2048) (n := 26624) q1Root65536_18
      (sumChunks (f := rootTerm) (s := 38912) (m := 2048) (n := 24576) q1Root65536_19
      (sumChunks (f := rootTerm) (s := 40960) (m := 2048) (n := 22528) q1Root65536_20
      (sumChunks (f := rootTerm) (s := 43008) (m := 2048) (n := 20480) q1Root65536_21
      (sumChunks (f := rootTerm) (s := 45056) (m := 2048) (n := 18432) q1Root65536_22
      (sumChunks (f := rootTerm) (s := 47104) (m := 2048) (n := 16384) q1Root65536_23
      (sumChunks (f := rootTerm) (s := 49152) (m := 2048) (n := 14336) q1Root65536_24
      (sumChunks (f := rootTerm) (s := 51200) (m := 2048) (n := 12288) q1Root65536_25
      (sumChunks (f := rootTerm) (s := 53248) (m := 2048) (n := 10240) q1Root65536_26
      (sumChunks (f := rootTerm) (s := 55296) (m := 2048) (n := 8192) q1Root65536_27
      (sumChunks (f := rootTerm) (s := 57344) (m := 2048) (n := 6144) q1Root65536_28
      (sumChunks (f := rootTerm) (s := 59392) (m := 2048) (n := 4096) q1Root65536_29
      (sumChunks (f := rootTerm) (s := 61440) (m := 2048) (n := 2048) q1Root65536_30
      q1Root65536_31)))))))))))))))))))))))))))))))

private theorem q1EdgeTotal65536 : partialSum (edgeTerm 65536) 0 32768 = 7165559531 :=
    (sumChunks (f := (edgeTerm 65536)) (s := 0) (m := 2048) (n := 30720) q1Edge65536_0
      (sumChunks (f := (edgeTerm 65536)) (s := 2048) (m := 2048) (n := 28672) q1Edge65536_1
      (sumChunks (f := (edgeTerm 65536)) (s := 4096) (m := 2048) (n := 26624) q1Edge65536_2
      (sumChunks (f := (edgeTerm 65536)) (s := 6144) (m := 2048) (n := 24576) q1Edge65536_3
      (sumChunks (f := (edgeTerm 65536)) (s := 8192) (m := 2048) (n := 22528) q1Edge65536_4
      (sumChunks (f := (edgeTerm 65536)) (s := 10240) (m := 2048) (n := 20480) q1Edge65536_5
      (sumChunks (f := (edgeTerm 65536)) (s := 12288) (m := 2048) (n := 18432) q1Edge65536_6
      (sumChunks (f := (edgeTerm 65536)) (s := 14336) (m := 2048) (n := 16384) q1Edge65536_7
      (sumChunks (f := (edgeTerm 65536)) (s := 16384) (m := 2048) (n := 14336) q1Edge65536_8
      (sumChunks (f := (edgeTerm 65536)) (s := 18432) (m := 2048) (n := 12288) q1Edge65536_9
      (sumChunks (f := (edgeTerm 65536)) (s := 20480) (m := 2048) (n := 10240) q1Edge65536_10
      (sumChunks (f := (edgeTerm 65536)) (s := 22528) (m := 2048) (n := 8192) q1Edge65536_11
      (sumChunks (f := (edgeTerm 65536)) (s := 24576) (m := 2048) (n := 6144) q1Edge65536_12
      (sumChunks (f := (edgeTerm 65536)) (s := 26624) (m := 2048) (n := 4096) q1Edge65536_13
      (sumChunks (f := (edgeTerm 65536)) (s := 28672) (m := 2048) (n := 2048) q1Edge65536_14
      q1Edge65536_15)))))))))))))))

private theorem q1Quotient1 : (List.range' 1 1).all checkQuotient = true := by
  refine singletonQuotient 1 ?_
  rewrite [show 256 ^ 2 / 1 = 65536 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal65536, q1EdgeTotal65536]
  decide +kernel

private theorem q1Root32768_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_3 : partialSum rootTerm 6144 2048 = 4827196 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_4 : partialSum rootTerm 8192 2048 = 3744556 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_5 : partialSum rootTerm 10240 2048 = 3059744 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_6 : partialSum rootTerm 12288 2048 = 2587151 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_7 : partialSum rootTerm 14336 2048 = 2241237 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_8 : partialSum rootTerm 16384 2048 = 1977041 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_9 : partialSum rootTerm 18432 2048 = 1768635 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_10 : partialSum rootTerm 20480 2048 = 1600028 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_11 : partialSum rootTerm 22528 2048 = 1460805 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_12 : partialSum rootTerm 24576 2048 = 1343898 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_13 : partialSum rootTerm 26624 2048 = 1244327 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_14 : partialSum rootTerm 28672 2048 = 1158513 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root32768_15 : partialSum rootTerm 30720 2048 = 1083788 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge32768_0 : partialSum (edgeTerm 32768) 0 2048 = 5102826505 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge32768_1 : partialSum (edgeTerm 32768) 2048 2048 = 21532423 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge32768_2 : partialSum (edgeTerm 32768) 4096 2048 = 7607096 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge32768_3 : partialSum (edgeTerm 32768) 6144 2048 = 4827196 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge32768_4 : partialSum (edgeTerm 32768) 8192 2048 = 1872790 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge32768_5 : partialSum (edgeTerm 32768) 10240 2048 = 1530380 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge32768_6 : partialSum (edgeTerm 32768) 12288 2048 = 1294090 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge32768_7 : partialSum (edgeTerm 32768) 14336 2048 = 1121133 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal32768 : partialSum rootTerm 0 32768 = 184137103 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 30720) q1Root32768_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 28672) q1Root32768_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 26624) q1Root32768_2
      (sumChunks (f := rootTerm) (s := 6144) (m := 2048) (n := 24576) q1Root32768_3
      (sumChunks (f := rootTerm) (s := 8192) (m := 2048) (n := 22528) q1Root32768_4
      (sumChunks (f := rootTerm) (s := 10240) (m := 2048) (n := 20480) q1Root32768_5
      (sumChunks (f := rootTerm) (s := 12288) (m := 2048) (n := 18432) q1Root32768_6
      (sumChunks (f := rootTerm) (s := 14336) (m := 2048) (n := 16384) q1Root32768_7
      (sumChunks (f := rootTerm) (s := 16384) (m := 2048) (n := 14336) q1Root32768_8
      (sumChunks (f := rootTerm) (s := 18432) (m := 2048) (n := 12288) q1Root32768_9
      (sumChunks (f := rootTerm) (s := 20480) (m := 2048) (n := 10240) q1Root32768_10
      (sumChunks (f := rootTerm) (s := 22528) (m := 2048) (n := 8192) q1Root32768_11
      (sumChunks (f := rootTerm) (s := 24576) (m := 2048) (n := 6144) q1Root32768_12
      (sumChunks (f := rootTerm) (s := 26624) (m := 2048) (n := 4096) q1Root32768_13
      (sumChunks (f := rootTerm) (s := 28672) (m := 2048) (n := 2048) q1Root32768_14
      q1Root32768_15)))))))))))))))

private theorem q1EdgeTotal32768 : partialSum (edgeTerm 32768) 0 16384 = 5142611613 :=
    (sumChunks (f := (edgeTerm 32768)) (s := 0) (m := 2048) (n := 14336) q1Edge32768_0
      (sumChunks (f := (edgeTerm 32768)) (s := 2048) (m := 2048) (n := 12288) q1Edge32768_1
      (sumChunks (f := (edgeTerm 32768)) (s := 4096) (m := 2048) (n := 10240) q1Edge32768_2
      (sumChunks (f := (edgeTerm 32768)) (s := 6144) (m := 2048) (n := 8192) q1Edge32768_3
      (sumChunks (f := (edgeTerm 32768)) (s := 8192) (m := 2048) (n := 6144) q1Edge32768_4
      (sumChunks (f := (edgeTerm 32768)) (s := 10240) (m := 2048) (n := 4096) q1Edge32768_5
      (sumChunks (f := (edgeTerm 32768)) (s := 12288) (m := 2048) (n := 2048) q1Edge32768_6
      q1Edge32768_7)))))))

private theorem q1Quotient2 : (List.range' 2 1).all checkQuotient = true := by
  refine singletonQuotient 2 ?_
  rewrite [show 256 ^ 2 / 2 = 32768 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal32768, q1EdgeTotal32768]
  decide +kernel

private theorem q1Root21845_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_3 : partialSum rootTerm 6144 2048 = 4827196 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_4 : partialSum rootTerm 8192 2048 = 3744556 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_5 : partialSum rootTerm 10240 2048 = 3059744 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_6 : partialSum rootTerm 12288 2048 = 2587151 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_7 : partialSum rootTerm 14336 2048 = 2241237 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_8 : partialSum rootTerm 16384 2048 = 1977041 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_9 : partialSum rootTerm 18432 2048 = 1768635 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root21845_10 : partialSum rootTerm 20480 1365 = 1083182 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge21845_0 : partialSum (edgeTerm 21845) 0 2048 = 4194411545 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge21845_1 : partialSum (edgeTerm 21845) 2048 2048 = 15754474 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge21845_2 : partialSum (edgeTerm 21845) 4096 2048 = 5814479 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge21845_3 : partialSum (edgeTerm 21845) 6144 2048 = 2414107 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge21845_4 : partialSum (edgeTerm 21845) 8192 2048 = 1872790 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge21845_5 : partialSum (edgeTerm 21845) 10240 682 = 541194 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal21845 : partialSum rootTerm 0 21845 = 177328926 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 19797) q1Root21845_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 17749) q1Root21845_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 15701) q1Root21845_2
      (sumChunks (f := rootTerm) (s := 6144) (m := 2048) (n := 13653) q1Root21845_3
      (sumChunks (f := rootTerm) (s := 8192) (m := 2048) (n := 11605) q1Root21845_4
      (sumChunks (f := rootTerm) (s := 10240) (m := 2048) (n := 9557) q1Root21845_5
      (sumChunks (f := rootTerm) (s := 12288) (m := 2048) (n := 7509) q1Root21845_6
      (sumChunks (f := rootTerm) (s := 14336) (m := 2048) (n := 5461) q1Root21845_7
      (sumChunks (f := rootTerm) (s := 16384) (m := 2048) (n := 3413) q1Root21845_8
      (sumChunks (f := rootTerm) (s := 18432) (m := 2048) (n := 1365) q1Root21845_9
      q1Root21845_10))))))))))

private theorem q1EdgeTotal21845 : partialSum (edgeTerm 21845) 0 10922 = 4220808589 :=
    (sumChunks (f := (edgeTerm 21845)) (s := 0) (m := 2048) (n := 8874) q1Edge21845_0
      (sumChunks (f := (edgeTerm 21845)) (s := 2048) (m := 2048) (n := 6826) q1Edge21845_1
      (sumChunks (f := (edgeTerm 21845)) (s := 4096) (m := 2048) (n := 4778) q1Edge21845_2
      (sumChunks (f := (edgeTerm 21845)) (s := 6144) (m := 2048) (n := 2730) q1Edge21845_3
      (sumChunks (f := (edgeTerm 21845)) (s := 8192) (m := 2048) (n := 682) q1Edge21845_4
      q1Edge21845_5)))))

private theorem q1Quotient3 : (List.range' 3 1).all checkQuotient = true := by
  refine singletonQuotient 3 ?_
  rewrite [show 256 ^ 2 / 3 = 21845 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal21845, q1EdgeTotal21845]
  decide +kernel

private theorem q1Root16384_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root16384_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root16384_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root16384_3 : partialSum rootTerm 6144 2048 = 4827196 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root16384_4 : partialSum rootTerm 8192 2048 = 3744556 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root16384_5 : partialSum rootTerm 10240 2048 = 3059744 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root16384_6 : partialSum rootTerm 12288 2048 = 2587151 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root16384_7 : partialSum rootTerm 14336 2048 = 2241237 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge16384_0 : partialSum (edgeTerm 16384) 0 2048 = 3661785202 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge16384_1 : partialSum (edgeTerm 16384) 2048 2048 = 12431643 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge16384_2 : partialSum (edgeTerm 16384) 4096 2048 = 3401993 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge16384_3 : partialSum (edgeTerm 16384) 6144 2048 = 2414107 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal16384 : partialSum rootTerm 0 16384 = 172500068 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 14336) q1Root16384_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 12288) q1Root16384_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 10240) q1Root16384_2
      (sumChunks (f := rootTerm) (s := 6144) (m := 2048) (n := 8192) q1Root16384_3
      (sumChunks (f := rootTerm) (s := 8192) (m := 2048) (n := 6144) q1Root16384_4
      (sumChunks (f := rootTerm) (s := 10240) (m := 2048) (n := 4096) q1Root16384_5
      (sumChunks (f := rootTerm) (s := 12288) (m := 2048) (n := 2048) q1Root16384_6
      q1Root16384_7)))))))

private theorem q1EdgeTotal16384 : partialSum (edgeTerm 16384) 0 8192 = 3680032945 :=
    (sumChunks (f := (edgeTerm 16384)) (s := 0) (m := 2048) (n := 6144) q1Edge16384_0
      (sumChunks (f := (edgeTerm 16384)) (s := 2048) (m := 2048) (n := 4096) q1Edge16384_1
      (sumChunks (f := (edgeTerm 16384)) (s := 4096) (m := 2048) (n := 2048) q1Edge16384_2
      q1Edge16384_3)))

private theorem q1Quotient4 : (List.range' 4 1).all checkQuotient = true := by
  refine singletonQuotient 4 ?_
  rewrite [show 256 ^ 2 / 4 = 16384 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal16384, q1EdgeTotal16384]
  decide +kernel

private theorem q1Root13107_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root13107_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root13107_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root13107_3 : partialSum rootTerm 6144 2048 = 4827196 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root13107_4 : partialSum rootTerm 8192 2048 = 3744556 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root13107_5 : partialSum rootTerm 10240 2048 = 3059744 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root13107_6 : partialSum rootTerm 12288 819 = 1082892 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge13107_0 : partialSum (edgeTerm 13107) 0 2048 = 3279583461 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge13107_1 : partialSum (edgeTerm 13107) 2048 2048 = 9934161 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge13107_2 : partialSum (edgeTerm 13107) 4096 2048 = 3401993 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge13107_3 : partialSum (edgeTerm 13107) 6144 409 = 540783 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal13107 : partialSum rootTerm 0 13107 = 168754572 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 11059) q1Root13107_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 9011) q1Root13107_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 6963) q1Root13107_2
      (sumChunks (f := rootTerm) (s := 6144) (m := 2048) (n := 4915) q1Root13107_3
      (sumChunks (f := rootTerm) (s := 8192) (m := 2048) (n := 2867) q1Root13107_4
      (sumChunks (f := rootTerm) (s := 10240) (m := 2048) (n := 819) q1Root13107_5
      q1Root13107_6))))))

private theorem q1EdgeTotal13107 : partialSum (edgeTerm 13107) 0 6553 = 3293460398 :=
    (sumChunks (f := (edgeTerm 13107)) (s := 0) (m := 2048) (n := 4505) q1Edge13107_0
      (sumChunks (f := (edgeTerm 13107)) (s := 2048) (m := 2048) (n := 2457) q1Edge13107_1
      (sumChunks (f := (edgeTerm 13107)) (s := 4096) (m := 2048) (n := 409) q1Edge13107_2
      q1Edge13107_3)))

private theorem q1Quotient5 : (List.range' 5 1).all checkQuotient = true := by
  refine singletonQuotient 5 ?_
  rewrite [show 256 ^ 2 / 5 = 13107 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal13107, q1EdgeTotal13107]
  decide +kernel

private theorem q1Root10922_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root10922_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root10922_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root10922_3 : partialSum rootTerm 6144 2048 = 4827196 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root10922_4 : partialSum rootTerm 8192 2048 = 3744556 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root10922_5 : partialSum rootTerm 10240 682 = 1082048 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge10922_0 : partialSum (edgeTerm 10922) 0 2048 = 3001353594 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge10922_1 : partialSum (edgeTerm 10922) 2048 2048 = 8225242 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge10922_2 : partialSum (edgeTerm 10922) 4096 1365 = 2413185 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal10922 : partialSum rootTerm 0 10922 = 165693984 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 8874) q1Root10922_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 6826) q1Root10922_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 4778) q1Root10922_2
      (sumChunks (f := rootTerm) (s := 6144) (m := 2048) (n := 2730) q1Root10922_3
      (sumChunks (f := rootTerm) (s := 8192) (m := 2048) (n := 682) q1Root10922_4
      q1Root10922_5)))))

private theorem q1EdgeTotal10922 : partialSum (edgeTerm 10922) 0 5461 = 3011992021 :=
    (sumChunks (f := (edgeTerm 10922)) (s := 0) (m := 2048) (n := 3413) q1Edge10922_0
      (sumChunks (f := (edgeTerm 10922)) (s := 2048) (m := 2048) (n := 1365) q1Edge10922_1
      q1Edge10922_2))

private theorem q1Quotient6 : (List.range' 6 1).all checkQuotient = true := by
  refine singletonQuotient 6 ?_
  rewrite [show 256 ^ 2 / 6 = 10922 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal10922, q1EdgeTotal10922]
  decide +kernel

private theorem q1Root9362_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root9362_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root9362_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root9362_3 : partialSum rootTerm 6144 2048 = 4827196 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root9362_4 : partialSum rootTerm 8192 1170 = 2240236 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge9362_0 : partialSum (edgeTerm 9362) 0 2048 = 2792157829 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge9362_1 : partialSum (edgeTerm 9362) 2048 2048 = 6932385 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge9362_2 : partialSum (edgeTerm 9362) 4096 585 = 1120060 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal9362 : partialSum rootTerm 0 9362 = 163107616 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 7314) q1Root9362_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 5266) q1Root9362_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 3218) q1Root9362_2
      (sumChunks (f := rootTerm) (s := 6144) (m := 2048) (n := 1170) q1Root9362_3
      q1Root9362_4))))

private theorem q1EdgeTotal9362 : partialSum (edgeTerm 9362) 0 4681 = 2800210274 :=
    (sumChunks (f := (edgeTerm 9362)) (s := 0) (m := 2048) (n := 2633) q1Edge9362_0
      (sumChunks (f := (edgeTerm 9362)) (s := 2048) (m := 2048) (n := 585) q1Edge9362_1
      q1Edge9362_2))

private theorem q1Quotient7 : (List.range' 7 1).all checkQuotient = true := by
  refine singletonQuotient 7 ?_
  rewrite [show 256 ^ 2 / 7 = 9362 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal9362, q1EdgeTotal9362]
  decide +kernel

private theorem q1Root8192_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root8192_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root8192_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root8192_3 : partialSum rootTerm 6144 2048 = 4827196 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge8192_0 : partialSum (edgeTerm 8192) 0 2048 = 2617633952 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge8192_1 : partialSum (edgeTerm 8192) 2048 2048 = 5814550 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal8192 : partialSum rootTerm 0 8192 = 160867380 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 6144) q1Root8192_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 4096) q1Root8192_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 2048) q1Root8192_2
      q1Root8192_3)))

private theorem q1EdgeTotal8192 : partialSum (edgeTerm 8192) 0 4096 = 2623448502 :=
    (sumChunks (f := (edgeTerm 8192)) (s := 0) (m := 2048) (n := 2048) q1Edge8192_0
      q1Edge8192_1)

private theorem q1Quotient8 : (List.range' 8 1).all checkQuotient = true := by
  refine singletonQuotient 8 ?_
  rewrite [show 256 ^ 2 / 8 = 8192 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal8192, q1EdgeTotal8192]
  decide +kernel

private theorem q1Root7281_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root7281_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root7281_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root7281_3 : partialSum rootTerm 6144 1137 = 2849003 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge7281_0 : partialSum (edgeTerm 7281) 0 2048 = 2459378137 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge7281_1 : partialSum (edgeTerm 7281) 2048 1592 = 4824361 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal7281 : partialSum rootTerm 0 7281 = 158889187 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 5233) q1Root7281_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 3185) q1Root7281_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 1137) q1Root7281_2
      q1Root7281_3)))

private theorem q1EdgeTotal7281 : partialSum (edgeTerm 7281) 0 3640 = 2464202498 :=
    (sumChunks (f := (edgeTerm 7281)) (s := 0) (m := 2048) (n := 1592) q1Edge7281_0
      q1Edge7281_1)

private theorem q1Quotient9 : (List.range' 9 1).all checkQuotient = true := by
  refine singletonQuotient 9 ?_
  rewrite [show 256 ^ 2 / 9 = 7281 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal7281, q1EdgeTotal7281]
  decide +kernel

private theorem q1Root6553_0 : partialSum rootTerm 0 2048 = 137609150 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root6553_1 : partialSum rootTerm 2048 2048 = 11628091 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root6553_2 : partialSum rootTerm 4096 2048 = 6802943 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Root6553_3 : partialSum rootTerm 6144 409 = 1081362 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge6553_0 : partialSum (edgeTerm 6553) 0 2048 = 2338938271 := by
  rewrite [partialSum_eq]
  decide +kernel
private theorem q1Edge6553_1 : partialSum (edgeTerm 6553) 2048 1228 = 3940475 := by
  rewrite [partialSum_eq]
  decide +kernel

private theorem q1RootTotal6553 : partialSum rootTerm 0 6553 = 157121546 :=
    (sumChunks (f := rootTerm) (s := 0) (m := 2048) (n := 4505) q1Root6553_0
      (sumChunks (f := rootTerm) (s := 2048) (m := 2048) (n := 2457) q1Root6553_1
      (sumChunks (f := rootTerm) (s := 4096) (m := 2048) (n := 409) q1Root6553_2
      q1Root6553_3)))

private theorem q1EdgeTotal6553 : partialSum (edgeTerm 6553) 0 3276 = 2342878746 :=
    (sumChunks (f := (edgeTerm 6553)) (s := 0) (m := 2048) (n := 1228) q1Edge6553_0
      q1Edge6553_1)

private theorem q1Quotient10 : (List.range' 10 1).all checkQuotient = true := by
  refine singletonQuotient 10 ?_
  rewrite [show 256 ^ 2 / 10 = 6553 by decide +kernel, q1Numerator_eq]
  rewrite [q1RootTotal6553, q1EdgeTotal6553]
  decide +kernel

private theorem checkQuotientPart11 : (List.range' 11 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart12 : (List.range' 12 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart13 : (List.range' 13 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart14 : (List.range' 14 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart15 : (List.range' 15 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart16 : (List.range' 16 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart17 : (List.range' 17 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart18 : (List.range' 18 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart19 : (List.range' 19 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart20 : (List.range' 20 1).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart21 : (List.range' 21 2).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart23 : (List.range' 23 2).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart25 : (List.range' 25 2).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart27 : (List.range' 27 2).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart29 : (List.range' 29 2).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart31 : (List.range' 31 2).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart33 : (List.range' 33 3).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart36 : (List.range' 36 3).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart39 : (List.range' 39 3).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart42 : (List.range' 42 4).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart46 : (List.range' 46 4).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart50 : (List.range' 50 4).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart54 : (List.range' 54 5).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart59 : (List.range' 59 5).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart64 : (List.range' 64 6).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart70 : (List.range' 70 6).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart76 : (List.range' 76 7).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart83 : (List.range' 83 8).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart91 : (List.range' 91 8).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart99 : (List.range' 99 9).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart108 : (List.range' 108 10).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart118 : (List.range' 118 11).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart129 : (List.range' 129 12).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart141 : (List.range' 141 13).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart154 : (List.range' 154 15).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart169 : (List.range' 169 16).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart185 : (List.range' 185 18).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart203 : (List.range' 203 19).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart222 : (List.range' 222 21).all checkQuotient = true := by decide +kernel
private theorem checkQuotientPart243 : (List.range' 243 14).all checkQuotient = true := by decide +kernel

end

private theorem chain256_checked :
    q1Bound (256 ^ 2) + 2 ^ 24 ≤ 440 * 2 ^ 24 ∧
      ∀ j : ℕ, 0 < j → chainNumerator (2 ^ 24) q1Bound (256 ^ 2 / j) ≤ q1Bound (256 ^ 2 / j) := by
  have hs : (List.range' 0 257).all checkSmall = true :=
    (allChunks (f := checkSmall) (s := 0) (m := 111) (n := 146) checkSmallPart0
      (allChunks (f := checkSmall) (s := 111) (m := 46) (n := 100) checkSmallPart111
      (allChunks (f := checkSmall) (s := 157) (m := 35) (n := 65) checkSmallPart157
      (allChunks (f := checkSmall) (s := 192) (m := 29) (n := 36) checkSmallPart192
      (allChunks (f := checkSmall) (s := 221) (m := 26) (n := 10) checkSmallPart221
      checkSmallPart247)))))
  have hl : (List.range' 1 256).all checkQuotient = true :=
    (allChunks (f := checkQuotient) (s := 1) (m := 1) (n := 255) q1Quotient1
      (allChunks (f := checkQuotient) (s := 2) (m := 1) (n := 254) q1Quotient2
      (allChunks (f := checkQuotient) (s := 3) (m := 1) (n := 253) q1Quotient3
      (allChunks (f := checkQuotient) (s := 4) (m := 1) (n := 252) q1Quotient4
      (allChunks (f := checkQuotient) (s := 5) (m := 1) (n := 251) q1Quotient5
      (allChunks (f := checkQuotient) (s := 6) (m := 1) (n := 250) q1Quotient6
      (allChunks (f := checkQuotient) (s := 7) (m := 1) (n := 249) q1Quotient7
      (allChunks (f := checkQuotient) (s := 8) (m := 1) (n := 248) q1Quotient8
      (allChunks (f := checkQuotient) (s := 9) (m := 1) (n := 247) q1Quotient9
      (allChunks (f := checkQuotient) (s := 10) (m := 1) (n := 246) q1Quotient10
      (allChunks (f := checkQuotient) (s := 11) (m := 1) (n := 245) checkQuotientPart11
      (allChunks (f := checkQuotient) (s := 12) (m := 1) (n := 244) checkQuotientPart12
      (allChunks (f := checkQuotient) (s := 13) (m := 1) (n := 243) checkQuotientPart13
      (allChunks (f := checkQuotient) (s := 14) (m := 1) (n := 242) checkQuotientPart14
      (allChunks (f := checkQuotient) (s := 15) (m := 1) (n := 241) checkQuotientPart15
      (allChunks (f := checkQuotient) (s := 16) (m := 1) (n := 240) checkQuotientPart16
      (allChunks (f := checkQuotient) (s := 17) (m := 1) (n := 239) checkQuotientPart17
      (allChunks (f := checkQuotient) (s := 18) (m := 1) (n := 238) checkQuotientPart18
      (allChunks (f := checkQuotient) (s := 19) (m := 1) (n := 237) checkQuotientPart19
      (allChunks (f := checkQuotient) (s := 20) (m := 1) (n := 236) checkQuotientPart20
      (allChunks (f := checkQuotient) (s := 21) (m := 2) (n := 234) checkQuotientPart21
      (allChunks (f := checkQuotient) (s := 23) (m := 2) (n := 232) checkQuotientPart23
      (allChunks (f := checkQuotient) (s := 25) (m := 2) (n := 230) checkQuotientPart25
      (allChunks (f := checkQuotient) (s := 27) (m := 2) (n := 228) checkQuotientPart27
      (allChunks (f := checkQuotient) (s := 29) (m := 2) (n := 226) checkQuotientPart29
      (allChunks (f := checkQuotient) (s := 31) (m := 2) (n := 224) checkQuotientPart31
      (allChunks (f := checkQuotient) (s := 33) (m := 3) (n := 221) checkQuotientPart33
      (allChunks (f := checkQuotient) (s := 36) (m := 3) (n := 218) checkQuotientPart36
      (allChunks (f := checkQuotient) (s := 39) (m := 3) (n := 215) checkQuotientPart39
      (allChunks (f := checkQuotient) (s := 42) (m := 4) (n := 211) checkQuotientPart42
      (allChunks (f := checkQuotient) (s := 46) (m := 4) (n := 207) checkQuotientPart46
      (allChunks (f := checkQuotient) (s := 50) (m := 4) (n := 203) checkQuotientPart50
      (allChunks (f := checkQuotient) (s := 54) (m := 5) (n := 198) checkQuotientPart54
      (allChunks (f := checkQuotient) (s := 59) (m := 5) (n := 193) checkQuotientPart59
      (allChunks (f := checkQuotient) (s := 64) (m := 6) (n := 187) checkQuotientPart64
      (allChunks (f := checkQuotient) (s := 70) (m := 6) (n := 181) checkQuotientPart70
      (allChunks (f := checkQuotient) (s := 76) (m := 7) (n := 174) checkQuotientPart76
      (allChunks (f := checkQuotient) (s := 83) (m := 8) (n := 166) checkQuotientPart83
      (allChunks (f := checkQuotient) (s := 91) (m := 8) (n := 158) checkQuotientPart91
      (allChunks (f := checkQuotient) (s := 99) (m := 9) (n := 149) checkQuotientPart99
      (allChunks (f := checkQuotient) (s := 108) (m := 10) (n := 139) checkQuotientPart108
      (allChunks (f := checkQuotient) (s := 118) (m := 11) (n := 128) checkQuotientPart118
      (allChunks (f := checkQuotient) (s := 129) (m := 12) (n := 116) checkQuotientPart129
      (allChunks (f := checkQuotient) (s := 141) (m := 13) (n := 103) checkQuotientPart141
      (allChunks (f := checkQuotient) (s := 154) (m := 15) (n := 88) checkQuotientPart154
      (allChunks (f := checkQuotient) (s := 169) (m := 16) (n := 72) checkQuotientPart169
      (allChunks (f := checkQuotient) (s := 185) (m := 18) (n := 54) checkQuotientPart185
      (allChunks (f := checkQuotient) (s := 203) (m := 19) (n := 35) checkQuotientPart203
      (allChunks (f := checkQuotient) (s := 222) (m := 21) (n := 14) checkQuotientPart222
      checkQuotientPart243)))))))))))))))))))))))))))))))))))))))))))))))))
  refine ⟨by decide +kernel, ?_⟩
  intro j hj
  by_cases h : j ≤ 256
  · have hjmem : j ∈ List.range' 1 256 := by
      rw [List.mem_range']
      exact ⟨j - 1, by omega, by omega⟩
    exact of_decide_eq_true (List.all_eq_true.mp hl j hjmem)
  · have hb : 256 ^ 2 / j < 257 := by
      by_contra! hj'
      have hp := (Nat.le_div_iff_mul_le hj).mp hj'
      omega
    have hbmem : 256 ^ 2 / j ∈ List.range' 0 257 := by
      rw [List.mem_range']
      exact ⟨256 ^ 2 / j, hb, by omega⟩
    exact of_decide_eq_true (List.all_eq_true.mp hs (256 ^ 2 / j) hbmem)

private theorem bad_inv_sum_of_bounds {Y T H c : ℕ} {bound : ℕ → ℕ} (hY : 2 ≤ Y) (hh : T / Y ≤ H)
    (hbound : bound H + 2 ^ 24 ≤ c * 2 ^ 24)
    (hcert : ∀ j : ℕ, 0 < j → chainNumerator (2 ^ 24) bound (H / j) ≤ bound (H / j)) :
    (∑ n ∈ PP Y T, (1 : ℝ) / n) +
        (∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / r) ≤
      (c : ℝ) * ∑ n ∈ PP Y T, (1 : ℝ) / n := by
  have hchildren := bad_inv_sum_le_of_certificate hY hh (by positivity : 0 < 2 ^ 24) hcert
  let P := ∑ n ∈ PP Y T, (1 : ℝ) / n
  have hP : 0 ≤ P := sum_nonneg (fun _ _ => by positivity)
  have hcoefficient : (1 : ℝ) + (bound H : ℝ) / (2 ^ 24 : ℕ) ≤ c := by
    have hK : (0 : ℝ) < ((2 ^ 24 : ℕ) : ℝ) := by positivity
    have hcast : (bound H : ℝ) + ((2 ^ 24 : ℕ) : ℝ) ≤
        (c : ℝ) * ((2 ^ 24 : ℕ) : ℝ) := by exact_mod_cast hbound
    have hfrac := (div_le_iff₀ hK).2 hcast
    rw [add_div, div_self hK.ne'] at hfrac
    linarith
  calc
    _ ≤ P + ((bound H : ℝ) / (2 ^ 24 : ℕ)) * P := add_le_add le_rfl hchildren
    _ = (1 + (bound H : ℝ) / (2 ^ 24 : ℕ)) * P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoefficient hP

theorem bad_inv_sum_256 {Y T : ℕ} (hY : 2 ≤ Y) (hh : T / Y ≤ 256 ^ 2) :
    (∑ n ∈ PP Y T, (1 : ℝ) / n) +
        (∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / r) ≤
      440 * ∑ n ∈ PP Y T, (1 : ℝ) / n :=
  bad_inv_sum_of_bounds hY hh chain256_checked.1 chain256_checked.2

end FordLuca
