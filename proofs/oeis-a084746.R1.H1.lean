import OMAReductions.R_oeis_a084746_R1
import Mathlib

/-! Finite half: explicit exponents `k ≤ 3` with `n^k - k` prime for `2 ≤ n ≤ 10`
(`2, 2, 3, 23, 5, 47, 7, 79, 997`). -/

theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  intro n h2 h10
  interval_cases n
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
