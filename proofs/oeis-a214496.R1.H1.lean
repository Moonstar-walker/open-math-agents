import OMAReductions.R_oeis_a214496_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a214496_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; exact absurd h (lt_irrefl 0)
  · intro _; refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · intro _; refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · intro _; refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · intro _; refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · intro _; refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · intro _; refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · intro _; refine ⟨113, ?_, ?_, ?_⟩ <;> norm_num
  · intro _; refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
