import OMAReductions.R_oeis_a228144_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a228144_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · refine ⟨2, 1, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 1, 4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 1, 4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1, 4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6, 1, 2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1, 7, ?_, ?_, ?_, ?_⟩ <;> norm_num
