import OMAReductions.R_oeis_a019434_R1

open OMA.R_oeis_a019434_R1

theorem OMA.solution : OMA.R_oeis_a019434_R1.H1 := by
  intro k hlo hhi h24
  interval_cases k
  · refine not_prime_of_iter 21 4485296422913 180 ?_ ?_ ?_ rfl <;> norm_num
  · refine not_prime_of_iter 22 64658705994591851009055774868504577 180 ?_ ?_ ?_ rfl <;> norm_num
  · refine not_prime_of_iter 23 167772161 180 ?_ ?_ ?_ rfl <;> norm_num
  · exact absurd rfl h24
  · refine not_prime_of_iter 25 25991531462657 180 ?_ ?_ ?_ rfl <;> norm_num
  · refine not_prime_of_iter 26 76861124116481 180 ?_ ?_ ?_ rfl <;> norm_num
  · refine not_prime_of_iter 27 151413703311361 180 ?_ ?_ ?_ rfl <;> norm_num
  · refine not_prime_of_iter 28 1766730974551267606529 180 ?_ ?_ ?_ rfl <;> norm_num
  · refine not_prime_of_iter 29 2405286912458753 180 ?_ ?_ ?_ rfl <;> norm_num
  · refine not_prime_of_iter 30 640126220763137 180 ?_ ?_ ?_ rfl <;> norm_num
  · refine not_prime_of_iter 31 46931635677864055013377 180 ?_ ?_ ?_ rfl <;> norm_num
  · refine not_prime_of_iter 32 25409026523137 180 ?_ ?_ ?_ rfl <;> norm_num
