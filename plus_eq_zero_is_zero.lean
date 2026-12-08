import natural_numbers
import zero_not_succ

theorem plus_eq_zero_is_zero {m n : ℕ} ( h : m + n = 0 )
: (n = 0) := by
   cases m with
  | zero => exact h
  | succ j => cases h
