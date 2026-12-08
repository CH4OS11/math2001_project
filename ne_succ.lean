import natural_numbers
import peano

theorem ne_succ ( n : ℕ )
: n ≠ n.succ := by
 induction n with
  | zero =>
    intro h
    cases h
  | succ k ih =>
    intro h
    injection h with h'
    exact ih h'
    
theorem ne_succ2 ( n : ℕ )
: n ≠ n.succ := by
  induction n using ℕ.rec
  case zero =>
    exact zero_not_succ 0
  case succ n ih =>
    intro h
    apply ih
    exact succ_inj h

theorem ne_succ3 ( n : ℕ ) 
: n ≠ n.succ := by
  induction n using ℕ.rec
  case zero =>
    intro h
    apply zero_not_succ ℕ.zero
    show ℕ.zero = ℕ.zero.succ
    exact h
  case succ n ih =>
    intro h
    apply ih
    apply succ_inj
    exact h
