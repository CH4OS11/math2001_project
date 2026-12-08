import natural_numbers
import zero_plus
import succ_plus

theorem plus_zero ( m : ℕ )
: m + ℕ.zero = m := by
  induction m using ℕ.rec
  case zero =>
    rewrite [zero_plus]
    rfl
  case succ m ih =>
    rewrite [succ_plus]
    rewrite [ih]
    rfl

