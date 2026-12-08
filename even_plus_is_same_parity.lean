import parity
import plus_zero
import plus_succ

theorem even_plus_is_same_parity (m n : ℕ)
: is_even m → (m+n)%2 = n%2
:= by
  intro h
  unfold is_even at h
  induction n using ℕ.rec
  case zero =>
    rewrite [plus_zero]
    rewrite [h]
    rfl
  case succ n ih =>
    rewrite [plus_succ]
    unfold remainder
    rewrite [ih]
    rfl
