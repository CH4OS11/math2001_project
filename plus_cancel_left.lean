import plus_cancel_right
import plus_comm

theorem plus_cancel_left (m n k : ℕ)
: k + m = k + n → m = n := by
  -- Introduce hypothesis
  intro h
  -- Rewrite left and right side of h with commutativity of addition
  rewrite[plus_comm k m, plus_comm k n] at h
  -- Finish proof by using plus_cancel_right (I did this right before)
  exact plus_cancel_right k h


theorem plus_cancel_left2 (m n k : ℕ)
: k + m = k + n → m = n := by
  induction k using ℕ.rec
  case zero =>
    intro h
    rewrite [zero_plus] at h
    rewrite [zero_plus] at h
    exact h
  case succ k ih =>
    intro h
    rewrite [succ_plus] at h
    rewrite [succ_plus] at h
    injection h with h -- This is similar to congr, but for a prop instead of simplifing a goal.
    apply ih
    exact h


theorem plus_cancel_left3 (m n k : ℕ)
: k + m = k + n → m = n := by
  intro h
  rewrite[plus_comm k m , plus_comm k n] at h
  exact plus_cancel_right k h

