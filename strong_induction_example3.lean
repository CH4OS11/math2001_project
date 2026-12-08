import natural_numbers
import times_left_distrib
import times_one
import strong_induction
import lt_succ
import times_succ
import plus_assoc
import plus_comm

private def f : ℕ → ℕ
| 0 => 0
| ℕ.succ n => n.succ + f n

/- proof using ordinary induction -/
example ( n : ℕ ) : 2 * f n = n * (n + 1) := by
  induction n using ℕ.rec
  case zero =>
    unfold f
    rfl
  case succ n ih =>
    unfold f
    rw [times_left_distrib]
    rw [ih]
    rw [times_comm n (n + 1)]
    have e : ∀ m : ℕ, m + 1 = m.succ := by
      intro m
      show m + ℕ.succ ℕ.zero = m.succ
      rw [plus_succ, plus_zero]
    rw [e n]
    rw [e n.succ]
    rw [times_succ n.succ n.succ, times_succ n.succ n]
    have h2 : ∀ x : ℕ, 2 * x = x + x := by
      intro x
      rw [times_comm 2 x]
      show x * ℕ.succ 1 = x + x
      rw [times_succ, times_one]
    rw [h2]
    rw [plus_assoc]

/-proof using strong induction-/
example ( n : ℕ ) : 2 * f n = n * (n + 1) := by
  induction n using strong_induction
  case ih n ih =>
    cases n
    case zero =>
      unfold f
      rfl
    case succ n =>
      have h : 2 * f n = n * (n + 1) := ih n (lt_succ n)
      unfold f
      rw [times_left_distrib]
      rw [h]
      rw [times_comm n (n + 1)]
      have e: ∀ m : ℕ, m + 1 = m.succ := by
        intro m
        show m + ℕ.succ ℕ.zero = m.succ
        rw [plus_succ, plus_zero]
      rw [e n]
      rw [e n.succ]
      rw [times_succ n.succ n.succ, times_succ n.succ n]
      have h2 : ∀ x : ℕ, 2 * x = x + x := by
        intro x
        rw [times_comm 2 x]
        show x * ℕ.succ 1 = x + x
        rw [times_succ, times_one]
      rw [h2]
      rw [plus_assoc]
      
