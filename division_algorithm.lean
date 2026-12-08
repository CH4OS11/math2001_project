import natural_numbers
import plus_zero
import plus_comm

theorem division_algorithm ( m n : ℕ )
: ∃ (q : ℕ), n = q * m + ( n % m ) := by
  induction n
  case zero =>
    apply Exists.intro 0
    rfl
  case succ n ih =>
    cases ih
    rename_i q hq
    change ∃ k : ℕ, n.succ = k * m + (if (n % m).succ = m then 0 else(n%m).succ)
    split
    · rename_i h
      apply Exists.intro
      change n.succ = q.succ * m + ℕ.zero
      rw [plus_zero]
      rw [hq]
      rw [ ← plus_succ]
      rw [h]
      change q * m + m = m + q * m
      rw [plus_comm]
    · apply Exists.intro q
      rw[plus_succ]
      rw[← hq]
