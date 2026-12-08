import natural_numbers
import zero_le


theorem le_or_gt ( m n : ℕ )
: m ≤ n ∨ n < m
:= by
  have ps : ∀ a b : ℕ, a + b.succ = (a + b).succ := by
    intro a b
    induction a with
    | zero => rfl
    | succ a ih =>
      show (a + b.succ).succ = ((a + b).succ).succ
      rw [ih]
  induction m generalizing n with
  | zero =>
    apply Or.inl
    apply zero_le
  | succ j ih =>
    cases n with
    | zero =>
      apply Or.inr
      apply And.intro
      · apply zero_le
      · intro h
        cases h
    | succ i =>
      apply Or.elim (ih i)
      · intro hle
        apply Or.inl
        apply Exists.elim hle
        intro k hk
        apply Exists.intro k
        rw [ps k j, hk]
      · intro hlt
        apply Or.inr
        apply Exists.elim (And.left hlt)
        intro k hk
        apply And.intro
        · apply Exists.intro k
          rw [ps k i, hk]
        · intro h
          injection h with h'
          exact (And.right hlt) h'
