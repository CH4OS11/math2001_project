import natural_numbers

open Classical

theorem le_is_lt_or_eq {m n : ℕ} :
    (m ≤ n) → (m < n) ∨ (m = n) := by
  intro h
  by_cases heq : m = n
  · apply Or.inr
    exact heq
  · apply Or.inl
    apply And.intro
    · exact h
    · exact heq
