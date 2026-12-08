import natural_numbers
import plus_assoc
import plus_comm

theorem le_trans ( m n p : ℕ ) ( h₁ : m ≤ n ) (h₂ : n ≤ p) : m ≤ p := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exists (a + b)
  rw [plus_comm a b]
  rw [← plus_assoc]
  rw [ha, hb]
