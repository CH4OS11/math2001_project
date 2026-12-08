import natural_numbers

theorem lt_is_le {m n : ℕ} : (m < n) → (m ≤ n) := by
  intro h
  obtain ⟨a, ha⟩ := h
  exact a
  
