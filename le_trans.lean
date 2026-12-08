import natural_numbers
import plus_assoc
import plus_comm

theorem le_trans ( m n p : ℕ ) ( h₁ : m ≤ n ) (h₂ : n ≤ p) : m ≤ p := by
  apply Exists.elim h₁
  intro a ha
  apply Exists.elim h₂
  intro b hb
  exists b + a
  rw [← hb]
  rw [← ha]
  rw [plus_assoc]

theorem le_trans2 ( m n p : ℕ ) ( h₁ : m ≤ n ) (h₂ : n ≤ p) : m ≤ p := by
  unfold le at h₁ h₂
  unfold le
  cases h₁ with
  | intro k₁ hk₁ =>
  cases h₂ with
  | intro k₂ hk₂ =>
    apply Exists.intro (k₂ + k₁)
    rewrite [← plus_assoc, hk₁, hk₂]
    rfl


theorem le_trans3 ( m n p : ℕ ) ( h₁ : m ≤ n ) (h₂ : n ≤ p) : m ≤ p := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exists (a + b)
  rw [plus_comm a b]
  rw [← plus_assoc]
  rw [ha, hb]
