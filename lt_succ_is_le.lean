import natural_numbers
import succ_inj

theorem lt_succ_is_le {m n : ℕ} : (m < n.succ) → (m ≤ n) := by
  intro h
  have hle := And.left h
  apply Exists.elim hle
  intro k hk
  cases k with
  | zero =>
    exfalso
    apply And.right h
    exact hk
  | succ j =>
    apply Exists.intro j
    apply succ_inj
    exact hk
