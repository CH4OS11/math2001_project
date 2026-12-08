import natural_numbers
import nat_pairs_represent_same_integer
import plus

open _root_ renaming nat_pairs_represent_same_integer → R

theorem nat_pairs_represent_same_integer_is_transitive { x y z : ℕ × ℕ } : R x y → R y z → R x z := by
  intro h1 h2
  unfold nat_pairs_represent_same_integer at h1 h2 ⊢
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exists ((y.1 + y.2) + (n + m))
  have e1 : x.1 + z.2 + ((y.1 + y.2) + (n + m)) = (x.1 + y.2 + n) + (y.1 + z.2 + m) := by ac_rfl
  have e2 : x.2 + z.1 + ((y.1 + y.2) + (n + m)) = (x.2 + y.1 + n) + (y.2 + z.1 + m) := by ac_rfl
  rw [e1, e2, hn, hm]
