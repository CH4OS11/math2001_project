import natural_numbers
import nat_pairs_represent_same_integer2
import plus
import plus_cancel_right

open _root_ renaming nat_pairs_represent_same_integer2 → R

theorem nat_pairs_represent_same_integer2_is_transitive { x y z : ℕ × ℕ } : R x y → R y z → R x z := by
  intro hxy hyz
  unfold nat_pairs_represent_same_integer2 at hxy hyz
  unfold nat_pairs_represent_same_integer2
  apply plus_cancel_right (y.1 + y.2)
  have h1 : (x.1 + z.2) + (y.1 + y.2) = (x.1 + y.2) + (y.1 + z.2) := by ac_rfl
  have h2 : (x.2 + z.1) + (y.1 + y.2) = (x.2 + y.1) + (y.2 + z.1) := by ac_rfl
  rewrite [h1, h2]
  rewrite [hxy, hyz]
  rfl
  