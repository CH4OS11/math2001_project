import natural_numbers
import nat_pairs_represent_same_integer2
import plus
import plus_cancel_right

open _root_ renaming nat_pairs_represent_same_integer2 → R

theorem nat_pairs_represent_same_integer2_is_transitive { x y z : ℕ × ℕ } : R x y → R y z → R x z := by
  sorry
