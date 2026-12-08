import natural_numbers
import nat_pairs_represent_same_integer
import plus

open _root_ renaming nat_pairs_represent_same_integer → R

theorem nat_pairs_represent_same_integer_is_transitive { x y z : ℕ × ℕ } : R x y → R y z → R x z := by
  sorry
