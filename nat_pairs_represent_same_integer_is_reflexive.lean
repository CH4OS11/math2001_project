import nat_pairs_represent_same_integer
import plus_zero
import plus_comm

open _root_ renaming nat_pairs_represent_same_integer → R

theorem nat_pairs_represent_same_integer_is_reflexive ( x : ℕ × ℕ ) : R x x := by
  unfold nat_pairs_represent_same_integer
  exists 0
  rw [plus_comm x.1 x.2]


theorem nat_pairs_represent_same_integer_is_reflexive2 ( x : ℕ × ℕ ) : R x x := by
  unfold R
  exists 0
  rw [plus_comm x.1 x.2]
