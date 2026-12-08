import nat_pairs_represent_same_integer2
import plus_zero
import plus_comm

open _root_ renaming nat_pairs_represent_same_integer2 → R

theorem nat_pairs_represent_same_integer2_is_reflexive ( x : ℕ × ℕ ) : R x x := by
  unfold R
  apply plus_comm

theorem nat_pairs_represent_same_integer2_is_reflexive2 ( x : ℕ × ℕ ) : R x x := by
  unfold nat_pairs_represent_same_integer2
  exact plus_comm x.fst x.snd

theorem nat_pairs_represent_same_integer2_is_reflexive3 ( x : ℕ × ℕ ) : R x x := by
  unfold R
  rewrite [plus_comm]
  rfl
