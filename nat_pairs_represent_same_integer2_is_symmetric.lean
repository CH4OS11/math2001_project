import natural_numbers
import nat_pairs_represent_same_integer2
import plus_comm

open _root_ renaming nat_pairs_represent_same_integer2 → R

theorem nat_pairs_represent_same_integer2_is_symmetric { x y : ℕ × ℕ } : R x y → R y x := by
  unfold R
  intro h
  conv => lhs ; apply plus_comm
  conv => rhs ; apply plus_comm
  apply Eq.symm
  exact h


theorem nat_pairs_represent_same_integer2_is_symmetric2 { x y : ℕ × ℕ } : R x y → R y x := by
  intro h
  unfold nat_pairs_represent_same_integer2 at h
  unfold nat_pairs_represent_same_integer2
  rewrite [plus_comm y.1 x.2, plus_comm y.2 x.1]
  exact h.symm
