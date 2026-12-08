import natural_numbers
import nat_pairs_represent_same_integer
import plus_comm

open _root_ renaming nat_pairs_represent_same_integer → R

theorem nat_pairs_represent_same_integer_is_symmetric { x y : ℕ × ℕ } : R x y → R y x := by
  unfold R
  intro h
  obtain ⟨ℕ.zero, hzero⟩ := h -- choose 0 for the hypothesis to get hzero
  exists ℕ.zero -- using zero for goal aswell
  rw [plus_comm y.snd x.fst, plus_comm y.fst x.snd]
  exact hzero.symm -- symmetric goal to hzero


theorem nat_pairs_represent_same_integer_is_symmetric2 { x y : ℕ × ℕ } : R x y → R y x := by
  intro h
  unfold R at h
  unfold R
  obtain ⟨ n, hn ⟩ := h
  exists n
  rw [plus_comm y.1 x.2]
  rw [plus_comm y.2 x.1]
  exact hn.symm
