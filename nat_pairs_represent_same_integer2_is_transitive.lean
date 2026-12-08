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
  


theorem nat_pairs_represent_same_integer2_is_transitive2 { x y z : ℕ × ℕ } : R x y → R y z → R x z := by
  unfold R
  intro hxy hyz
  have h : (x.fst + y.snd) + (y.fst + z.snd) = (y.fst + x.snd) + (z.fst + y.snd) := by
    rw [hxy, hyz] -- Wow, this took a while.
    conv => lhs; apply plus_comm
    conv => rhs; apply plus_comm
    conv => rhs; arg 1; apply plus_comm
    conv => lhs; arg 2; apply plus_comm -- rfl

  -- This is for the left hand side. We're going to set it up for using plus_cancel_right.
  conv at h => -- There's gonna be a lot of this, I couldn't figure out how to do it faster.
    lhs
    arg 1
    apply plus_comm
  conv at h =>
    lhs
    arg 2
    apply plus_comm
  conv at h =>
    lhs
    apply plus_assoc
  conv at h =>
    lhs
    arg 1
    rw [← plus_assoc]
  conv at h =>
    lhs
    arg 1
    apply plus_comm
  conv at h =>
    lhs
    rw [← plus_assoc]

  -- This is the right hand side. Same goal as before.
  conv at h =>
    rhs
    arg 1
    apply plus_comm
  conv at h =>
    rhs
    arg 2
    apply plus_comm
  conv at h =>
    rhs
    apply plus_assoc
  conv at h =>
    rhs
    arg 1
    rw [← plus_assoc]
  conv at h =>
    rhs
    arg 1
    apply plus_comm
  conv at h =>
    rhs
    rw [← plus_assoc]
  -- All the same commands until now.
  conv at h =>
    rhs
    apply plus_comm
  conv at h =>
    rhs
    arg 2
    apply plus_comm
  conv at h =>
    lhs
    arg 2
    apply plus_comm
  conv at h =>
    rhs
    arg 2
    apply plus_comm
  -- Wahoo! We can now plus_cancel.
  have h := plus_cancel_right (y.fst + y.snd) h
  exact h -- Yipppee!
