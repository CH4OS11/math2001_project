import integers
import plus

open _root_ renaming nat_pairs_represent_same_integer → R

private def swap ( x : ℕ × ℕ ) : ℕ × ℕ := ⟨ x.2, x.1 ⟩

private theorem well_defined { x y : ℕ × ℕ }
: R x y → R ( swap x ) ( swap y ) := by
  intro h
  unfold nat_pairs_represent_same_integer at h ⊢
  obtain ⟨n, hn⟩ := h
  exists n
  exact hn.symm

private example { x y : ℕ × ℕ }
: R x y → R ( swap x ) ( swap y ) := by
  intro h
  unfold R at h
  unfold R
  unfold swap
  obtain ⟨ n, hn ⟩ := h
  exists n
  exact hn.symm


private def f ( x : ℕ × ℕ ) : ℤ := Quotient.mk integer_setoid ( swap x )
private theorem c ( x y : ℕ × ℕ ) : R x y → f x = f y := by
  intro h
  unfold f
  apply Quotient.sound
  exact well_defined h

def ℤ.neg : ℤ → ℤ :=
  Quotient.lift f c


