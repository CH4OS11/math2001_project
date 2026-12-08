import integers2
import plus

open _root_ renaming nat_pairs_represent_same_integer2 → R

def pair_plus ( x y : ℕ × ℕ ) : ℕ × ℕ := ⟨ x.1 + y.1, x.2 + y.2 ⟩

private theorem well_defined { x1 y1 : ℕ × ℕ } { x2 y2 : ℕ × ℕ }
: R x1 x2 → R y1 y2 → R ( pair_plus x1 y1 ) ( pair_plus x2 y2 ) := by
  intro hx hy
  unfold nat_pairs_represent_same_integer2 at hx hy
  unfold nat_pairs_represent_same_integer2
  unfold pair_plus
  have h1 : x1.1 + y1.1 + (x2.2 + y2.2) =(x1.1 + x2.2)+ (y1.1 + y2.2) := by ac_rfl
  have h2 : x1.2 + y1.2 + (x2.1 + y2.1) = (x1.2 + x2.1) + (y1.2 + y2.1) := by ac_rfl
  rewrite [h1, h2]
  rewrite [hx, hy]
  rfl

private def f ( x y : ℕ × ℕ ) : ℤ := Quotient.mk integer2_setoid ( pair_plus x y )
private theorem c ( x1 y1 x2 y2 : ℕ × ℕ ) : R x1 x2 → R y1 y2 → f x1 y1 = f x2 y2 := by
  intro hx hy
  unfold f
  apply Quotient.sound
  exact well_defined hx hy

def ℤ.plus : ℤ → ℤ → ℤ :=
  Quotient.lift₂ f c
