import integers2
import plus

open _root_ renaming nat_pairs_represent_same_integer2 → R

private def pair_minus ( x y : ℕ × ℕ ) : ℕ × ℕ := ⟨ x.1 + y.2, x.2 + y.1 ⟩

private theorem well_defined { x1 y1 : ℕ × ℕ } { x2 y2 : ℕ × ℕ }
: R x1 x2 → R y1 y2 → R ( pair_minus x1 y1 ) ( pair_minus x2 y2 ) := by
  sorry


private def f ( x y : ℕ × ℕ ) : ℤ := Quotient.mk integer2_setoid ( pair_minus x y )
private theorem c ( x1 y1 x2 y2 : ℕ × ℕ ) : R x1 x2 → R y1 y2 → f x1 y1 = f x2 y2 := by
  intro hx hy
  unfold f
  apply Quotient.sound
  exact well_defined hx hy

def ℤ.minus : ℤ → ℤ → ℤ :=
  Quotient.lift₂ f c
