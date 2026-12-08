import integers2
import plus
import congrarg2
import times_left_distrib
import plus_assoc
import times_comm

open _root_ renaming integer2_setoid → S
open _root_ renaming nat_pairs_represent_same_integer2 → R

@[local app_unexpander nat_pairs_represent_same_integer2]
private def unexpandR : Lean.PrettyPrinter.Unexpander
  | `($_ $args*) => `($(Lean.mkIdent `R) $args*)
  | _ => throw ()

@[local app_unexpander integer2_setoid]
private def unexpandS : Lean.PrettyPrinter.Unexpander
  | _ => pure (Lean.mkIdent `S)

def pair_times ( x y : ℕ × ℕ ) : ℕ × ℕ := ⟨ x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 ⟩

private theorem pair_times_comm ( x y : ℕ × ℕ ) 
: pair_times x y = pair_times y x := by
  sorry


private theorem well_defined_one_sided ( x : ℕ × ℕ ) { y1 y2 : ℕ × ℕ }
: R y1 y2 → R ( pair_times x y1 ) ( pair_times x y2 ) := by
  sorry



private theorem well_defined { x1 y1 : ℕ × ℕ } { x2 y2 : ℕ × ℕ }
: R x1 x2 → R y1 y2 → R ( pair_times x1 y1 ) ( pair_times x2 y2 ) := by
  sorry









private def f ( x y : ℕ × ℕ ) : ℤ := by
  sorry

private theorem c ( x1 y1 x2 y2 : ℕ × ℕ ) : R x1 x2 → R y1 y2 → f x1 y1 = f x2 y2 := by
  sorry

def ℤ.times : ℤ → ℤ → ℤ := by
  sorry

