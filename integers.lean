import natural_numbers
import plus
import plus_comm
import plus_zero
import plus_assoc
import plus_left_comm
import plus_right_comm
import nat_pairs_represent_same_integer
import nat_pairs_represent_same_integer_is_reflexive
import nat_pairs_represent_same_integer_is_symmetric
import nat_pairs_represent_same_integer_is_transitive

open _root_ renaming nat_pairs_represent_same_integer → R



def integer_setoid : Setoid ( ℕ × ℕ ) where
  r := R
  iseqv := ⟨ nat_pairs_represent_same_integer_is_reflexive,
             nat_pairs_represent_same_integer_is_symmetric,
             nat_pairs_represent_same_integer_is_transitive ⟩

private abbrev S := integer_setoid

def ℤ := Quotient S




