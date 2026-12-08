import plus_assoc
import plus_comm

instance : Std.Associative (α := ℕ) ( · + · ) where
  assoc a b c := (plus_assoc a b c).symm

instance : Std.Commutative (α := ℕ) ( · + · ) where
  comm := plus_comm
