import natural_numbers

def nat_pairs_represent_same_integer ( x : ℕ × ℕ ) ( y : ℕ × ℕ ) : Prop := 
  ∃ ( n : ℕ ), x.1 + y.2 + n = x.2 + y.1 + n

