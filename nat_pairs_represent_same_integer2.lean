import natural_numbers

def nat_pairs_represent_same_integer2 ( x : ℕ × ℕ ) ( y : ℕ × ℕ ) : Prop := 
  x.1 + y.2 = x.2 + y.1

