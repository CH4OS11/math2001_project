import natural_numbers

def integer_relation ( x : ℕ × ℕ ) ( y : ℕ × ℕ ) : Prop := 
  ∃ ( n : ℕ ), x.1 + y.2 + n = x.2 + y.1 + n

