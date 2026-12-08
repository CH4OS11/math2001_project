import natural_numbers
import plus_zero

theorem zero_le ( n : ℕ ) 
: 0 ≤ n
:= by
  unfold le
  apply Exists.intro n
  exact plus_zero n
