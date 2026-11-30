import natural_numbers
import zero_plus

theorem le_refl ( n : ℕ ) : n ≤ n := by
  exists 0
  exact zero_plus
  
