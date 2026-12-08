import natural_numbers
import le_trans

theorem le_le_is_le { m n p : ℕ } ( h1 : m ≤ n ) ( h2 : n ≤ p ) : m ≤ p := by
  exact le_trans m n p h1 h2
