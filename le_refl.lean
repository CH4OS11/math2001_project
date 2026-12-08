import natural_numbers
import zero_plus

theorem le_refl ( n : ℕ ) : n ≤ n := by
  unfold le
  apply Exists.intro 0
  exact zero_plus n


theorem le_refl2 ( n : ℕ ) : n ≤ n := by
  unfold le
  /- Unfolding le means we only have to show one example
    with existential -/
  apply Exists.intro (ℕ.zero)
  rewrite [zero_plus]
  rfl
