import natural_numbers
import functions
import plus_comm
import succ_inj


private def f : ℕ × ℕ → ℕ 
| ⟨ a, b ⟩ => a + b


example : surjective f := by
  unfold surjective
  intro c
  exists (c,0)
  unfold f
  change c+0=c
  exact plus_zero c


example : surjective f := by
  unfold surjective
  intro x
  apply Exists.intro (0,x)
  rfl
