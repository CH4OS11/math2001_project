import natural_numbers
import functions
import plus_comm
import succ_inj


private def f : ℕ × ℕ → ℕ
| ⟨ a, b ⟩ => a + b


example : ¬ injective f := by
  unfold injective
  intro h
  have h1 : (0,1) = (1,0) :=  h  (0,1) (1,0) rfl
  injection h1 with h2 h3
  contradiction
