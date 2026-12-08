import natural_numbers
import functions
import plus_comm
import succ_inj


private def f : ℕ × ℕ → ℕ
| ⟨ a, b ⟩ => a + b


example (a b: ℕ) (hab : a ≠ b) : ¬ injective f := by
  unfold injective
  intro h
  have h1: f (a, b)=f (b, a):=by
    unfold f
    apply plus_comm
  have h2: (a, b) = (b, a) := by
    apply h
    exact h1
  have h3: a = b:= by
    cases h2
    rfl
  apply hab
  exact h3


example : ¬ injective f := by
  unfold injective
  intro h
  have h1 : (0,1) = (1,0) :=  h  (0,1) (1,0) rfl
  injection h1 with h2 h3
  contradiction
