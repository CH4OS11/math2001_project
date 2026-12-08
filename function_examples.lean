import natural_numbers
import functions
import plus_comm
import succ_inj

private def f : ℕ × ℕ → ℕ
| ⟨ a, b ⟩ => a + b

-- Question 1: f is not injective
example : ¬ injective f := by
  intro h
  have h1 : f ⟨(0 : ℕ), 1⟩ = f ⟨1, 0⟩ := by
    rfl
  have h2 : (⟨(0 : ℕ), 1⟩ : ℕ × ℕ) = ⟨1, 0⟩ := by
    exact h _ _ h1
  have h3 : (0 : ℕ) = 1 := by
    exact congrArg Prod.fst h2
  cases h3

example : ¬ injective f := by
  intro h
  have heq : f (1, 2) = f (2, 1) := by
    change 1 + 2 = 2 + 1
    rw [plus_comm]
  have hpair := h (1, 2) (2, 1) heq
  cases hpair


-- Question 2: f is surjective
example : surjective f := by
  unfold surjective
  intro n
  apply Exists.intro (⟨0, n⟩ : ℕ × ℕ)
  rfl

example : surjective f := by
  intro n
  apply Exists.intro (n, 0)
  rw [f]
  exact plus_zero n


private def g : ℕ → ℕ 
| a => 1 + a

-- Question 3: g is injective
example : injective g := by
  unfold injective
  intro a b h
  have h1 : a.succ = b.succ := by
    exact h
  exact succ_inj h1


example : injective g := by
  intro a b h
  change a.succ = b.succ at h
  apply succ_inj
  exact h
