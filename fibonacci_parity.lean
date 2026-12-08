import natural_numbers
import two_step_induction
import remainders_by_3
import odd_iff_not_even
import even_plus_odd_is_odd
import odd_plus_even_is_odd
import odd_plus_odd_is_even
import fibonacci

local notation "F" => Fibonacci

private theorem fibonacci_parity_lemma (n : ℕ)
    : (n % 3 = 0 ∧ is_even (F n) ∧ is_odd (F n.succ)) ∨
      (n % 3 = 1 ∧ is_odd (F n) ∧ is_odd (F n.succ)) ∨
      (n % 3 = 2 ∧ is_odd (F n) ∧ is_even (F n.succ)) := by
  induction n using ℕ.two_step_induction with
  | h0 =>
      left
      refine ⟨by decide, ?_, ?_⟩
      · simpa [is_even] using (show F 0 % 2 = 0 from by decide)
      · simpa [is_odd] using
          (show F (ℕ.succ 0) % 2 = 1 from by decide)
  | h1 =>
      right
      left
      refine ⟨by decide, ?_, ?_⟩
      · simpa [is_odd] using (show F 1 % 2 = 1 from by decide)
      · simpa [is_odd] using
          (show F (ℕ.succ 1) % 2 = 1 from by decide)
  | step n ih0 ih1 =>
      rcases ih0 with ⟨r0, e0, o1⟩ | ⟨r0, o0, o1⟩ | ⟨r0, o0, e1⟩
      · have r1 : n.succ % 3 = 1 := by
          change (if (n % 3).succ = 3 then 0 else (n % 3).succ) = 1
          rw [r0]
          decide
        rcases ih1 with ⟨s0, e1', o2'⟩ | ⟨s1, o1', o2⟩ | ⟨s2, o1'', e2'⟩
        · have bad : (1 : ℕ) = 0 := r1.symm.trans s0
          cases bad
        · have r2 : n.succ.succ % 3 = 2 := by
            change (if (n.succ % 3).succ = 3 then 0 else (n.succ % 3).succ) = 2
            rw [s1]
            decide
          have e3 : is_even (F n.succ.succ.succ) := by
            simpa [Fibonacci] using
              (odd_plus_odd_is_even (F n.succ) (F n.succ.succ) ⟨o1, o2⟩)
          exact Or.inr (Or.inr ⟨r2, o2, e3⟩)
        · have bad : (1 : ℕ) = 2 := r1.symm.trans s2
          cases bad

      · have r1 : n.succ % 3 = 2 := by
          change (if (n % 3).succ = 3 then 0 else (n % 3).succ) = 2
          rw [r0]
          decide
        rcases ih1 with ⟨s0, e1', o2'⟩ | ⟨s1, o1', o2'⟩ | ⟨s2, o1', e2⟩
        · have bad : (2 : ℕ) = 0 := r1.symm.trans s0
          cases bad
        · have bad : (2 : ℕ) = 1 := r1.symm.trans s1
          cases bad
        · have r2 : n.succ.succ % 3 = 0 := by
            change (if (n.succ % 3).succ = 3 then 0 else (n.succ % 3).succ) = 0
            rw [s2]
            decide
          have e2' : is_even (F n.succ.succ) := by
            simpa [Fibonacci] using
              (odd_plus_odd_is_even (F n) (F n.succ) ⟨o0, o1⟩)
          have o3 : is_odd (F n.succ.succ.succ) := by
            simpa [Fibonacci] using
              (odd_plus_even_is_odd (F n.succ) (F n.succ.succ) ⟨o1', e2'⟩)
          exact Or.inl ⟨r2, e2', o3⟩

      · have r1 : n.succ % 3 = 0 := by
          change (if (n % 3).succ = 3 then 0 else (n % 3).succ) = 0
          rw [r0]
          decide
        rcases ih1 with ⟨s0, e1', o2⟩ | ⟨s1, o1', o2'⟩ | ⟨s2, o1'', e2'⟩
        · have r2 : n.succ.succ % 3 = 1 := by
            change (if (n.succ % 3).succ = 3 then 0 else (n.succ % 3).succ) = 1
            rw [s0]
            decide
          have o3 : is_odd (F n.succ.succ.succ) := by
            simpa [Fibonacci] using
              (even_plus_odd_is_odd (F n.succ) (F n.succ.succ) ⟨e1', o2⟩)
          exact Or.inr (Or.inl ⟨r2, o2, o3⟩)
        · have bad : (0 : ℕ) = 1 := r1.symm.trans s1
          cases bad
        · have bad : (0 : ℕ) = 2 := r1.symm.trans s2
          cases bad

theorem fibonacci_parity (n : ℕ)
    : (n % 3 = 0) ↔ (Fibonacci n % 2 = 0) := by
  have h := fibonacci_parity_lemma n
  constructor
  · intro hn
    rcases h with ⟨r0, e0, _⟩ | ⟨r1, o0, _⟩ | ⟨r2, o0, _⟩
    · simpa [is_even] using e0
    · have bad : (0 : ℕ) = 1 := hn.symm.trans r1
      cases bad
    · have bad : (0 : ℕ) = 2 := hn.symm.trans r2
      cases bad
  · intro hF
    rcases h with ⟨r0, _, _⟩ | ⟨r1, o0, _⟩ | ⟨r2, o0, _⟩
    · exact r0
    · have oddRemainder : F n % 2 = 1 := by
        simpa [is_odd] using o0
      have bad : (0 : ℕ) = 1 := hF.symm.trans oddRemainder
      cases bad
    · have oddRemainder : F n % 2 = 1 := by
        simpa [is_odd] using o0
      have bad : (0 : ℕ) = 1 := hF.symm.trans oddRemainder
      cases bad

example (n : ℕ) :
    (n % 3 = 0) ↔ (Fibonacci n % 2 = 0) := by
  exact fibonacci_parity n

example (n : ℕ) :
    (n % 3) = 0 ↔ is_even (Fibonacci n) := by
  simpa [is_even] using fibonacci_parity n
  