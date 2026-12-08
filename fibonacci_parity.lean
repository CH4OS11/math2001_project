import natural_numbers
import two_step_induction
import remainders_by_3
import odd_iff_not_even
import even_plus_odd_is_odd
import odd_plus_even_is_odd
import odd_plus_odd_is_even
import fibonacci

local notation "F" => Fibonacci

example ( n : ℕ )
: ( n % 3 ) = 0 ↔ is_even ( Fibonacci n )
:= by
  sorry


/- Had to be added to perform the logic necessary in proof because of absence of omega.
   Solved by basic algebra and is logically simple to comprehend -/
private theorem succ_mod_3 (n : ℕ) :
  (n % 3 = 2 → n.succ % 3 = 0) ∧
  (n % 3 = 0 → n.succ % 3 = 1) ∧ -- for example: n%3 = 0 equal to n = 3x, so n+1 = 3x + 1, or (n+1)%3 = 1
  (n % 3 = 1 → n.succ % 3 = 2)  := by
  sorry

private theorem fibonacci_parity_lemma (n:ℕ)
: (n%3 = 0) ∧ (F n %2 = 0) ∧ (F n.succ %2 = 1) ∨
  (n%3 = 1) ∧ (F n %2 = 1) ∧ (F n.succ %2 = 1) ∨
  (n%3 = 2) ∧ (F n %2 = 1) ∧ (F n.succ %2 = 0)
:= by
  induction n -- solve by induction on n
  case zero =>
    left -- goal is 3 OR statements, so it is sufficient to prove just one, the leftmost statements
    exact ⟨rfl, rfl, rfl⟩ -- true by algebra so just apply rfl to each part of the 3-part AND statment
  case succ n ih =>
    /- Split into cases on ih so we can use the different statements within the ih to prove
       a given statement of the goal. Remember we only need to solve one statement in the goal
       beause it is 3 ORs, so we can pick which one to solve given our selected ih statement case -/
    rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    case inl => -- First statement in ih corresponding to goal statement middle
      right; left -- selecting middle goal statment
      /- Claude helped me get this proof onto LEAN. I was lost. I will explain each line regardless
         My written proof went something like this:
         - By def of modulo: n = 3x so n+1 = 3x+1 or n+1%3 = 1
         - We have Fn is even by ih left
         - By def of F, Fn.succ.succ = Fn + Fn.succ
           we know Fn.succ is odd by ih left and that Fn is even
           so odd + even = odd. Thus Fn.succ.succ must be odd
        Satisfying the given case. -/

      /- Refine lets us give the shape of a proof statement, then just fill in the gaps we are missing.
         We use h3, which we already have, in the final statement so it is explicitly
         stated in the refine. The ?_ means we must prove that still in the statement -/
      refine ⟨?_, h3, ?_⟩
      · -- The first ?_, Goal: n.succ%3 = 1
        exact (succ_mod_3 n).2.1 h1 /- handled by a private theorem I added.
        Look at theroem for more details on logic. Accomplishes first line of my written proof -/
      · -- The second ?_, Goal: Fn.succ.succ % 2 = 1
        have h : Fibonacci n.succ.succ = Fibonacci n + Fibonacci n.succ := rfl -- def of F
        rw [h] -- rewrite goal to be useful. possible from previous line
        /- This show statement replaces the goal with a similar statement that is
           in terms of parity rather than modulos.
           This is necessary to use the even_plus_odd_is_odd imported theorem. -/
        show is_odd (Fibonacci n + Fibonacci n.succ)
        /- This exact statment passes necessary arguments to the theroem to prove the goal.
           The _ _ is context inferred arguments. In this case its that Fn is even and Fn.succ is odd. -/
        exact even_plus_odd_is_odd _ _ ⟨h2, h3⟩
    case inr.inl => -- Second in ih corresponding to goal statement right
      right; right -- selecting right goal statement
      /- My written proof looks as follows:
         - by def of modulo: n = 3x + 1 so n+1 = 3x + 2 or n+1%3 = 2
         - We have Fn odd by ih middle
         - By def of F, Fn.succ.succ = Fn + Fn.succ
           we know Fn.succ odd and Fn odd so odd + odd = even
           Thus Fn.succ.succ is even. Proving this case.

           The lean and general logic here is almost identical to the
           previous case and is also similar for the successive one so I wont write
           extensive comments explaining the same thing. -/
      refine ⟨?_, h3, ?_⟩
      · -- Goal: n.succ%3 = 2
        exact (succ_mod_3 n).2.2 h1
      · -- Goal: Fn.succ.succ%2 = 0
        have h : Fibonacci n.succ.succ = Fibonacci n + Fibonacci n.succ := rfl
        rw [h]
        show is_even (Fibonacci n + Fibonacci n.succ)
        exact odd_plus_odd_is_even _ _ ⟨h2, h3⟩
    case inr.inr => -- Third in ih corresponding to goal statement left
      left -- selecting left goal statement
      /- My written proof looks something like this:
         - by def of modulo: n = 3x + 2 so n+1 = 3x + 3 or n+1 = 3(x+1) or n+1%3 = 0
         - we have Fn odd by ih right
         - By definition of F, Fn.succ.succ = Fn + Fn.succ
           which we know Fn is odd and Fn.succ is even by ih right
           so odd + even = odd. Thus Fn.succ.succ is odd. Proving this case. -/
      refine ⟨?_, h3, ?_⟩
      · -- Goal: n.succ%3 = 0
        exact (succ_mod_3 n).1 h1
      · -- Goal: Fn.succ.succ%2 = 1
        have h : Fibonacci n.succ.succ = Fibonacci n + Fibonacci n.succ := rfl
        rw [h]
        show is_odd (Fibonacci n + Fibonacci n.succ)
        exact odd_plus_even_is_odd _ _ ⟨h2, h3⟩


theorem fibonacci_parity (n:ℕ)
: ( n % 3 = 0 ) ↔ ( ( Fibonacci n ) % 2 = 0 )
:= by
  /- We will be using two step induction for this proof
  because the fibonacci numbers are defined by recursion
  using the previous two steps -/
  induction n using ℕ.two_step_induction
  -- Need to prove 0 % 3 = 0 ↔ F 0 % 2 = 0
  case h0 =>
    /- To prove iff statement we split it up into the two
    implication directions -/
    apply Iff.intro
    case mp =>
      intro h
      decide -- proof of F 0 % 2 = 0 is trivial so used decide
    case mpr =>
      intro h
      decide -- again trivial proof
  case h1 =>
    -- Here, both sides of the implication are false
    apply Iff.intro
    case mp =>
      -- Introducing false statment 1 % 3 = 0 and calling contradiction
      intro h
      exfalso
      contradiction
    case mpr =>
      -- Again F 1 % 2 = 0 is false so used contradiction here
      intro h
      exfalso
      contradiction
  case step n ih1 ih2 =>
    -- Definition of fib sequence, useful in later proving
    have fib : F n.succ.succ = F n + F n.succ := rfl
    /- Calls the fibonacci parity lemma and splits it into 3 cases.
    Splits each and statement for each case into h1, h2, h3 to be used in later proving -/
    rcases fibonacci_parity_lemma n with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    case inl =>
      -- Both sides of the implications are false, need to prove a contradiction
      apply Iff.intro
      case mp =>
        intro h
        exfalso
        -- Here need to disprove n.succ.succ % 3 = 0
        -- Proof of n.succ % 3 = 1 by the succ_mod_3 lemma
        have h4 : n.succ % 3 = 1 := by
          exact (succ_mod_3 n).2.1 h1
        -- Proof of n.succ.succ % 3 = 2 again by the succ_mod_3 lemma
        have nh : n.succ.succ % 3 = 2 := by
          exact (succ_mod_3 n.succ).2.2 h4
        -- We have h and nh contradicting themselves, we place h in nh to get 0=2
        rw [h] at nh
        contradiction
      case mpr =>
        intro h
        exfalso
        -- Here need to disprove F n.succ.succ % 2 = 0
        -- Rewrites with fibonacci recursive def
        rw[fib] at h
        /- Since F n is even and F n.succ is odd, we get (F n + F n.succ) % 2 = 1
        by the even_plus_odd_is_odd lemma -/
        have nh : (F n + F n.succ) % 2 = 1 := by
          exact even_plus_odd_is_odd (F n) (F n.succ) ⟨h2, h3⟩
        -- h and nh contradict each other, so places them inside each other to get 0=1 contradiction
        rw [h] at nh
        contradiction
    case inr.inl =>
      -- Both sides of the implications are true so we prove each of them
      apply Iff.intro
      case mp =>
        intro h
        -- Proves F n.succ.succ is even because F n is odd and F n.succ is odd by odd_plus_odd_is_even
        exact odd_plus_odd_is_even (F n) (F n.succ) ⟨h2, h3⟩
      case mpr =>
        intro h
        -- Proves n.succ % 3 = 2 from the succ_mod_3 lemma
        have h4 : n.succ % 3 = 2 := by
          exact (succ_mod_3 n).2.2 h1
        -- Proves n.succ.succ % 3 = 0 again by succ_mod_3 and exacts it
        exact (succ_mod_3 n.succ).1 h4
    case inr.inr =>
      -- Both sides of the implications are false, need to prove a contradiction
      apply Iff.intro
      case mp =>
        intro h
        exfalso
        -- Here need to disprove n.succ.succ % 3 = 0
        -- Proof of n.succ % 3 = 0 by the succ_mod_3 lemma
        have h4 : n.succ % 3 = 0 := by
          exact (succ_mod_3 n).1 h1
        -- Proof of n.succ.succ % 3 = 1 again by the succ_mod_3 lemma
        have nh : n.succ.succ % 3 = 1 := by
          exact (succ_mod_3 n.succ).2.1 h4
        -- We have h and nh contradicting themselves, we place h in nh to get 0=1
        rw [h] at nh
        contradiction
      case mpr =>
        intro h
        exfalso
        -- Here need to disprove F n.succ.succ % 2 = 0
        -- Proves F n.succ.succ % 2 = 1 from odd plus even is odd
        have nh : F n.succ.succ % 2 = 1 := by
          exact odd_plus_even_is_odd (F n) (F n.succ) ⟨h2, h3⟩
        -- We have h and nh contradicting, rewrites to combine them and finds the contradiction 0=1
        rw [h] at nh
        contradiction

private theorem fibonacci_parity_lemma2 (n : ℕ)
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

theorem fibonacci_parity2 (n : ℕ)
    : (n % 3 = 0) ↔ (Fibonacci n % 2 = 0) := by
  have h := fibonacci_parity_lemma2 n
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
  exact fibonacci_parity2 n

example (n : ℕ) :
    (n % 3) = 0 ↔ is_even (Fibonacci n) := by
  simpa [is_even] using fibonacci_parity n
  
