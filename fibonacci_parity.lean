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
  sorry

example (n:ℕ)
: ( n % 3 = 0 ) ↔ ( ( Fibonacci n ) % 2 = 0 )
:= by
  sorry
