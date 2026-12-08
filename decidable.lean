import natural_numbers
import zero_le
import plus_comm
import zero_not_succ
import le_then_succ_le
import succ_reflects_le
import succ_not_le_zero
import lt_lt_is_lt
import lt_succ
import plus_zero
import lt_then_succ_lt
import succ_reflects_lt



def decide_le : ( a b : ℕ ) → Decidable ( a ≤ b ) 
| 0, b => isTrue ( zero_le b )
| ℕ.succ a, 0 => isFalse ( succ_not_le_zero a )
| ℕ.succ a, ℕ.succ b => match decide_le a b with
  | isTrue h => by
    apply isTrue
    exact le_then_succ_le h
  | isFalse h => by
    apply isFalse
    intro c ; apply h
    exact succ_reflects_le c

instance : DecidableRel le := decide_le

theorem not_lt_zero ( a : ℕ )
: ¬ ( a < 0 ) := by
  induction a using ℕ.rec
  unfold lt
  intro ⟨ _, h ⟩
  contradiction
  case succ a ih =>
    intro h
    apply ih
    exact lt_lt_is_lt ( lt_succ a ) h

theorem zero_lt_succ ( b : ℕ )
: 0 < b.succ := by
  unfold lt
  apply And.intro
  unfold le
  apply Exists.intro b.succ
  rewrite [plus_comm] ; rfl
  exact zero_not_succ b
  


def decide_lt : ( a b : ℕ ) → Decidable ( a < b ) 
| a, 0 => isFalse ( not_lt_zero a )
| 0, ℕ.succ b => isTrue ( zero_lt_succ b )
| ℕ.succ a, ℕ.succ b => match decide_lt a b with
  | isTrue h => by
    apply isTrue
    exact lt_then_succ_lt h
  | isFalse h => by
    apply isFalse
    intro c ; apply h
    exact succ_reflects_lt c

instance : DecidableRel lt := decide_lt
