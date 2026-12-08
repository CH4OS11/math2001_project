import natural_numbers
import ne_succ

theorem lt_succ (n : ℕ)
: n < n.succ := by
  unfold lt
  apply And.intro
  case left =>
    unfold le
    apply Exists.intro 1
    rfl
  case right =>
    intro nEns
    cases nEns



example (n : ℕ)
: n < n.succ := by
  unfold lt
  constructor
  · unfold le
    exact Exists.intro 1 rfl
  · exact ne_succ n
