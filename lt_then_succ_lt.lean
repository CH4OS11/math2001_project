import le_then_succ_le
import succ_inj

theorem lt_then_succ_lt {m n : ℕ}
: m < n → m.succ < n.succ := by
  intro h
  apply And.intro
  · apply le_then_succ_le
    exact And.left h
  · intro heq
    apply And.right h
    exact succ_inj heq
