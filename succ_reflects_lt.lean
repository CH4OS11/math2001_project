import succ_reflects_le

theorem succ_reflects_lt {m n : ℕ}
: m.succ < n.succ → m < n := by
  intro h
  apply And.intro
  · apply succ_reflects_le
    exact And.left h
  · intro heq
    apply And.right h
    rw [heq]
