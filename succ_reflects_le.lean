import plus_succ
import succ_inj

theorem succ_reflects_le {m n : ℕ} 
: m.succ ≤ n.succ → m ≤ n := by
  intro mslens
  unfold le
  unfold le at mslens
  obtain ⟨k, hk⟩ := mslens
  apply Exists.intro k
  rewrite [plus_succ] at hk
  exact succ_inj hk
