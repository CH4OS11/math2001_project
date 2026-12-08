import plus_cancel_right
import plus_comm

theorem plus_cancel_left (m n k : ℕ)
: k + m = k + n → m = n := by
  intro h
  rewrite[plus_comm k m , plus_comm k n] at h
  exact plus_cancel_right k h
  
