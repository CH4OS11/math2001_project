import odd_plus_is_opposite_parity

theorem odd_plus_odd_is_even (m n : ℕ)
: is_odd m ∧ is_odd n → is_even (m + n)
:= by
  rintro⟨hm, hn⟩
  unfold is_even is_odd at *
  rw [odd_plus_is_opposite_parity m n hm]
  unfold remainder
  rw [hn]
  dsimp
  rfl
