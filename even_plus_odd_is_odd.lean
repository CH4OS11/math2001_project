import even_plus_is_same_parity

theorem even_plus_odd_is_odd (m n : ℕ)
: is_even m ∧ is_odd n → is_odd (m + n)
:= by
  intro h
  unfold is_even at h
  unfold is_odd at h
  have hm := h.left
  have hn := h.right
  unfold is_odd
  rewrite [even_plus_is_same_parity]
  case a =>
    unfold is_even
    exact hm
  exact hn
