import functions

theorem first_inj_if_comp_inj {S T U : Type} (f : S → T) (g : T → U)
: injective (g ∘ f) → injective f
:= by
  intro h a b hab
  apply h
  show g (f a) = g (f b)
  rw [hab]




theorem first_inj_if_comp_inj2 {S T U : Type} (f : S → T) (g : T → U)
: injective (g ∘ f) → injective f
:= by
  unfold injective
  intro h
  intro a b hab
  apply h
  show g (f a) = g (f b)
  rewrite [hab]
  rfl


theorem first_inj_if_comp_inj3 {S T U : Type} (f : S → T) (g : T → U)
: injective (g ∘ f) → injective f
:= by
  unfold injective
  intro h x y hxy
  apply h
  unfold compose
  rewrite [hxy]
  rfl
