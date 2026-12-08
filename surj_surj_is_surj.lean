import functions

theorem surj_surj_is_surj { S T U : Type } { f : S → T } { g : T → U }
( hf : surjective f ) ( hg : surjective g )
: surjective ( g ∘ f ) := by
 intro z
 obtain ⟨y, hy⟩ := hg z
 obtain ⟨x, hx⟩ := hf y
 exists x
 change g (f x) = z
 rw[hx, hy]
 
