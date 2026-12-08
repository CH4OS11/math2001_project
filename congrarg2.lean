
#print congr
#print congrArg

theorem congrArg₂ { S T : Type } ( f : S → S → T ) { x1 y1 x2 y2 : S } 
( hx : x1 = x2 ) ( hy : y1 = y2 ) 
: f x1 y1 = f x2 y2 
:= by 
  sorry
  
