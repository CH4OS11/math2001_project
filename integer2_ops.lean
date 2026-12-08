import integer2_plus
import integer2_neg
import integer2_minus
import integer2_times


instance : Add ℤ where
  add := ℤ.plus

instance : Mul ℤ where
  mul := ℤ.times
