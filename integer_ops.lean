import integer_plus
import integer_neg
import integer_minus
import integer_times


instance : Add ℤ where
  add := ℤ.plus

instance : Mul ℤ where
  mul := ℤ.times
