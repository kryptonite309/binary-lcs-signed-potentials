import Rectangles
import J8Final
namespace C31.J8
set_option pp.fullNames true
set_option pp.privateNames true
theorem every_rectangle (i j : ℕ) (h : 0 < i+j) :
    Saturation.expected 2 i j < (3267:ℝ)/8000*((i:ℝ)+j) := by
  convert finite_from_limit equal_binary_upper i j h using 1
  ring
#print axioms every_rectangle
end C31.J8
