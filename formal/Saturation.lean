import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.Subadditive
import Mathlib.Algebra.Order.Floor.Ring

/- Statement only. The two summation indices are independent uniform words.
   No import of a proof, process, or recursive algorithm. -/
namespace Saturation
open Filter Topology
noncomputable section
set_option autoImplicit false

def longest {q : ℕ} (x y : List (Fin q)) : ℕ :=
  sSup {m : ℕ | ∃ w : List (Fin q), w.Sublist x ∧ w.Sublist y ∧ w.length = m}

def expected (q n m : ℕ) : ℝ :=
  (∑ x : Fin n → Fin q, ∑ y : Fin m → Fin q,
      (longest (List.ofFn x) (List.ofFn y) : ℝ)) / (q:ℝ)^(n+m)

def normalized (q : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  expected q n ⌊(1-ε)*q*n⌋₊ / n

/-- Bukh and Dong, arXiv:2009.05869v2, p. 2, with a formula for each coefficient.
    The length limit precedes the right-hand deficit limit at each fixed q. -/
def Claim : Prop :=
  ∃ (G : ℕ → ℝ → ℝ) (c : ℕ → ℝ),
    (∀ q : ℕ, 2 ≤ q →
      (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (normalized q ε) atTop (𝓝 (G q ε))) ∧
      Tendsto (fun ε : ℝ => (1 - G q ε) / ε^2) (𝓝[>] 0) (𝓝 (c q)) ∧
      c q = ((q:ℝ)+1)/(4*((q:ℝ)-1))) ∧
    Tendsto c atTop (𝓝 (1/4))

end
end Saturation
