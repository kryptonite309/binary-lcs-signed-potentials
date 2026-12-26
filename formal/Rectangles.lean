import Layers

/- Symmetry and concatenation transfer an equal-length upper bound to every rectangle. -/
namespace C31
set_option autoImplicit false
open Finset BigOperators Filter Topology
open Words
noncomputable section

def score : Score 2 := fun x y => (LCS x y : ℝ)
theorem score_eq (i j : ℕ) : Words.E score i j = Saturation.expected 2 i j := by
  rw [E_eq]
  rfl
theorem mirrored (i j : ℕ) : Words.E score i j = Words.E score j i := by
  unfold Words.E Words.Pair
  refine Fintype.expect_equiv (Equiv.prodComm _ _) _ _ ?_
  rintro ⟨x,y⟩
  change (LCS (List.ofFn x) (List.ofFn y):ℝ) = (LCS (List.ofFn y) (List.ofFn x):ℝ)
  rw [symm]

theorem join_score (i j : ℕ) :
    2*Words.E score i j ≤ Words.E score (i+j) (i+j) := by
  have h : Words.E score i j + Words.E score j i ≤ Words.E score (i+j) (j+i) := by
    rw [Words.E_split]
    apply le_trans (b := 𝔼 z : Pair 2 i j, 𝔼 t : Pair 2 j i,
      (score (List.ofFn z.1) (List.ofFn z.2)+score (List.ofFn t.1) (List.ofFn t.2)))
    · simp only [Finset.expect_add_distrib,Fintype.expect_const,Words.E,le_refl]
    refine Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun t _ => ?_
    unfold score
    exact_mod_cast lcs_append (List.ofFn z.1) (List.ofFn z.2) (List.ofFn t.1) (List.ofFn t.2)
  rw [two_mul]
  rwa [Nat.add_comm j i,mirrored j i] at h

theorem finite_gamma (n : ℕ) (h : 0<n) :
    Words.E score n n ≤ Words.BD.gamma 2 1 * n := by
  have l : BddBelow ((fun k : ℕ => Words.BD.omitted 2 1 k / (k:ℝ)) '' Set.Ici 1) :=
    (Words.BD.loss_lower 2 1).mono (Set.image_subset_range _ _)
  have h0 : Words.BD.score 2 1 n ≤ Words.BD.gamma 2 1 := by
    rw [Words.BD.complement 2 1 h,Words.BD.gamma]
    exact sub_le_sub_left (csInf_le l (Set.mem_image_of_mem _ (show n ∈ Set.Ici 1 by exact h))) _
  unfold Words.BD.score Words.BD.len at h0
  rw [one_mul,Nat.floor_natCast] at h0
  exact (div_le_iff₀ (by exact_mod_cast h : (0:ℝ)<n)).mp h0

theorem finite_from_limit {r : ℝ}
    (h : ∃ g : ℝ, Tendsto (fun n : ℕ => Saturation.expected 2 n n / n) atTop (𝓝 g) ∧ g < r)
    (i j : ℕ) (hn : 0 < i+j) :
    Saturation.expected 2 i j < r/2*((i:ℝ)+j) := by
  obtain ⟨g,hl,hg⟩ := h
  have hh : Words.BD.gamma 2 1 < r := (tendsto_nhds_unique original hl).trans_lt hg
  have hp : (0:ℝ)<↑(i+j) := by exact_mod_cast hn
  have hs := (join_score i j).trans (finite_gamma _ hn)
  have hs' := hs.trans_lt (mul_lt_mul_of_pos_right hh hp)
  rw [score_eq,Nat.cast_add] at hs'
  linarith
end
end C31
#print axioms C31.finite_from_limit
