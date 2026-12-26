import Draws

namespace Words
open Finset BigOperators Filter
noncomputable section
set_option autoImplicit false
variable {α : Type}

def Common (x y : List α) : Set ℕ :=
  {k | ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = k}

def LCS (x y : List α) := sSup (Common x y)

theorem common_bdd (x y : List α) : BddAbove (Common x y) := by
  refine ⟨y.length,?_⟩
  rintro _ ⟨z,_,h,rfl⟩
  exact h.length_le

theorem lcs_witness (x y : List α) : LCS x y ∈ Common x y :=
  Nat.sSup_mem (s := Common x y) ⟨0, [], by simp, by simp, rfl⟩ (common_bdd x y)

theorem lcs_le (x y : List α) : LCS x y ≤ y.length := by
  obtain ⟨u,_,h,e⟩ := lcs_witness x y
  rw [← e]
  exact h.length_le

theorem lcs_mono {x z : List α} (h : x.Sublist z) (y : List α) :
    LCS x y ≤ LCS z y := by
  obtain ⟨s,u,v,len⟩ := lcs_witness x y
  exact le_csSup (common_bdd z y) ⟨s,u.trans h,v,len⟩

theorem lcs_append (x y u v : List α) : LCS x y + LCS u v ≤ LCS (x++u) (y++v) := by
  obtain ⟨s,a,b,e⟩ := lcs_witness x y
  obtain ⟨t,c,d,g⟩ := lcs_witness u v
  exact le_csSup (common_bdd _ _) ⟨s++t,a.append c,b.append d,by rw [List.length_append,e,g]⟩

def loss (x y : List α) : ℝ := y.length - (LCS x y : ℝ)

theorem loss_nn (x y : List α) : 0 ≤ loss x y :=
  sub_nonneg.mpr (Nat.cast_le.mpr (lcs_le x y))

theorem loss_append (x y u v : List α) :
    loss (x++u) (y++v) ≤ loss x y + loss u v := by
  have h : (LCS x y : ℝ) + LCS u v ≤ LCS (x++u) (y++v) := by exact_mod_cast lcs_append x y u v
  simp only [loss, List.length_append, Nat.cast_add]
  linarith

theorem loss_extend (x y u : List α) : loss (x++u) y ≤ loss x y :=
  sub_le_sub_left (Nat.cast_le.mpr (lcs_mono (List.sublist_append_left x u) y)) _

namespace BD

def len (r : ℝ) (n : ℕ) := ⌊r*n⌋₊
def omitted (q : ℕ) (r : ℝ) (n : ℕ) := E (q:=q) loss (len r n) n
def score (q : ℕ) (r : ℝ) (n : ℕ) :=
  E (q:=q) (fun x y => ↑(LCS x y)) (len r n) n / n

theorem len_super {r : ℝ} (hr : 0 ≤ r) (m n : ℕ) :
    len r m + len r n ≤ len r (m+n) := by
  unfold len
  have hm := mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) m)
  have hn := mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) n)
  rw [Nat.cast_add, mul_add, Nat.le_floor_iff (add_nonneg hm hn), Nat.cast_add]
  exact add_le_add (Nat.floor_le hm) (Nat.floor_le hn)

variable (q : ℕ) [NeZero q] (r : ℝ)
theorem loss_subadd (hr : 0 ≤ r) : Subadditive (omitted q r) := by
  intro m n
  exact (E_antitone_left (q:=q) loss (len_super hr m n) _ loss_extend).trans
    (E_subadd loss _ _ _ _ loss_append)

omit [NeZero q] in
theorem loss_lower : BddBelow (Set.range fun n => omitted q r n / (n:ℝ)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (E_nonneg loss _ _ fun x y _ _ => loss_nn x y) (Nat.cast_nonneg n)

theorem complement {n : ℕ} (hn : 0<n) :
    score q r n = 1 - omitted q r n / n := by
  have h : E (q:=q) (fun x y => ↑(LCS x y)) (len r n) n + omitted q r n = n := by
    unfold omitted E
    rw [← expect_add_distrib]
    convert (Fintype.expect_const (ι:=Pair q (len r n) n) (n:ℝ)) using 1
    exact Finset.expect_congr rfl fun z _ => by simp [loss]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold score
  rw [eq_sub_iff_add_eq, ← add_div, h, div_self hn']

def gamma (q : ℕ) (r : ℝ) : ℝ :=
  1 - sInf ((fun n : ℕ => omitted q r n / (n : ℝ)) '' Set.Ici 1)

theorem point (hr : 0 ≤ r) : Tendsto (score q r) atTop (nhds (gamma q r)) := by
  have cv := (loss_subadd q r hr).tendsto_lim (loss_lower q r)
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub cv
  have e : (1:ℝ) - (loss_subadd q r hr).lim = gamma q r := by
    unfold gamma Subadditive.lim
    rfl
  rw [← e]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (complement q r hn).symm

end BD
end
end Words
