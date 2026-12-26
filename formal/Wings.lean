import Subsequence
import GridCore
import Mathlib.Tactic.FinCases

/- A common subsequence is specified by two actual embeddings.
   The row automaton computes the change in this statistic. -/
namespace C31
open Words
set_option autoImplicit false
noncomputable section
theorem symm (a b : Bits) : LCS a b = LCS b a := by
  have one (x y : Bits) : LCS x y ≤ LCS y x := by
    obtain ⟨s,u,v,len⟩ := lcs_witness x y
    exact le_csSup (common_bdd y x) ⟨s,v,u,len⟩
  exact le_antisymm (one a b) (one b a)
theorem self (x : Bits) : LCS x x = x.length :=
  le_antisymm (lcs_le x x) (le_csSup (common_bdd x x) ⟨x,.refl _,.refl _,rfl⟩)

theorem mono1 (u : Bit) (a b : Bits) : LCS a b ≤ LCS (u::a) b :=
  lcs_mono (List.Sublist.cons u (.refl _)) b

theorem unit (u : Bit) (a b : Bits) : LCS (u::a) b ≤ LCS a b + 1 := by
  obtain ⟨s,h,g,len⟩ := lcs_witness (u::a) b
  rw [← len]
  cases h with
  | cons _ t => exact (le_csSup (common_bdd a b) ⟨_,t,g,rfl⟩ : _ ≤ LCS a b).trans (Nat.le_succ _)
  | cons_cons v t =>
    rw [List.length_cons]
    exact Nat.succ_le_succ (le_csSup (common_bdd a b)
      ⟨_,t,(List.Sublist.cons u (.refl _)).trans g,rfl⟩)

theorem rule (u v : Bit) (a b : Bits) :
    LCS (u::a) (v::b) =
      max (max (LCS a (v::b)) (LCS (u::a) b)) (LCS a b + letter (eqB u v)) := by
  apply le_antisymm
  · obtain ⟨s,h,g,len⟩ := lcs_witness (u::a) (v::b)
    rw [← len]
    cases h with
    | cons _ t =>
      exact le_max_of_le_left (le_max_of_le_left (le_csSup (common_bdd _ _) ⟨_,t,g,rfl⟩))
    | cons_cons x t =>
      cases g with
      | cons _ r =>
        exact le_max_of_le_left (le_max_of_le_right
          (le_csSup (common_bdd _ _) ⟨_,List.Sublist.cons_cons _ t,r,rfl⟩))
      | cons_cons _ r =>
        apply le_max_of_le_right
        simp only [List.length_cons,eqB,decide_true,letter,ite_true]
        exact Nat.succ_le_succ (le_csSup (common_bdd _ _) ⟨_,t,r,rfl⟩)
  · have hb : LCS (u::a) b ≤ LCS (u::a) (v::b) := by
      rw [symm _ b, symm _ (v::b)]
      exact mono1 _ _ _
    refine max_le (max_le (mono1 _ _ _) hb) ?_
    by_cases huv : u=v
    · subst v
      obtain ⟨s,h,g,len⟩ := lcs_witness a b
      exact le_csSup (common_bdd _ _)
        ⟨u::s,.cons_cons u h,.cons_cons u g,by simp [len,letter,eqB]⟩
    · simpa [letter,eqB,huv] using (mono1 u a b).trans hb

def gap (u : Bit) (a b : Bits) : Bool := decide (LCS a b < LCS (u::a) b)
theorem gap_add (u : Bit) (a b : Bits) :
    LCS (u::a) b = LCS a b + letter (gap u a b) := by
  have := unit u a b
  have := mono1 u a b
  simp only [letter,gap,decide_eq_true_eq]
  split <;> omega

theorem gap_rule (u v : Bit) (a b : Bits) :
    gap u a (v::b) = enter u v (gap v b a) (gap u a b) := by
  have hd := gap_add u a b
  have hb := gap_add v b a
  unfold gap at *
  rw [rule]
  simp only [symm (v::b) a, symm b a] at hb ⊢
  by_cases huv : u = v <;> simp [enter,letter,eqB,huv] at * <;>
    split_ifs at * <;> simp [hb,hd]

def wing : ℕ → Bits → Bits → Arm
  | 0, _, _ => []
  | _+1, [], _ => []
  | n+1, x::xs, y => (x,gap x xs y)::wing n xs y

theorem row_correct (u : Bit) (n : ℕ) (a b : Bits) (hb : n ≤ b.length) :
    row u (wing n b a) (gap u a (b.drop n)) =
      (gap u a b,wing n b (u::a)) := by
  induction n generalizing b with
  | zero => simp [row,wing]
  | succ n ih =>
    cases b with
    | nil => simp at hb
    | cons v b =>
      simp only [List.length_cons,Nat.add_le_add_iff_right] at hb
      simp only [List.drop_succ_cons,wing,row,ih b hb,gap_rule u v,gap_rule v u]
      simp [enter,save,eqB,eq_comm]

theorem wing_take (n : ℕ) (a b : Bits) :
    (wing (n+1) a b).take n = wing n a b := by
  induction n generalizing a with
  | zero => simp [wing]
  | succ n ih => cases a <;> simp [wing,ih]

def S (w : ℕ) (a b : Bits) : State :=
  (wing w (a++pad w) (b++pad w), wing w (b++pad w) (a++pad w))
theorem S_swap (w : ℕ) (a b : Bits) : S w b a = (S w a b).swap := rfl
theorem step_real (w : ℕ) (a b : Bits) (u : Bit) :
    ∃ c, adv w (S w a b) u c =
      (gap u (a++pad w) (b++pad w),S w (u::a) b) := by
  refine ⟨gap u (a++pad w) ((b++pad w).drop w),?_⟩
  have e := row_correct u w (a++pad w) (b++pad w) (by simp [pad])
  simp only [adv,S,List.cons_append,e]
  cases w with
  | zero => simp [wing]
  | succ n =>
    have z := wing_take n (a++pad (n+1)) (b++pad (n+1))
    simp only [List.take_succ_cons,z]
    rfl

theorem pad_score {k w : ℕ} (h : k ≤ w) : LCS (pad k) (pad w) = k := by
  have he : (pad k).length = k := by simp [pad]
  have le : (pad k).Sublist (pad w) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    unfold pad
    rw [List.replicate_add]
    exact List.sublist_append_left _ _
  apply le_antisymm
  · rw [symm]; exact (lcs_le _ _).trans he.le
  · exact le_csSup (common_bdd _ _) ⟨pad k,.refl _,le,he⟩

theorem seed_eq (w : ℕ) : S w [] [] = seed w := by
  have b (k : ℕ) (hk : k ≤ w) :
      wing k (pad k) (pad w) = List.replicate k (0,true) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hh : gap 0 (pad k) (pad w) = true := by
        unfold gap
        change decide (LCS (pad k) (pad w) < LCS (pad (k+1)) (pad w)) = true
        rw [pad_score (Nat.le_of_succ_le hk),pad_score hk]
        simp
      change (0,gap 0 (pad k) (pad w))::wing k (pad k) (pad w) = _
      rw [hh,ih (Nat.le_of_succ_le hk)]
      rfl
  simp only [S,List.nil_append,b w le_rfl,seed]
end
end C31
