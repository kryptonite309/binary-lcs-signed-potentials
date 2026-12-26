import Layers
namespace C31
open Words
set_option autoImplicit false
noncomputable section

structure Test where
  w : Nat
  x : ℝ
  y : ℝ
  M : ℝ
  P : State → ℝ
  Z : Bits → Bit → ℝ
  useRow : State → Prop

namespace Test
variable (t : Test)

def price (s : State) (u : Bit) := t.Z (s.1.map Prod.fst) u
def outgoing (s : State) (u : Bit) (c : Bool) : ℝ :=
  let a := adv t.w s u c
  t.x * t.price s u * t.y^letter a.1 * t.P a.2

structure Valid : Prop where
  xpos : 0<t.x
  ypos : 1<t.y
  mpos : 0≤t.M
  initial : t.useRow (seed t.w)
  swap : ∀ s, t.useRow s → t.useRow s.swap
  advance : ∀ s, t.useRow s → ∀ u c, t.useRow (adv t.w s u c).2
  cap : ∀ s, t.useRow s → t.P s ≤ t.M
  mass : ∀ s, t.useRow s → 1 ≤ t.P s + t.P s.swap
  pricepos : ∀ s, t.useRow s → ∀ u, 0 < t.price s u
  product : ∀ s, t.useRow s → t.price s 0 * t.price s 1 = 1
  axis : ∀ s, t.useRow s → ∀ u, t.x * t.price s u ≤ rho
  step : ∀ s, t.useRow s → ∀ a b c d,
    (t.outgoing s 0 a + t.outgoing s 1 b)/2 +
      (t.outgoing s.swap 0 c + t.outgoing s.swap 1 d)/2 ≤ t.P s + t.P s.swap

def localZ (a : Bits) (u : Bit) := t.Z ((a++pad t.w).take t.w) u
def G : Bits → ℝ
  | [] => 1
  | u::a => G a*t.localZ a u
def W (a : Bits) := t.x^a.length * t.G a
def A (a b : Bits) := t.W a * t.W b * t.y^LCS (a++pad t.w) (b++pad t.w)
def L (a b : Bits) := t.A a b*t.P (S t.w a b)
def R (a b : Bits) := t.L b a

theorem labels (w : ℕ) (a b : Bits) : (wing w a b).map Prod.fst = a.take w := by
  induction w generalizing a with
  | zero => simp [wing]
  | succ n ih => cases a <;> simp [wing,ih]
theorem price_S (a b : Bits) (u : Bit) :
    t.price (S t.w a b) u = t.localZ a u := by simp [price,localZ,S,labels]

variable {t} (v : t.Valid)
include v

theorem Valid.allS (a b : Bits) : t.useRow (S t.w a b) := by
  have left (x y : Bits) (h : t.useRow (S t.w [] y)) : t.useRow (S t.w x y) := by
    induction x with
    | nil => exact h
    | cons u x ih =>
      obtain ⟨c,e⟩ := step_real t.w x y u
      have m := v.advance _ ih u c
      rw [e] at m
      exact m
  exact left a b (v.swap _ (left b [] (by rw [seed_eq];exact v.initial)))

theorem Valid.zpos (a : Bits) (u : Bit) : 0 < t.localZ a u := by
  rw [← price_S t a []]
  exact v.pricepos _ (v.allS a []) u
theorem Valid.gpos (a : Bits) : 0<t.G a := by
  induction a with
  | nil => simp [G]
  | cons u a ih => rw [G];exact mul_pos ih (v.zpos a u)
theorem Valid.wpos (a : Bits) : 0 < t.W a :=
  mul_pos (pow_pos v.xpos _) (v.gpos a)
theorem Valid.apos (a b : Bits) : 0 < t.A a b :=
  mul_pos (mul_pos (v.wpos _) (v.wpos _)) (pow_pos (lt_trans zero_lt_one v.ypos) _)
theorem Valid.boundW (a : Bits) : t.W a ≤ rho^a.length := by
  induction a with
  | nil => simp [W,G]
  | cons u a ih =>
    have hz := v.axis _ (v.allS a []) u
    rw [price_S] at hz
    calc
      t.W (u::a) = t.W a * (t.x*t.localZ a u) := by simp only [W,G,List.length_cons,pow_succ];ring
      _ ≤ rho^a.length * rho :=
        mul_le_mul ih hz (mul_pos v.xpos (v.zpos _ _)).le (pow_nonneg rho_pos.le _)
      _ = _ := by rw [List.length_cons,pow_succ]

theorem Valid.boundL (b : Bits) : t.L [] b ≤ (t.M*t.y^t.w)*rho^b.length := by
  have nn := lt_trans zero_lt_one v.ypos
  have h : LCS (pad t.w) (b++pad t.w) ≤ t.w := by
    rw [symm];simpa [pad] using lcs_le (b++pad t.w) (pad t.w)
  have m : t.A [] b ≤ t.W b*t.y^t.w := by
    have z : t.W [] = 1 := by simp [W,G]
    simp only [A,List.nil_append,z,one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v.ypos.le h) (v.wpos b).le
  calc
    t.L [] b ≤ t.A [] b*t.M :=
      mul_le_mul_of_nonneg_left (v.cap _ (v.allS [] b)) (v.apos _ _).le
    _ ≤ t.W b*t.y^t.w*t.M := mul_le_mul_of_nonneg_right m v.mpos
    _ = (t.M*t.y^t.w)*t.W b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (v.boundW b) (mul_nonneg v.mpos (pow_nonneg nn.le _))

omit v in
theorem symA (a b : Bits) : t.A a b = t.A b a := by
  rw [A,A,mul_comm (t.W a),symm]

omit v in
theorem oneL (t : Test) (a b : Bits) (u : Bit) :
    ∃ c, t.L (u::a) b = t.A a b*t.outgoing (S t.w a b) u c := by
  obtain ⟨c,hc⟩ := step_real t.w a b u
  refine ⟨c,?_⟩
  unfold outgoing
  simp only [hc,L,A,W,G,price_S,List.cons_append,List.length_cons,pow_succ,gap_add u
    (a++pad t.w) (b++pad t.w),pow_add]
  ring

theorem Valid.uniform (i j : ℕ) : E t.A i j ≤ 200*(t.M*t.y^t.w) := by
  apply bounded (L:=t.L) (R:=t.R)
    (mul_nonneg v.mpos (pow_nonneg (le_trans zero_le_one v.ypos.le) _))
    (fun a b => (v.apos a b).le) _ _ v.boundL v.boundL
  · intro a b
    rw [R,L,L,symA b a,← mul_add]
    exact le_mul_of_one_le_right (v.apos a b).le (v.mass _ (v.allS a b))
  · intro a b
    obtain ⟨h,e⟩ := oneL t a b 0
    obtain ⟨i,e'⟩ := oneL t a b 1
    obtain ⟨j,f⟩ := oneL t b a 0
    obtain ⟨k,f'⟩ := oneL t b a 1
    simp only [R,e,e',f,f']
    rw [symA b a,L,L,symA b a]
    have r := mul_le_mul_of_nonneg_left (v.step _ (v.allS a b) h i j k) (v.apos a b).le
    change _ ≤ t.A a b*t.P (S t.w a b) + t.A a b*t.P (S t.w a b).swap
    rw [S_swap t.w a b]
    linarith only [r]

theorem Valid.meanlog (n : ℕ) :
    avg n (fun u => Real.log (t.W u)) = n*Real.log t.x := by
  have l := av_log_word t.localZ v.zpos
    (by intro a; rw [← price_S t a [],← price_S t a []]; exact v.product _ (v.allS a []))
    t.G rfl v.gpos (by intros; rfl) n
  have dec (u : Bits) : Real.log (t.W u) = u.length*Real.log t.x + Real.log (t.G u) := by
    rw [W,Real.log_mul (pow_pos v.xpos u.length).ne' (v.gpos u).ne',Real.log_pow]
  simp_rw [dec]
  rw [avg_add,avg_len,l,add_zero]

theorem Valid.conclusion : 2*Real.log t.x + Words.BD.gamma 2 1*Real.log t.y ≤ 0 := by
  apply diagonal (U:=200*(t.M*t.y^t.w))
  intro n
  let F : Field2 := fun a b => Real.log (t.W a) + Real.log (t.W b) +
    (LCS a b:ℝ)*Real.log t.y
  have hl (a b : Bits) : F a b ≤ t.A a b := by
    have lo := lcs_append a b (pad t.w) (pad t.w)
    have h : (LCS a b:ℝ) ≤ (LCS (a++pad t.w) (b++pad t.w):ℝ) :=
      Nat.cast_le.mpr ((Nat.le_add_right _ _).trans lo)
    apply le_trans (b:=Real.log (t.A a b)) _ ((Real.log_le_sub_one_of_pos
      (v.apos _ _)).trans (sub_le_self _ zero_le_one))
    unfold F A
    rw [Real.log_mul (mul_pos (v.wpos a) (v.wpos b)).ne'
       (pow_pos (lt_trans zero_lt_one v.ypos) _).ne',
       Real.log_mul (v.wpos a).ne' (v.wpos b).ne',Real.log_pow]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (Real.log_pos v.ypos).le)
  have he : E F n n = 2*n*Real.log t.x +
      E (fun a b => (LCS a b:ℝ)) n n * Real.log t.y := by
    unfold F
    rw [E_add,E_add,E_mul]
    simp only [E,avg_const,v.meanlog]
    ring
  rw [← he]
  exact le_trans (avg_mono n fun a _ => avg_mono n fun b _ => hl a b) (v.uniform n n)

theorem Valid.bound {a b : ℕ} (hb : 0 < b) (h : 1 < t.x^(2*b)*t.y^a) :
    Words.BD.gamma 2 1 < (a:ℝ)/b := by
  have h1 := Real.log_pos h
  rw [Real.log_mul (pow_pos v.xpos _).ne' (pow_pos (lt_trans zero_lt_one v.ypos) _).ne',
    Real.log_pow,Real.log_pow] at h1
  push_cast at h1
  have h2 := mul_le_mul_of_nonneg_right v.conclusion (Nat.cast_nonneg (α:=ℝ) b)
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  apply (lt_div_iff₀ hb').mpr
  apply lt_of_mul_lt_mul_right _ (Real.log_pos v.ypos).le
  linarith only [h1,h2]
end Test
end
end C31
#print axioms C31.Test.Valid.bound
