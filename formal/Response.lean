import Transfer

/- A state records the visible arms only. The outgoing left potential
   also reads a pair of responses to the two absolute letter values.
   Its next responses are computed exactly by the oldest digit on the
   left, without reconstructing the new responses on the right. -/
namespace C31.Response
open Words
set_option autoImplicit false

abbrev Mask := Bit → Bool

def oldest (w : ℕ) (s : State) : Digit := s.1.getD (w-1) (0,false)

def moved (w : ℕ) (s : State) (m : Mask) : Mask :=
  fun h => enter h (oldest w s).1 (oldest w s).2 (m h)

noncomputable section

/-- The two responses at the cut on the first word, with the same old
    padding as in S. The newly queried letter is on the second word. -/
def answer (w : ℕ) (a b : Bits) : Mask :=
  fun h => gap h (b++pad w) ((a++pad w).drop w)

theorem answer_add (w : ℕ) (a b : Bits) (h : Bit) :
    LCS ((a++pad w).drop w) (h::(b++pad w)) =
      LCS ((a++pad w).drop w) (b++pad w) + letter (answer w a b h) := by
  rw [symm _ (h::_),symm _ (b++pad w)]
  exact gap_add _ _ _

/-- The oldest digit carries precisely the gap needed to update each
    response. The proof applies to every word long enough for the cut. -/
theorem oldest_rule (n : ℕ) (a b : Bits) (ha : n+1 ≤ a.length) (h : Bit) :
    gap h b (a.drop n) =
      enter h ((wing (n+1) a b).getD n (0,false)).1
        ((wing (n+1) a b).getD n (0,false)).2 (gap h b (a.drop (n+1))) := by
  induction n generalizing a with
  | zero =>
    cases a with
    | nil => simp at ha
    | cons c a =>
      simp only [List.drop_zero,List.drop_succ_cons,wing,List.getD_cons_zero]
      exact gap_rule h c b a
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons c a =>
      simp only [List.drop_succ_cons,wing,List.getD_cons_succ]
      exact ih a (by simpa using ha)

theorem moved_real {w : ℕ} (hw : 0 < w) (a b : Bits) (u : Bit) :
    moved w (S w a b) (answer w a b) = answer w (u::a) b := by
  cases w with
  | zero => omega
  | succ n =>
    funext h
    simp only [moved,oldest,answer,S,Nat.add_sub_cancel,List.cons_append,List.drop_succ_cons]
    exact (oldest_rule n (a++pad (n+1)) (b++pad (n+1)) (by simp [pad]) h).symm

/-- The other side supplies its actual response to the arriving letter.
    No independent choice of the two incoming Boolean values is needed. -/
theorem adv_real (w : ℕ) (a b : Bits) (u : Bit) :
    adv w (S w a b) u (answer w b a u) =
      (gap u (a++pad w) (b++pad w),S w (u::a) b) := by
  have e := row_correct u w (a++pad w) (b++pad w) (by simp [pad])
  simp only [adv,answer,S,List.cons_append,e]
  cases w with
  | zero => simp [wing]
  | succ n =>
    have z := wing_take n (a++pad (n+1)) (b++pad (n+1))
    simp only [List.take_succ_cons,z]
    rfl

structure Test where
  w : ℕ
  x : ℝ
  y : ℝ
  M : ℝ
  P : State → Mask → ℝ
  Z : Bits → Bit → ℝ
  useRow : State → Prop

namespace Test
variable (t : Test)

def price (s : State) (u : Bit) := t.Z (s.1.map Prod.fst) u
def outgoing (s : State) (m n : Mask) (u : Bit) : ℝ :=
  let a := adv t.w s u (n u)
  t.x * t.price s u * t.y^letter a.1 * t.P a.2 (moved t.w s m)

/-- Closure is required only for the visible state. The score on an
    individual side can be signed. At each used state a single joint
    check covers the same two masks in all four outgoing terms. -/
structure Valid : Prop where
  positiveWidth : 0 < t.w
  xpos : 0 < t.x
  ypos : 1 < t.y
  mpos : 0 ≤ t.M
  initial : t.useRow (seed t.w)
  swap : ∀ s, t.useRow s → t.useRow s.swap
  advance : ∀ s, t.useRow s → ∀ u c, t.useRow (adv t.w s u c).2
  cap : ∀ s, t.useRow s → ∀ m, t.P s m ≤ t.M
  mass : ∀ s, t.useRow s → ∀ m n, 1 ≤ t.P s m + t.P s.swap n
  pricepos : ∀ s, t.useRow s → ∀ u, 0 < t.price s u
  product : ∀ s, t.useRow s → t.price s 0 * t.price s 1 = 1
  axis : ∀ s, t.useRow s → ∀ u, t.x * t.price s u ≤ rho
  step : ∀ s, t.useRow s → ∀ m n,
    (t.outgoing s m n 0 + t.outgoing s m n 1)/2 +
      (t.outgoing s.swap n m 0 + t.outgoing s.swap n m 1)/2 ≤ t.P s m + t.P s.swap n

def localZ (a : Bits) (u : Bit) := t.Z ((a++pad t.w).take t.w) u
def G : Bits → ℝ
  | [] => 1
  | u::a => G a*t.localZ a u
def W (a : Bits) := t.x^a.length * t.G a
def A (a b : Bits) := t.W a * t.W b * t.y^LCS (a++pad t.w) (b++pad t.w)
def L (a b : Bits) := t.A a b*t.P (S t.w a b) (answer t.w a b)
def R (a b : Bits) := t.L b a

theorem price_S (a b : Bits) (u : Bit) :
    t.price (S t.w a b) u = t.localZ a u := by simp [price,localZ,S,C31.Test.labels]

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
      mul_le_mul_of_nonneg_left (v.cap _ (v.allS [] b) (answer t.w [] b)) (v.apos _ _).le
    _ ≤ t.W b*t.y^t.w*t.M := mul_le_mul_of_nonneg_right m v.mpos
    _ = (t.M*t.y^t.w)*t.W b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (v.boundW b) (mul_nonneg v.mpos (pow_nonneg nn.le _))

omit v in
theorem symA (a b : Bits) : t.A a b = t.A b a := by
  rw [A,A,mul_comm (t.W a),symm]


/-- The exact outgoing flow uses the unchanged pair of current responses.
    Only the mask of the potential being read has to be updated. -/
theorem Valid.oneL (a b : Bits) (u : Bit) :
    t.L (u::a) b = t.A a b *
      t.outgoing (S t.w a b) (answer t.w a b) (answer t.w b a) u := by
  unfold outgoing
  simp only [adv_real,moved_real v.positiveWidth a b u,L,A,W,G,price_S,List.cons_append,
    List.length_cons,pow_succ,gap_add u (a++pad t.w) (b++pad t.w),pow_add]
  ring

theorem Valid.uniform (i j : ℕ) : E t.A i j ≤ 200*(t.M*t.y^t.w) := by
  apply bounded (L:=t.L) (R:=t.R)
    (mul_nonneg v.mpos (pow_nonneg (le_trans zero_le_one v.ypos.le) _))
    (fun a b => (v.apos a b).le) _ _ v.boundL v.boundL
  · intro a b
    rw [R,L,L,symA b a,← mul_add]
    exact le_mul_of_one_le_right (v.apos a b).le
      (v.mass _ (v.allS a b) (answer t.w a b) (answer t.w b a))
  · intro a b
    simp only [R,v.oneL]
    rw [symA b a,L,L,symA b a,S_swap t.w a b]
    have r := mul_le_mul_of_nonneg_left
      (v.step _ (v.allS a b) (answer t.w a b) (answer t.w b a)) (v.apos a b).le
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

open Filter Topology

/-- Return the bound with the original independent word averages. -/
theorem Valid.final {p q : ℕ} (hq : 0 < q) (h : 1 < t.x^(2*q)*t.y^p) :
    ∃ g : ℝ, Tendsto (fun n : ℕ => Saturation.expected 2 n n / n) atTop (𝓝 g) ∧
      g < (p:ℝ)/q :=
  ⟨_,original,v.bound hq h⟩

end Test
end
end C31.Response

#print axioms C31.Response.answer_add
#print axioms C31.Response.moved_real
#print axioms C31.Response.adv_real
#print axioms C31.Response.Test.Valid.oneL
#print axioms C31.Response.Test.Valid.uniform
#print axioms C31.Response.Test.Valid.bound
#print axioms C31.Response.Test.Valid.final
