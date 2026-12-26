import Wings
import Saturation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Layer summation adapted from the project's signed edit-distance argument.
   Here the two individual transfers can have either sign.
   Positivity is required only for their sum. -/
namespace C31
noncomputable section
set_option autoImplicit false
abbrev Plane := ℕ → ℕ → ℝ
abbrev Field2 := Bits → Bits → ℝ
def rho : ℝ := 99/100
theorem rho_pos : 0 < rho := by norm_num [rho]

def avg : ℕ → (Bits → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg n (fun x => (f (0::x) + f (1::x))/2)

theorem avg_mono (n : ℕ) {f g : Bits → ℝ}
    (h : ∀ x : Bits, x.length = n → f x ≤ g x) : avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    apply ih
    intro x hx
    exact div_le_div_of_nonneg_right
      (add_le_add (h _ (by simp [hx])) (h _ (by simp [hx]))) (by norm_num)

theorem avg_const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg,show (c+c)/2 = c by ring,ih]

theorem avg_add (n : ℕ) (f g : Bits → ℝ) :
    avg n (fun x => f x + g x) = avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg.eq_2,avg.eq_2,← ih]
    congr 1; funext x; ring

theorem avg_mid (n : ℕ) (f g : Bits → ℝ) :
    avg n (fun x => (f x + g x)/2) = (avg n f + avg n g)/2 := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg.eq_2,avg.eq_2,← ih]
    congr 1; funext x; ring

theorem avg_nonneg (n : ℕ) {f : Bits → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg n f :=
  (avg_const n 0).symm.le.trans (avg_mono n fun x _ => h x)

def E (f : Field2) (i j : ℕ) := avg i fun x => avg j (f x)

theorem E_add (f g : Field2) (i j) :
    E (fun x y => f x y + g x y) i j = E f i j + E g i j := by
  simp only [E,avg_add]

theorem E_nonneg {f : Field2} (h : ∀ x y, 0 ≤ f x y) (i j) : 0 ≤ E f i j :=
  avg_nonneg _ fun x => avg_nonneg _ (h x)

def layer (F : Plane) : ℕ → ℝ
  | 0 => F 0 0
  | n+1 => F 0 (n+1) + layer (fun i j => F (i+1) j) n

theorem layer_right (F : Plane) (n : ℕ) :
    layer F (n+1) = layer (fun i j => F i (j+1)) n + F (n+1) 0 := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => rw [layer,ih,layer.eq_2,add_assoc (F 0 _)]

theorem layer_add (F G : Plane) (n) :
    layer (fun i j => F i j + G i j) n = layer F n + layer G n := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => rw [layer,ih,layer.eq_2,layer.eq_2]; ring

theorem layer_mono {F G : Plane} (h : ∀ i j, F i j ≤ G i j) (n) :
    layer F n ≤ layer G n := by
  induction n generalizing F G with
  | zero => exact h _ _
  | succ n ih =>
    rw [layer,layer]
    exact add_le_add (h _ _) (ih fun i j => h (i+1) j)

theorem layer_nonneg {F : Plane} (h : ∀ i j, 0 ≤ F i j) (n) : 0 ≤ layer F n := by
  induction n generalizing F with
  | zero => exact h _ _
  | succ n ih => exact add_nonneg (h _ _) (ih fun i j => h (i+1) j)

theorem entry {F : Plane} (h : ∀ i j, 0 ≤ F i j) (i j) : F i j ≤ layer F (i+j) := by
  induction i generalizing F with
  | zero =>
    rw [zero_add]
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_add_of_nonneg_right (layer_nonneg (fun i k => h (i+1) k) j)
  | succ i ih =>
    rw [Nat.succ_add,layer]
    exact le_add_of_nonneg_of_le (h _ _) (ih fun i k => h (i+1) k)


theorem bounded {A L R : Field2} {K : ℝ}
    (k : 0 ≤ K) (a : ∀ x y, 0 ≤ A x y) (p : ∀ x y, A x y ≤ L x y + R x y)
    (step : ∀ x y, (L (0::x) y+L (1::x) y)/2 +
      (R x (0::y)+R x (1::y))/2 ≤ L x y + R x y)
    (left : ∀ y, L [] y ≤ K*rho^y.length) (right : ∀ x, R x [] ≤ K*rho^x.length)
    (i j : ℕ) : E A i j ≤ 200*K := by
  let H : Plane := fun u v => E L u v + E R u v
  have pos (u v) : E A u v ≤ H u v := by
    unfold H
    rw [← E_add]
    exact avg_mono u fun x _ => avg_mono v fun y _ => p x y
  have move (u v) : E L (u+1) v + E R u (v+1) ≤ H u v := by
    have hh : E (fun x y => (L (0::x) y+L (1::x) y)/2 +
        (R x (0::y)+R x (1::y))/2) u v ≤ E (fun x y => L x y + R x y) u v :=
      avg_mono u fun x _ => avg_mono v fun y _ => step x y
    rw [E_add,E_add] at hh
    simpa only [H,E,avg,avg_mid] using hh
  have l (m) : E L 0 m ≤ K*rho^m :=
    (avg_mono m (g:=fun _ => K*rho^m) (f:=L []) fun y h =>
      by simpa [h] using left y).trans (avg_const _ _).le
  have r (m) : E R m 0 ≤ K*rho^m :=
    (avg_mono m (g:=fun _ => K*rho^m) (f:=fun x => R x []) fun x h =>
      by simpa [h] using right x).trans (avg_const _ _).le
  have bound (m) : layer H m ≤ 200*K-198*K*rho^m := by
    induction m with
    | zero =>
      change E L 0 0 + E R 0 0 ≤ _
      have u := l 0
      have v := r 0
      rw [pow_zero] at u v ⊢
      linarith only [u,v]
    | succ m ih =>
      have t := layer_mono move m
      rw [layer_add] at t
      have h : layer H (m+1) ≤ layer H m + 2*K*rho^(m+1) := by
        unfold H
        unfold H at t
        rw [layer_add,layer_add,layer.eq_2,layer_right (E R)]
        rw [layer_add] at t
        linarith only [t,l (m+1),r (m+1)]
      rw [pow_succ] at h ⊢
      have e : 200*K*rho^m*rho = 198*K*rho^m := by unfold rho;ring
      linarith only [ih,h,e]
  have hpos (u v) := (E_nonneg a u v).trans (pos u v)
  exact (pos i j).trans ((entry hpos i j).trans ((bound _).trans
    (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) k) (pow_nonneg rho_pos.le _)))))

open Finset BigOperators
theorem cube (f : Bits → ℝ) (n : ℕ) :
    avg n f = 𝔼 p : Words.Draw 2 n, f (List.ofFn p) := by
  induction n generalizing f with
  | zero => simp [Words.Draw,avg]
  | succ n ih =>
    rw [avg,ih]
    have two (x : Bits) : (f (0::x)+f (1::x))/2 =
        𝔼 t : Bit, f (t::x) := by
      rw [Fintype.expect_eq_sum_div_card]
      simp [Bit,Fin.sum_univ_two]
    simp_rw [two]
    rw [← Finset.expect_product',univ_product_univ]
    refine Fintype.expect_equiv
      ((Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (n+1) => Bit))) _ _ ?_
    rintro ⟨u,b⟩
    change f (b :: List.ofFn u) = f (List.ofFn (Fin.cons b u))
    simp [List.ofFn_succ]

theorem E_words (f : Field2) (n m : ℕ) : E f n m = Words.E f n m := by
  unfold E Words.E Words.Pair
  simp only [cube]
  rw [← Finset.expect_product',univ_product_univ]

open Filter Topology
theorem av_mul (n : ℕ) (a : ℝ) (f : Bits → ℝ) :
    avg n (fun t => f t*a) = avg n f*a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg.eq_2,← ih]
    congr 1
    funext t
    ring
theorem E_mul (n m : ℕ) (a : ℝ) (f : Field2) :
    E (fun t s => f t s*a) n m = E f n m * a := by simp only [E,av_mul]

theorem av_log_word (Z : Bits → Bit → ℝ)
    (hp : ∀ a b, 0 < Z a b) (he : ∀ a, Z a 0*Z a 1=1)
    (G : Bits → ℝ) (ge : G [] = 1) (gp : ∀ a, 0<G a)
    (gi : ∀ x y, G (x::y) = G y * Z y x) (n : ℕ) :
    avg n (fun x => Real.log (G x)) = 0 := by
  induction n with
  | zero => simp [avg,ge]
  | succ n ih =>
    rw [avg,← ih]
    congr 1
    funext x
    have h := Real.log_mul (hp x 0).ne' (hp x 1).ne'
    rw [he,Real.log_one] at h
    rw [gi,gi,Real.log_mul (gp x).ne' (hp x 0).ne',Real.log_mul (gp x).ne' (hp x 1).ne']
    linarith

theorem avg_len (n : ℕ) (a : ℝ) :
    avg n (fun t => (t.length:ℝ)*a) = n*a := by
  have h := fun (t : Bits) (he : t.length = n) =>
    show (t.length:ℝ)*a = n*a by rw [he]
  exact le_antisymm
    ((avg_mono n (g:=fun _ => n*a) fun t ht => (h t ht).le).trans (avg_const _ _).le)
    ((avg_const n _).symm.le.trans (avg_mono n fun t ht => (h t ht).ge))

theorem diagonal {x y U : ℝ}
    (h : ∀ n : ℕ, 2*n*x + E (fun a b => (Words.LCS a b:ℝ)) n n*y ≤ U) :
    2*x+Words.BD.gamma 2 1*y ≤ 0 := by
  have hc := (tendsto_const_nhds (x:=2*x)).add
    ((Words.BD.point 2 1 (by norm_num)).mul_const y)
  have hv : Tendsto (fun n : ℕ => U / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto hc hv
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h' := h n
  rw [E_words] at h'
  change 2*x + Words.BD.score 2 1 n *y ≤ U/n
  unfold Words.BD.score Words.BD.len
  rw [one_mul,Nat.floor_natCast]
  field_simp
  linarith only [h']

theorem original :
    Tendsto (fun n : ℕ => Saturation.expected 2 n n / n) atTop (𝓝 (Words.BD.gamma 2 1)) := by
  have hv := Words.BD.point 2 1 (by norm_num)
  refine hv.congr (fun n => ?_)
  simp only [Words.BD.score,Words.BD.len,one_mul,Nat.floor_natCast,Words.E_eq]
  rfl

end
end C31
