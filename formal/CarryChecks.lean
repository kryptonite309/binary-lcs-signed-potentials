import CarryCore
import Response

/- Proof bridge from exact finite integer tests to the four-response
   inequality and the original binary equal-length LCS limit. -/
namespace C31.Carry
set_option autoImplicit false
open Response

def code (m : Mask) : Code := (m 0,m 1)

theorem tab_get (f : Code → Int) (m : Code) : (tab f).get m = f m := by
  obtain ⟨x,y⟩ := m
  cases x <;> cases y <;> rfl

theorem all4_iff (f : Code → Bool) : all4 f ↔ ∀ m, f m := by
  simp only [all4,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨p,q⟩,r⟩,z⟩ ⟨x,y⟩
    cases x <;> cases y
    · exact p
    · exact r
    · exact q
    · exact z
  · exact fun h => ⟨⟨⟨h _,h _⟩,h _⟩,h _⟩

theorem pair_swap {M : ℕ} {l r : Side} {m n : Code} (h : pair M r l n m) :
    pair M l r m n := by
  simp only [pair,decide_eq_true_eq] at h ⊢
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨b,a,by rw [add_comm]; exact c,by rw [add_comm,add_comm (l.cur.get m),mul_right_comm];exact d⟩

variable (a : Carry)

noncomputable def test : Response.Test where
  w := a.w
  x := (a.X:ℝ)/a.D
  y := (a.Y:ℝ)/a.D
  M := a.M
  P := fun s m => a.P s (code m)
  Z := fun b u => ((a.rates b u).1:ℝ)/(a.rates b u).2
  useRow := fun s => a.seen s

theorem cur (s : State) (m : Code) : (a.side s).cur.get m = a.P s m := by
  simp only [side,tab_get,P]

theorem inspect_iff (s : State) :
    a.inspect s ↔ (a.side s).ok ∧ (a.side s.swap).ok ∧
      ∀ m n, pair a.M (a.side s) (a.side s.swap) m n := by
  simp only [inspect,Bool.and_eq_true,all4_iff,and_assoc]

theorem inspect_swap {s : State} (h : a.inspect s.swap) : a.inspect s := by
  obtain ⟨r,l,e⟩ := (a.inspect_iff _).mp h
  exact (a.inspect_iff _).mpr ⟨l,r,fun m n => pair_swap (e n m)⟩

theorem side_ok {s : State} (h : (a.side s).ok) :
    a.seen s ∧ (a.fees s).ok a.X a.D ∧
    a.seen (adv a.w s 0 false).2 ∧ a.seen (adv a.w s 0 true).2 ∧
    a.seen (adv a.w s 1 false).2 ∧ a.seen (adv a.w s 1 true).2 := by
  simpa only [side,leaf,seen,Bool.and_eq_true,and_assoc] using h

theorem advance_ok {s : State} (h : (a.side s).ok) (u : Bit) (c : Bool) :
    a.seen (adv a.w s u c).2 := by
  obtain ⟨_,_,a0,a1,b0,b1⟩ := a.side_ok h
  fin_cases u <;> cases c
  · exact a0
  · exact a1
  · exact b0
  · exact b1

theorem fees_ok {s : State} (h : (a.side s).ok) :
    qualified a.X a.D (a.fees s).lo ∧ qualified a.X a.D (a.fees s).hi ∧
    (a.fees s).lo.1 * (a.fees s).hi.1 = (a.fees s).lo.2 * (a.fees s).hi.2 := by
  simpa only [Fees.ok,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using (a.side_ok h).2.1

def Fees.rate (p : Fees) (u : Bit) := if u = 0 then p.lo else p.hi

theorem money (s : State) (u : Bit) : a.test.price s u =
    (((a.fees s).rate u).1:ℝ)/((a.fees s).rate u).2 := by
  fin_cases u <;> rfl

theorem rate_ok {s : State} (h : (a.side s).ok) (u : Bit) :
    0 < ((a.fees s).rate u).1 ∧ 0 < ((a.fees s).rate u).2 ∧
    100*a.X*((a.fees s).rate u).1 ≤ 99*a.D*((a.fees s).rate u).2 := by
  obtain ⟨p,q,_⟩ := a.fees_ok h
  simp only [qualified,decide_eq_true_eq] at p q
  fin_cases u
  · exact p
  · exact q

theorem fee_pos {s : State} (h : (a.side s).ok) :
    (0:ℝ) < (a.fees s).lo.2 ∧ (0:ℝ) < (a.fees s).hi.2 := by
  exact ⟨Nat.cast_pos.mpr (a.rate_ok h 0).2.1,Nat.cast_pos.mpr (a.rate_ok h 1).2.1⟩

theorem den_pos (hd : (0:ℝ) < a.D) {s : State} (h : (a.side s).ok) :
    (0:ℝ) < (a.side s).den := by
  obtain ⟨p,q⟩ := a.fee_pos h
  change (0:ℝ) < ((a.fees s).den a.D:ℝ)
  simp only [Fees.den,Nat.cast_mul]
  positivity

/-- Exact arithmetic, including negative successor potentials. -/
theorem coefficient (hd : (0:ℝ) < a.D) {s : State} (h : (a.side s).ok)
    (u : Bit) (d : Bool) :
    ((a.fees s).num a.X a.Y a.D u d : ℝ) =
      (a.side s).den * (a.test.x * a.test.price s u * a.test.y^letter d) := by
  obtain ⟨p,q⟩ := a.fee_pos h
  rw [money]
  change _ = ((a.fees s).den a.D:ℝ) * ((a.X:ℝ)/a.D * _ * ((a.Y:ℝ)/a.D)^letter d)
  fin_cases u <;> cases d <;> simp [Fees.num,Fees.den,Fees.rate,letter] <;> field_simp

theorem leaf_exact (hd : (0:ℝ) < a.D) {s : State} (h : (a.side s).ok)
    (m n : Mask) (u : Bit) :
    (((a.leaf s (oldest a.w s) (a.fees s) u (n u)).num.get (code m)):ℝ) =
      (a.side s).den * a.test.outgoing s m n u := by
  simp only [leaf,tab_get,Int.cast_mul,Int.cast_natCast]
  rw [a.coefficient hd h, mul_assoc]
  rfl

theorem amount_sum (s : State) (m n : Mask) :
    (a.side s).amount (code m) (code n) =
      (a.leaf s (oldest a.w s) (a.fees s) 0 (n 0)).num.get (code m) +
      (a.leaf s (oldest a.w s) (a.fees s) 1 (n 1)).num.get (code m) := by
  have z (c : Bool) :
      (if c then (a.side s).zt else (a.side s).zf).get (code m) =
        (a.leaf s (oldest a.w s) (a.fees s) 0 c).num.get (code m) := by
    cases c <;> rfl
  have o (c : Bool) :
      (if c then (a.side s).ot else (a.side s).ofa).get (code m) =
        (a.leaf s (oldest a.w s) (a.fees s) 1 c).num.get (code m) := by
    cases c <;> rfl
  exact congrArg₂ (· + ·) (z (n 0)) (o (n 1))

theorem amount_exact (hd : (0:ℝ) < a.D) {s : State} (h : (a.side s).ok)
    (m n : Mask) :
    ((a.side s).amount (code m) (code n) : ℝ) =
      (a.side s).den * (a.test.outgoing s m n 0 + a.test.outgoing s m n 1) := by
  rw [a.amount_sum,Int.cast_add,a.leaf_exact hd h,a.leaf_exact hd h,mul_add]

theorem pair_ok {s : State} (h : a.inspect s) (m n : Mask) :
    a.P s (code m) ≤ (a.M:ℤ) ∧ a.P s.swap (code n) ≤ (a.M:ℤ) ∧
    1 ≤ a.P s (code m) + a.P s.swap (code n) ∧
    (a.side s).amount (code m) (code n) * (a.side s.swap).den +
      (a.side s.swap).amount (code n) (code m) * (a.side s).den ≤
        2*(a.P s (code m) + a.P s.swap (code n))*(a.side s).den*(a.side s.swap).den := by
  simpa only [pair,decide_eq_true_eq,a.cur] using
    ((a.inspect_iff s).mp h).2.2 (code m) (code n)

theorem transition (hd : (0:ℝ) < a.D) {s : State} (h : a.inspect s) (m n : Mask) :
    (a.test.outgoing s m n 0 + a.test.outgoing s m n 1)/2 +
      (a.test.outgoing s.swap n m 0 + a.test.outgoing s.swap n m 1)/2 ≤
        a.test.P s m + a.test.P s.swap n := by
  obtain ⟨l,r,_⟩ := (a.inspect_iff s).mp h
  have e : ((a.side s).amount (code m) (code n):ℝ) * (a.side s.swap).den +
      ((a.side s.swap).amount (code n) (code m):ℝ) * (a.side s).den ≤
        2*((a.P s (code m):ℝ) + a.P s.swap (code n))*(a.side s).den*(a.side s.swap).den := by
    exact_mod_cast (a.pair_ok h m n).2.2.2
  rw [a.amount_exact hd l,a.amount_exact hd r] at e
  change _ ≤ (a.P s (code m):ℝ) + a.P s.swap (code n)
  apply le_of_mul_le_mul_left _ (mul_pos (a.den_pos hd l) (a.den_pos hd r))
  linarith only [e]

theorem valid (hw : 0 < a.w) (hx : 0 < a.X) (hd : 0 < a.D) (hy : a.D < a.Y)
    (ini : a.seen (seed a.w)) (rows : ∀ s, a.seen s → a.inspect s) :
    a.test.Valid := by
  have hd' : (0:ℝ) < a.D := Nat.cast_pos.mpr hd
  have parts (s : State) (h : a.test.useRow s) := (a.inspect_iff s).mp (rows s h)
  refine ⟨hw,div_pos (Nat.cast_pos.mpr hx) hd',
    (one_lt_div hd').mpr (Nat.cast_lt.mpr hy),Nat.cast_nonneg _,ini,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun s h => (a.side_ok (parts s h).2.1).1
  · exact fun s h => a.advance_ok (parts s h).1
  · intro s h m
    change (a.P s (code m):ℝ) ≤ (a.M:ℝ)
    exact_mod_cast (a.pair_ok (rows s h) m m).1
  · intro s h m n
    change 1 ≤ (a.P s (code m):ℝ) + (a.P s.swap (code n):ℝ)
    exact_mod_cast (a.pair_ok (rows s h) m n).2.2.1
  · intro s h u
    obtain ⟨h0,h1,_⟩ := a.rate_ok (parts s h).1 u
    rw [a.money]
    exact div_pos (Nat.cast_pos.mpr h0) (Nat.cast_pos.mpr h1)
  · intro s h
    obtain ⟨p,q⟩ := a.fee_pos (parts s h).1
    rw [a.money,a.money]
    change ((a.fees s).lo.1:ℝ)/(a.fees s).lo.2 * (((a.fees s).hi.1:ℝ)/(a.fees s).hi.2) = 1
    rw [div_mul_div_comm,div_eq_iff (mul_pos p q).ne',one_mul]
    exact_mod_cast (a.fees_ok (parts s h).1).2.2
  · intro s h u
    obtain ⟨_,hu,g⟩ := a.rate_ok (parts s h).1 u
    have p : (0:ℝ) < ((a.fees s).rate u).2 := Nat.cast_pos.mpr hu
    have e : 100*(a.X:ℝ)*((a.fees s).rate u).1 ≤ 99*(a.D:ℝ)*((a.fees s).rate u).2 := by
      exact_mod_cast g
    rw [a.money]
    change (a.X:ℝ)/a.D * ((((a.fees s).rate u).1:ℝ)/((a.fees s).rate u).2) ≤ rho
    unfold rho
    field_simp
    linarith only [e]
  · exact fun s h m n => a.transition hd' (rows s h) m n

theorem sound {lo len : ℕ} (h : a.sectionOK lo len) : a.Span lo (lo+len) := by
  intro k h0 h1
  simp only [sectionOK,group,List.all_eq_true,List.mem_range] at h
  have t := h ((k-lo)/256) (by omega) ((k-lo)%256) (by omega)
  rw [show lo+(k-lo)/256*256+(k-lo)%256 = k by omega] at t
  exact t

theorem join {i j k : ℕ} (l : a.Span i j) (r : a.Span j k) : a.Span i k := by
  intro z lo hi
  rcases lt_or_ge z j with h|h
  · exact l z lo h
  · exact r z h hi

theorem inspected (h : a.Span 0 a.n) (i : ℕ) (hi : i < a.n) (c : Bool) :
    a.inspect (a.atRow i c) := by
  induction i using Nat.strong_induction_on generalizing c with
  | ind i ih =>
    have one := h i (Nat.zero_le _) hi
    have step : a.orient i c := by
      simp only [Carry.one,Bool.and_eq_true] at one
      cases c
      · exact one.1
      · exact one.2
    simp only [orient,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at step
    split at step
    next e =>
      have g := ih _ e.1 (e.1.trans hi) (a.hint (a.atRow i c).swap).2
      rw [e.2] at g
      exact a.inspect_swap g
    next => exact step

theorem covered (h : a.Span 0 a.n) (s : State) (hs : a.seen s) : a.inspect s := by
  simp only [seen,lookup] at hs
  split at hs
  next hi =>
    split at hs
    next e =>
      have t := a.inspected h _ hi (a.hint s).2
      rw [e] at t
      exact t
    next => contradiction
  next => contradiction

theorem bound {p q : ℕ} (hi : a.start p q) (allRows : a.Span 0 a.n) :
    Words.BD.gamma 2 1 < (p:ℝ)/q := by
  simp only [start,Bool.and_eq_true,decide_eq_true_eq] at hi
  obtain ⟨ini,hw,hx,hd,hy,hq,power⟩ := hi
  have hd' : (0:ℝ) < a.D := Nat.cast_pos.mpr hd
  apply (a.valid hw hx hd hy ini (a.covered allRows)).bound hq
  change 1 < ((a.X:ℝ)/a.D)^(2*q) * ((a.Y:ℝ)/a.D)^p
  rw [div_pow,div_pow,div_mul_div_comm,one_lt_div (mul_pos (pow_pos hd' _) (pow_pos hd' _))]
  exact_mod_cast power

open Filter Topology

theorem final {p q : ℕ} (hi : a.start p q) (allRows : a.Span 0 a.n) :
    ∃ g : ℝ, Tendsto (fun n : ℕ => Saturation.expected 2 n n / n) atTop (𝓝 g) ∧
      g < (p:ℝ)/q :=
  ⟨_,original,a.bound hi allRows⟩

#print axioms transition
#print axioms valid
#print axioms sound
#print axioms join
#print axioms inspected
#print axioms covered
#print axioms bound
#print axioms final
end C31.Carry
