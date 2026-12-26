import GridCore
import Transfer

namespace C31
set_option autoImplicit false

namespace Book
variable (b : Book)

noncomputable def test : Test where
  w := b.w
  x := (b.X:ℝ)/b.D
  y := (b.Y:ℝ)/b.D
  M := b.M
  P := fun s => b.P s
  Z := fun a u => ((b.rates a u).1:ℝ)/(b.rates a u).2
  useRow := fun s => b.seen s = true

theorem money (s u) : b.test.price s u = ((b.pay s u).1:ℝ)/(b.pay s u).2 := rfl

variable {b} {s : State}

theorem end_ok {i : Bit} (h : (b.endpoints s i).1) (c : Bool) :
    b.qualify (b.pay s i) ∧ (b.assess s i c).1 ∧
        (b.assess s i c).2 ≤ (b.endpoints s i).2 := by
  simp only [endpoints,Bool.and_eq_true] at h ⊢
  cases c
  · exact ⟨h.1.1,h.1.2,le_max_left _ _⟩
  · exact ⟨h.1.1,h.2,le_max_right _ _⟩

theorem both_ends (e : (b.side s).1) (i : Bit) : (b.endpoints s i).1 := by
  simp only [side,Bool.and_eq_true] at e
  fin_cases i
  · exact e.1.1
  · exact e.1.2

theorem okQual (e : (b.side s).1) (u : Bit) :
    0 < (b.pay s u).1 ∧ 0 < (b.pay s u).2 ∧
    100*b.X*(b.pay s u).1 ≤ 99*b.D*(b.pay s u).2 := by
  have z := (end_ok (both_ends e u) false).1
  simpa only [qualify,decide_eq_true_eq] using z

theorem step_ok (e : (b.side s).1) (u : Bit) (c : Bool) :
    b.seen (adv b.w s u c).2 := by
  have z := (end_ok (both_ends e u) c).2.1
  simp only [assess,Bool.and_eq_true] at z
  exact z.1

theorem charge_bound (hd : (0:ℝ) < b.D) (e : (b.side s).1) (u : Bit) (c : Bool) :
    b.test.outgoing s u c ≤ ((b.endpoints s u).2:ℝ) := by
  have hz := okQual e u
  have hp : (0:ℝ)<(b.pay s u).2 := by exact_mod_cast hz.2.1
  obtain ⟨_,t,h⟩ := end_ok (both_ends e u) c
  apply le_trans (b := ((b.assess s u c).2:ℝ)) _ (Int.cast_le.mpr h)
  have hq : ((b.num (b.pay s u) (adv b.w s u c).1:ℕ):ℤ) * b.P (adv b.w s u c).2 ≤
      (b.den (b.pay s u):ℤ)*(b.assess s u c).2 := by
    simp only [assess,Bool.and_eq_true,decide_eq_true_eq] at t
    exact t.2
  have hr : (b.num (b.pay s u) (adv b.w s u c).1:ℝ) * b.P (adv b.w s u c).2 ≤
      (b.den (b.pay s u):ℝ)*(b.assess s u c).2 := by exact_mod_cast hq
  change ((b.X:ℝ)/b.D) * b.test.price s u * ((b.Y:ℝ)/b.D)^letter (adv b.w s u c).1 *
    (b.P (adv b.w s u c).2 : ℝ) ≤ _
  rw [money]
  cases hx : (adv b.w s u c).1
  · simp only [num,hx,den,Bool.false_eq_true,ite_false,Nat.cast_mul] at hr
    simp only [letter,Bool.false_eq_true,ite_false,pow_zero,mul_one]
    field_simp
    apply le_of_mul_le_mul_right _ hd
    linarith only [hr]
  · simp only [num,hx,den,ite_true,Nat.cast_mul] at hr
    simp only [letter,ite_true,pow_one]
    field_simp
    linarith only [hr]

theorem side_bound (hd : (0:ℝ)<b.D) (e : (b.side s).1) (a d : Bool) :
    b.test.outgoing s 0 a + b.test.outgoing s 1 d ≤ ((b.side s).2:ℝ) := by
  rw [show (b.side s).2 = (b.endpoints s 0).2 + (b.endpoints s 1).2 from rfl,Int.cast_add]
  exact add_le_add (charge_bound hd e _ a) (charge_bound hd e _ d)

theorem check_parts (h : b.check s) :
    b.seen s.swap ∧ (b.side s).1 ∧ (b.side s.swap).1 ∧
      b.P s ≤ (b.M:ℤ) ∧ 1 ≤ b.P s + b.P s.swap ∧
      (b.side s).2+(b.side s.swap).2 ≤ 2*(b.P s+b.P s.swap) := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem valid (hx : 0 < b.X) (hd : 0 < b.D) (hy : b.D < b.Y)
    (ini : b.seen (seed b.w)) (rows : ∀ s, b.seen s → b.check s) :
    b.test.Valid := by
  have hd' : (0:ℝ)<b.D := by exact_mod_cast hd
  have parts (t : State) (h : b.test.useRow t) := check_parts (rows t h)
  constructor
  · exact div_pos (by exact_mod_cast hx) hd'
  · exact (one_lt_div hd').mpr (by exact_mod_cast hy)
  · exact Nat.cast_nonneg _
  · exact ini
  · exact fun t h => (parts t h).1
  · exact fun t h u c => step_ok (parts t h).2.1 u c
  · intro t h
    change (b.P t:ℝ) ≤ (b.M:ℝ)
    exact_mod_cast (parts t h).2.2.2.1
  · intro t h
    change 1 ≤ (b.P t:ℝ)+b.P t.swap
    exact_mod_cast (parts t h).2.2.2.2.1
  · intro t h u
    obtain ⟨a,c,_⟩ := okQual (parts t h).2.1 u
    rw [money]
    exact div_pos (by exact_mod_cast a) (by exact_mod_cast c)
  · intro t h
    have f := (parts t h).2.1
    have ha : (0:ℝ)<(b.pay t 0).2 := by exact_mod_cast (okQual f 0).2.1
    have hb : (0:ℝ)<(b.pay t 1).2 := by exact_mod_cast (okQual f 1).2.1
    simp only [side,Bool.and_eq_true,decide_eq_true_eq] at f
    rw [money,money,div_mul_div_comm,div_eq_iff (mul_pos ha hb).ne',one_mul]
    exact_mod_cast f.2
  · intro t h u
    obtain ⟨_,a,c⟩ := okQual (parts t h).2.1 u
    have ha : (0:ℝ)<(b.pay t u).2 := by exact_mod_cast a
    have g : 100*(b.X:ℝ)*(b.pay t u).1 ≤ 99*(b.D:ℝ)*(b.pay t u).2 := by exact_mod_cast c
    rw [money]
    change (b.X:ℝ)/b.D * (((b.pay t u).1:ℝ)/(b.pay t u).2) ≤ rho
    unfold rho
    field_simp
    linarith only [g]
  · intro t h i j k l
    obtain ⟨_,a,c,_,_,z⟩ := parts t h
    have g : ((b.side t).2:ℝ)+(b.side t.swap).2 ≤ 2*((b.P t:ℝ)+b.P t.swap) := by
      exact_mod_cast z
    change _ ≤ (b.P t:ℝ)+b.P t.swap
    linarith only [side_bound hd' a i j,side_bound hd' c k l,g]

theorem bound {p q : ℕ} (init : b.start p q) (rows : ∀ s, b.seen s → b.check s) :
    Words.BD.gamma 2 1 < (p:ℝ)/q := by
  simp only [start,Bool.and_eq_true,decide_eq_true_eq] at init
  obtain ⟨ini,hx,hd,hy,hq,power⟩ := init
  have hd' : (0:ℝ)<b.D := by exact_mod_cast hd
  apply (valid hx hd hy ini rows).bound hq
  change 1 < ((b.X:ℝ)/b.D)^(2*q) * ((b.Y:ℝ)/b.D)^p
  rw [div_pow,div_pow,div_mul_div_comm,one_lt_div (mul_pos (pow_pos hd' _) (pow_pos hd' _))]
  exact_mod_cast power
end Book

namespace Atlas
variable (a : Atlas)
theorem sound {lo len : ℕ} (h : a.sectionOK lo len) : a.Span lo (lo+len) := by
  intro k h0 h1
  simp only [sectionOK,group,List.all_eq_true,List.mem_range] at h
  have t := h ((k-lo)/256) (by omega) ((k-lo)%256) (by omega)
  rw [show lo+(k-lo)/256*256+(k-lo)%256 = k by omega] at t
  exact t

theorem join {i j k : ℕ} (u : a.Span i j) (v : a.Span j k) : a.Span i k := by
  intro z lo hi
  rcases lt_or_ge z j with h|h
  · exact u z lo h
  · exact v z h hi

theorem covered (h : a.Span 0 a.n) (s : State) (seen : a.book.seen s) :
    a.book.check s := by
  change (a.read s).isSome = true at seen
  simp only [read] at seen
  split at seen
  next lt =>
    split at seen
    next e =>
      have h0 := h _ (Nat.zero_le _) lt
      simp only [one,Bool.and_eq_true] at h0
      rw [← e]
      cases (a.hint s).2
      · exact h0.1
      · exact h0.2
    next => contradiction
  next => contradiction

open Filter Topology
theorem final {p q : ℕ} (hi : a.book.start p q) (allRows : a.Span 0 a.n) :
    ∃ g : ℝ, Tendsto (fun n : ℕ => Saturation.expected 2 n n / n) atTop (𝓝 g) ∧
      g < (p:ℝ)/q :=
  ⟨_,original,Book.bound hi (a.covered allRows)⟩
end Atlas
end C31

#print axioms C31.Atlas.final
