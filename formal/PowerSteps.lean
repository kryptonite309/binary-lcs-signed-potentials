import Std

/- Exact comparisons of enormous rational powers using a short chain of
   small integers. The plan need not be trusted: both final exponents and
   the strict lower bound are checked. No real logarithms enter the proof. -/
namespace C31.PowerSteps
set_option autoImplicit false

structure Ratio where
  xn : Nat
  xd : Nat
  yn : Nat
  yd : Nat

structure Node where
  k : Nat
  j : Nat
  value : Nat

abbrev Step := Nat × Nat

def product (u v k j : Nat) : Nat := u^(2*k) * v^j

theorem product_step (u v k j b d : Nat) :
    product u v (2*k+b) (2*j+d) = (product u v k j)^2 * product u v b d := by
  unfold product
  rw [show 2*(2*k+b) = (2*k)*2+2*b by omega, show 2*j+d = j*2+d by omega]
  rw [Nat.pow_add, Nat.pow_add v, Nat.pow_mul u (2*k), Nat.pow_mul v j]
  simp only [Nat.pow_two]
  ac_rfl

variable (r : Ratio) (S : Nat)

def step (z : Node) (t : Step) : Node :=
  ⟨2*z.k+t.1, 2*z.j+t.2,
    z.value^2 * product r.xn r.yn t.1 t.2 /
      (S * product r.xd r.yd t.1 t.2)⟩

def Valid (z : Node) : Prop :=
  z.value * product r.xd r.yd z.k z.j ≤ S * product r.xn r.yn z.k z.j

theorem floor_step {s a p q u v : Nat} (hs : 0 < s) (h : a*q ≤ s*p) :
    (a^2*u/(s*v)) * (q^2*v) ≤ s * (p^2*u) := by
  apply Nat.le_of_mul_le_mul_left _ hs
  calc
    s * (a^2*u/(s*v) * (q^2*v)) = (s*v) * (a^2*u/(s*v)) * q^2 := by ac_rfl
    _ ≤ a^2*u*q^2 := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
    _ = (a*q)^2*u := by simp only [Nat.pow_two]; ac_rfl
    _ ≤ (s*p)^2*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = s * (s * (p^2*u)) := by simp only [Nat.pow_two]; ac_rfl

theorem step_valid (hs : 0 < S) (z : Node) (t : Step) (h : Valid r S z) :
    Valid r S (step r S z t) := by
  simp only [Valid, step, product_step]
  exact floor_step hs h

theorem chain_valid (hs : 0 < S) (L : List Step) (z : Node) (h : Valid r S z) :
    Valid r S (L.foldl (step r S) z) := by
  induction L generalizing z with
  | nil => exact h
  | cons t tail ih => exact ih _ (step_valid r S hs z t h)

def run (L : List Step) : Node := L.foldl (step r S) ⟨0,0,S⟩

def check (p q : Nat) (L : List Step) : Bool :=
  let z := run r S L
  decide (0 < S ∧ 0 < r.xd ∧ 0 < r.yd ∧ z.k = q ∧ z.j = p ∧ S < z.value)

theorem sound (p q : Nat) (L : List Step) (ok : check r S p q L) :
    r.xd^(2*q) * r.yd^p < r.xn^(2*q) * r.yn^p := by
  simp only [check,decide_eq_true_eq] at ok
  obtain ⟨hs,hx,hy,hk,hj,hv⟩ := ok
  have start : Valid r S ⟨0,0,S⟩ := by simp [Valid, product]
  have done : Valid r S (run r S L) := chain_valid r S hs L _ start
  unfold Valid at done
  rw [hk,hj] at done
  have pos : 0 < product r.xd r.yd q p := Nat.mul_pos (Nat.pow_pos hx) (Nat.pow_pos hy)
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hv pos) done)

theorem raw (xn xd yn yd p q : Nat) (L : List Step)
    (ok : check ⟨xn,xd,yn,yd⟩ S p q L) :
    xd^(2*q) * yd^p < xn^(2*q) * yn^p :=
  sound ⟨xn,xd,yn,yd⟩ S p q L ok

/-- At a binary prefix k of q keep j=floor(k*p/q). The correctness
    argument above works even with any alternative list of increments. -/
def plan (p q : Nat) : List Step :=
  (List.range (q.log2 + 1)).reverse.map fun i =>
    let k := q / 2^i
    (k%2, k*p/q - 2*((k/2)*p/q))

def scale : Nat := 10^32
def grid : Ratio := ⟨789093025754,1000000000000,1786037592542,1000000000000⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem grid_check : check grid scale 816797425478466 1000000000000000
    (plan 816797425478466 1000000000000000) := by decide +kernel

theorem grid_power :
    (1000000000000:Nat)^(2*1000000000000000) * 1000000000000^816797425478466 <
    789093025754^(2*1000000000000000) * 1786037592542^816797425478466 :=
  raw scale 789093025754 1000000000000 1786037592542 1000000000000
    816797425478466 1000000000000000 _ grid_check

/- Reversing both rationals proves the strict opposite inequality at
   the next lower decimal. The intersection parameters are exact fractions. -/
def grid_lower : Ratio :=
  ⟨1000000000000,
   789093025754,
   1000000000000,
   1786037592542⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem grid_lower_check : check grid_lower scale 816797425478465 1000000000000000
    (plan 816797425478465 1000000000000000) := by decide +kernel

theorem grid_lower_power :
    (789093025754:Nat)^(2*1000000000000000) *
    1786037592542^816797425478465 <
    1000000000000^(2*1000000000000000) *
    1000000000000^816797425478465 :=
  raw scale
    1000000000000
    789093025754
    1000000000000
    1786037592542
    816797425478465 1000000000000000 _ grid_lower_check

def intersection : Ratio :=
  ⟨680478934116401531476997378871408985940542776072108703669930056352655999000000000000,
   862355783043972572765233398216906157639225427849827756086289868703428834401217476407,
   2430721914549656146589906997121865190964785385435244440356125965329516267,
   1360957868232803062953994757742817971881085552144217407339860112705311998⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem intersection_check : check intersection scale 816797425478135 1000000000000000
    (plan 816797425478135 1000000000000000) := by decide +kernel

theorem intersection_power :
    (862355783043972572765233398216906157639225427849827756086289868703428834401217476407:Nat)^(2*1000000000000000) *
    1360957868232803062953994757742817971881085552144217407339860112705311998^816797425478135 <
    680478934116401531476997378871408985940542776072108703669930056352655999000000000000^(2*1000000000000000) *
    2430721914549656146589906997121865190964785385435244440356125965329516267^816797425478135 :=
  raw scale
    680478934116401531476997378871408985940542776072108703669930056352655999000000000000
    862355783043972572765233398216906157639225427849827756086289868703428834401217476407
    2430721914549656146589906997121865190964785385435244440356125965329516267
    1360957868232803062953994757742817971881085552144217407339860112705311998
    816797425478135 1000000000000000 _ intersection_check

def intersection_lower : Ratio :=
  ⟨862355783043972572765233398216906157639225427849827756086289868703428834401217476407,
   680478934116401531476997378871408985940542776072108703669930056352655999000000000000,
   1360957868232803062953994757742817971881085552144217407339860112705311998,
   2430721914549656146589906997121865190964785385435244440356125965329516267⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem intersection_lower_check : check intersection_lower scale 816797425478134 1000000000000000
    (plan 816797425478134 1000000000000000) := by decide +kernel

theorem intersection_lower_power :
    (680478934116401531476997378871408985940542776072108703669930056352655999000000000000:Nat)^(2*1000000000000000) *
    2430721914549656146589906997121865190964785385435244440356125965329516267^816797425478134 <
    862355783043972572765233398216906157639225427849827756086289868703428834401217476407^(2*1000000000000000) *
    1360957868232803062953994757742817971881085552144217407339860112705311998^816797425478134 :=
  raw scale
    862355783043972572765233398216906157639225427849827756086289868703428834401217476407
    680478934116401531476997378871408985940542776072108703669930056352655999000000000000
    1360957868232803062953994757742817971881085552144217407339860112705311998
    2430721914549656146589906997121865190964785385435244440356125965329516267
    816797425478134 1000000000000000 _ intersection_lower_check

end C31.PowerSteps

#print axioms C31.PowerSteps.sound
#print axioms C31.PowerSteps.grid_power
#print axioms C31.PowerSteps.grid_lower_power
#print axioms C31.PowerSteps.intersection_power
#print axioms C31.PowerSteps.intersection_lower_power
