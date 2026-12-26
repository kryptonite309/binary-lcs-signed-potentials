import C5Table

/- All perturbations are pure updates to functions. They do not mutate
   the source table and are not dependencies of the final theorem. -/
namespace C31.C5.Controls
set_option maxHeartbeats 2000000
set_option pp.fullNames true
set_option pp.privateNames true

def altered (d : Int) : Carry := { t with
  value := fun i j => t.value i j - (if i = 4159 ∧ j = 3 then d else 0) }

def swapColumns : Carry := { t with
  value := fun i j => t.value i (if j = 1 then 2 else if j = 2 then 1 else j) }

def omitted : Carry := { t with value := fun i _ => t.value i 0 }
def flat : Carry := { t with value := fun _ _ => 0 }
def adverse : Carry := { t with value := fun _ _ => 1 }
def shifted : Carry := { t with hint := fun s => ((t.hint s).1+1,(t.hint s).2) }
def wrongColour : Carry := { t with hint := fun s => ((t.hint s).1,!(t.hint s).2) }
def absent : Carry := { t with n := 0 }
def zeroRate : Carry := { t with rates := fun _ _ => (0,1) }
def unbalanced : Carry := { t with rates := fun _ _ => (1,2) }
def wrongAxis : Carry := { t with rates := fun _ u => if u = 0 then (2,1) else (1,2) }

def tight (b : Carry) : Bool :=
  let s := b.atRow 4159 false
  Carry.pair b.M (b.side s) (b.side s.swap) (true,true) (false,false)

theorem seedOK : t.inspect (seed t.w) := by native_decide
theorem goodCritical : t.sectionOK 4159 1 := by native_decide
theorem accept144 : (altered 144).sectionOK 4159 1 := by native_decide
theorem exact144 : tight (altered 144) := by native_decide
theorem exact145 : ¬ tight (altered 145) := by native_decide
theorem reject145 : ¬ (altered 145).sectionOK 4159 1 := by native_decide
theorem reversed : ¬ swapColumns.sectionOK 0 1000 := by native_decide
theorem lostMask : ¬ omitted.sectionOK 0 1000 := by native_decide
theorem badMass : ¬ flat.inspect (seed t.w) := by native_decide
theorem badDrift : ¬ adverse.sectionOK 0 1000 := by native_decide
theorem noTable : ¬ absent.start 4097 5000 := by native_decide
theorem misaddressed : ¬ shifted.seen (seed t.w) := by native_decide
theorem miscoloured : ¬ wrongColour.seen (seed t.w) := by native_decide
theorem noRate : ¬ zeroRate.inspect (seed t.w) := by native_decide
theorem noProduct : ¬ unbalanced.inspect (seed t.w) := by native_decide
theorem axisFailure : ¬ wrongAxis.inspect (seed t.w) := by native_decide
theorem exponentFailure : ¬ t.start 4096 5000 := by native_decide

#print axioms seedOK
#print axioms goodCritical
#print axioms accept144
#print axioms exact144
#print axioms exact145
#print axioms reject145
#print axioms reversed
#print axioms lostMask
#print axioms badMass
#print axioms badDrift
#print axioms noTable
#print axioms misaddressed
#print axioms miscoloured
#print axioms noRate
#print axioms noProduct
#print axioms axisFailure
#print axioms exponentFailure
end C31.C5.Controls
