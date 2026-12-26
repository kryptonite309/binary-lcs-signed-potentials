module
public import Init
@[expose] public section
namespace C31
set_option autoImplicit false
abbrev Bit := Fin 2
abbrev Bits := List Bit
abbrev Digit := Bit × Bool
abbrev Arm := List Digit
abbrev State := Arm × Arm

def eqB (u v : Bit) : Bool := decide (u = v)
def letter (b : Bool) : Nat := if b then 1 else 0
def enter (u v : Bit) (b c : Bool) := (!b && (c || eqB u v))
def save (u v : Bit) (b c : Bool) := (!c && (b || eqB u v))
def row (u : Bit) : Arm → Bool → Bool × Arm
  | [], c => (c,[])
  | (v,b)::t, c =>
    let (r,out) := row u t c
    (enter u v b r, (v,save u v b r)::out)
def adv (w : Nat) (s : State) (u : Bit) (c : Bool) : Bool × State :=
  let (d,t) := row u s.2 c
  (d, (((u,d)::s.1).take w,t))
def seed (w : Nat) : State :=
  (List.replicate w (0,true),List.replicate w (0,true))
def pad (w : Nat) : Bits := List.replicate w 0

end C31

/- Executable finite inequalities. No real arithmetic or external numerical data
   are accessed by these definitions. The table may have arbitrary contents. -/
namespace C31
set_option autoImplicit false
structure Book where
  w : Nat
  X : Nat
  Y : Nat
  D : Nat
  M : Nat
  rates : Bits → Bit → Nat × Nat
  read : State → Option Int

namespace Book
variable (b : Book)

def P (s : State) := (b.read s).getD 0
def seen (s : State) : Bool := (b.read s).isSome
def pay (s : State) (u : Bit) := b.rates (s.1.map Prod.fst) u
def num (r : Nat × Nat) (d : Bool) := b.X*r.1*(if d then b.Y else b.D)
def den (r : Nat × Nat) := b.D*r.2*b.D
def qualify (r : Nat × Nat) : Bool :=
  decide (0 < r.1 ∧ 0 < r.2 ∧ 100*b.X*r.1 ≤ 99*b.D*r.2)
def assess (s : State) (u : Bit) (c : Bool) : Bool × Int :=
  let (d,t) := adv b.w s u c
  let z := b.pay s u
  let v := b.read t
  let p := (b.num z d : Int)*v.getD 0
  let q := (b.den z : Int)
  let k := (p+q-1)/q
  (v.isSome && decide (p ≤ q*k),k)

def endpoints (s : State) (u : Bit) : Bool × Int :=
  let a := b.assess s u false
  let d := b.assess s u true
  (b.qualify (b.pay s u) && a.1 && d.1, max a.2 d.2)

def side (s : State) : Bool × Int :=
  let a := b.endpoints s 0
  let d := b.endpoints s 1
  let i := b.pay s 0
  let j := b.pay s 1
  (a.1 && d.1 && decide (i.1*j.1 = i.2*j.2), a.2+d.2)

def check (s : State) : Bool :=
  let a := b.side s
  let d := b.side s.swap
  let l := b.P s
  let r := b.P s.swap
  b.seen s.swap && a.1 && d.1 &&
    decide (l ≤ (b.M:Int) ∧ 1 ≤ l+r ∧ a.2+d.2 ≤ 2*(l+r))

def start (p q : Nat) : Bool :=
  b.seen (seed b.w) &&
    decide (0 < b.X ∧ 0 < b.D ∧ b.D < b.Y ∧ 0 < q ∧
      b.D^(2*q)*b.D^p < b.X^(2*q)*b.Y^p)
end Book
end C31

namespace C31
set_option autoImplicit false

structure Atlas where
  w : Nat
  X : Nat
  Y : Nat
  D : Nat
  M : Nat
  rates : Bits → Bit → Nat × Nat
  n : Nat
  atRow : Nat → Bool → State
  hint : State → Nat × Bool
  value : Nat → Int

namespace Atlas
variable (a : Atlas)
def read (s : State) : Option Int :=
  let (i,c) := a.hint s
  if i < a.n then
    if a.atRow i c = s then some (a.value i) else none
  else none
def book : Book := ⟨a.w,a.X,a.Y,a.D,a.M,a.rates,a.read⟩
def one (i : Nat) : Bool :=
  a.book.check (a.atRow i false) && a.book.check (a.atRow i true)
def group (i len : Nat) := (List.range len).all (fun j => a.one (i+j))
def sectionOK (i len : Nat) := (List.range ((len+255)/256)).all (fun j =>
  a.group (i+j*256) (min (len-j*256) 256))
def Span (i j : Nat) := ∀ k, i ≤ k → k < j → a.one k
end Atlas

namespace Pack
abbrev Data := Array String
@[inline] def digit (s : String) (i : Nat) : Nat :=
  if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then
    (s.getUTF8Byte ⟨i⟩ h).toNat - 48
  else 0
@[inline] def chunk (s : String) (i : Nat) : Nat :=
  (((((digit s i*64 + digit s (i+1))*64 + digit s (i+2))*64 +
     digit s (i+3))*64 + digit s (i+4))*64 + digit s (i+5))
def page (p : Data) (i : Nat) := p.getD (i >>> 13) ""
def offset (p : Data) (i : Nat) := chunk (page p i) ((i &&& 8191)*6)
def key (p : Data) (i : Nat) := chunk (page p i) ((i &&& 8191)*11)
def value (p : Data) (i : Nat) : Int :=
  let s := page p i
  let k := (i &&& 8191)*11+6
  let v := (((digit s k*64 + digit s (k+1))*64 + digit s (k+2))*64 +
     digit s (k+3))*64 + digit s (k+4)
  Int.ofNat v-536870912
def which (p : Data) (target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo ≥ hi then lo else
    let j := (lo+hi) >>> 1
    if key p j < target then which p target n (j+1) hi
    else which p target n lo j
def arm (flip : Bool) : Nat → Nat → Arm
  | 0, _ => []
  | w+1, s =>
    let a := ((s &&& 2) != 0) != flip
    ((if a then 1 else 0),(s &&& 1) != 0) :: arm flip w (s >>> 2)
def tint (l : Bits) : Bit := l.headD 0
def inv (a : Arm) := ((a.headD (0,false)).1 != 0)
def signs (s : Bits) : Nat :=
  match s with
  | [] => 0
  | u::t => (if u=0 then 0 else 1) + 2*signs t
def encode (flip : Bool) : Arm → Nat
  | [] => 0
  | (u,d)::xs => (if (u != 0) != flip then 2 else 0) +
     (if d then 1 else 0) + 4*encode flip xs
def price (h : Nat) (D : Nat) (z : Array Nat) (v : Bits) (u : Bit) : Nat × Nat :=
  let t := tint v
  let i := signs ((v.tail.take (h-1)).map (fun b => if b=t then 0 else 1))
  let p := z.getD i 0
  if u=t then (p,D) else (D,p)

def make (w h n X Y D : Nat) (z : Array Nat) (p offsets : Data) : Atlas :=
  let split := w*2
  let mask := (1 <<< split)-1
  let atRow := fun i b =>
    let k := key p i
    (arm b w (k >>> split),arm b w (k &&& mask))
  let hint := fun (s : State) =>
    let b := inv s.1
    let k := (encode b s.1 <<< split) + encode b s.2
    let j := k >>> 9
    (which p k 11 (offset offsets j) (offset offsets (j+1)),b)
  ⟨w,X,Y,D,536870912,price h D z,n,atRow,hint,value p⟩

end Pack
end C31
