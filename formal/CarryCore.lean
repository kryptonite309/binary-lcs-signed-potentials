module
public import GridCore
@[expose] public section
namespace C31
set_option autoImplicit false

/-- One key per visible arm pair, four signed potentials for the
    two absolute responses, stored in the first arm's local order. -/
structure Carry where
  w : Nat
  X : Nat
  Y : Nat
  D : Nat
  M : Nat
  n : Nat
  rates : Bits → Bit → Nat × Nat
  atRow : Nat → Bool → State
  hint : State → Nat × Bool
  value : Nat → Nat → Int

namespace Carry
abbrev Code := Bool × Bool
abbrev Rate := Nat × Nat

/-- Internally the bits refer to absolute letters zero and one. -/
def column (s : State) (m : Code) : Nat :=
  if (s.1.headD (0,false)).1 = 0 then m.1.toNat + 2*m.2.toNat
  else m.2.toNat + 2*m.1.toNat

def moved (d : Digit) (m : Code) : Code :=
  (enter 0 d.1 d.2 m.1,enter 1 d.1 d.2 m.2)

def all4 (f : Code → Bool) :=
  f (false,false) && f (true,false) && f (false,true) && f (true,true)

structure Quad where
  ff : Int
  tf : Int
  ft : Int
  tt : Int

def tab (f : Code → Int) : Quad :=
  ⟨f (false,false),f (true,false),f (false,true),f (true,true)⟩

def Quad.get (q : Quad) (m : Code) : Int :=
  if m.2 then (if m.1 then q.tt else q.ft) else (if m.1 then q.tf else q.ff)

structure Fees where
  lo : Rate
  hi : Rate

/-- One common denominator for the two quoted prices, before the
    equiprobable average. The two rates need not already be reduced. -/
def Fees.den (p : Fees) (D : Nat) : Nat := D*D*p.lo.2*p.hi.2
def Fees.num (p : Fees) (X Y D : Nat) (u : Bit) (d : Bool) : Nat :=
  X * (if u = 0 then p.lo.1*p.hi.2 else p.hi.1*p.lo.2) * (if d then Y else D)

def qualified (X D : Nat) (p : Rate) : Bool :=
  decide (0 < p.1 ∧ 0 < p.2 ∧ 100*X*p.1 ≤ 99*D*p.2)

def Fees.ok (p : Fees) (X D : Nat) : Bool :=
  qualified X D p.lo && qualified X D p.hi &&
    decide (p.lo.1*p.hi.1 = p.lo.2*p.hi.2)

structure Leaf where
  ok : Bool
  num : Quad

/-- The four possible (letter,input) successors are shared by all
    sixteen choices of the pair of masks. -/
structure Side where
  ok : Bool
  den : Nat
  cur : Quad
  zf : Quad
  zt : Quad
  ofa : Quad
  ot : Quad

def Side.amount (v : Side) (m n : Code) : Int :=
  (if n.1 then v.zt else v.zf).get m + (if n.2 then v.ot else v.ofa).get m

def pair (M : Nat) (l r : Side) (m n : Code) : Bool :=
  let p := l.cur.get m
  let q := r.cur.get n
  decide (p ≤ (M:Int) ∧ q ≤ (M:Int) ∧ 1 ≤ p+q ∧
    l.amount m n * (r.den:Int) + r.amount n m * (l.den:Int) ≤ 2*(p+q)*l.den*r.den)

variable (a : Carry)

/-- The decoded state must agree in both arms, including every digit.
    Search hints and any proposed order are untrusted. -/
def lookup (s : State) : Option Nat :=
  let (i,c) := a.hint s
  if i < a.n then
    if a.atRow i c = s then some i else none
  else none

def seen (s : State) := (a.lookup s).isSome

def P (s : State) (m : Code) : Int :=
  a.value ((a.lookup s).getD 0) (column s m)

def fees (s : State) : Fees :=
  let b := s.1.map Prod.fst
  ⟨a.rates b 0,a.rates b 1⟩

def leaf (s : State) (d : Digit) (p : Fees) (u : Bit) (c : Bool) : Leaf :=
  let z := adv a.w s u c
  let index := a.lookup z.2
  let i := index.getD 0
  let mult : Int := p.num a.X a.Y a.D u z.1
  ⟨index.isSome,tab (fun m => mult * a.value i (column z.2 (moved d m)))⟩

def side (s : State) : Side :=
  let ix := a.lookup s
  let i := ix.getD 0
  let d := s.1.getD (a.w-1) (0,false)
  let p := a.fees s
  let u := a.leaf s d p 0 false
  let v := a.leaf s d p 0 true
  let b := a.leaf s d p 1 false
  let c := a.leaf s d p 1 true
  ⟨ix.isSome && p.ok a.X a.D && u.ok && v.ok && b.ok && c.ok,
    p.den a.D,tab (fun m => a.value i (column s m)),u.num,v.num,b.num,c.num⟩

def inspect (s : State) : Bool :=
  let l := a.side s
  let r := a.side s.swap
  l.ok && r.ok && all4 (fun m => all4 (fun n => pair a.M l r m n))

/-- Reuse a strictly earlier transposed row only after exact decoding.
    The soundness proof descends in the index, without assuming that a
    supplied lookup is injective or sorted. -/
def orient (i : Nat) (c : Bool) : Bool :=
  let s := a.atRow i c
  let (j,b) := a.hint s.swap
  if j < i && a.atRow j b == s.swap then true else a.inspect s

def one (i : Nat) := a.orient i false && a.orient i true
def group (i len : Nat) := (List.range len).all (fun j => a.one (i+j))
def sectionOK (i len : Nat) := (List.range ((len+255)/256)).all (fun j =>
  a.group (i+j*256) (min (len-j*256) 256))
def Span (i j : Nat) := ∀ k, i ≤ k → k < j → a.one k

def start (p q : Nat) : Bool :=
  a.seen (seed a.w) &&
    decide (0 < a.w ∧ 0 < a.X ∧ 0 < a.D ∧ a.D < a.Y ∧ 0 < q ∧
      a.D^(2*q)*a.D^p < a.X^(2*q)*a.Y^p)
end Carry

namespace CarryPack
open Pack
def key4 (p : Data) (i : Nat) := chunk (page p i) ((i &&& 8191)*26)
def which4 (p : Data) (target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo ≥ hi then lo else
    let j := (lo+hi) >>> 1
    if key4 p j < target then which4 p target n (j+1) hi
    else which4 p target n lo j

def value4 (p : Data) (i c : Nat) : Int :=
  let s := page p i
  let k := (i &&& 8191)*26+6+c*5
  let v := (((digit s k*64 + digit s (k+1))*64 + digit s (k+2))*64 +
     digit s (k+3))*64 + digit s (k+4)
  Int.ofNat v-536870912

def make (w h n X Y D : Nat) (z : Array Nat) (p offsets : Data) : Carry :=
  let split := w*2
  let mask := (1 <<< split)-1
  let atRow := fun i b =>
    let k := key4 p i
    (arm b w (k >>> split),arm b w (k &&& mask))
  let hint := fun (s : State) =>
    let b := inv s.1
    let k := (encode b s.1 <<< split) + encode b s.2
    let j := k >>> 9
    (which4 p k 11 (offset offsets j) (offset offsets (j+1)),b)
  ⟨w,X,Y,D,536870912,n,price h D z,atRow,hint,value4 p⟩
end CarryPack
end C31
