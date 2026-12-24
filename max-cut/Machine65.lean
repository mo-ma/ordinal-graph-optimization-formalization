import Std

/-! Executable definitions shared by the checker and its soundness proof.
This module has no mathematical or noncomputable dependencies. -/
set_option autoImplicit false
namespace OrdinalMaxCut.Blocks

abbrev MBlock := Bool × Fin 4
abbrev S65 : Nat := 124800 * 2^22

def sumFour (u : Fin 4 → Int) := u 0 + u 1 + u 2 + u 3
def idx (i j : MBlock) : Fin 7 :=
  if i.1 then (if j.1 then 0 else 1) else (if j.1 then 2 else 3)

def tag (i j : MBlock) : Fin 7 :=
  if i.1 = j.1 then (if i.1 then 4 else 5) else 6

abbrev GridPt := Fin 4 → Nat
structure Band where
  lo : Nat
  hi : Nat
  l : Fin 7 → Int
  u : Fin 7 → Int

def scaleQ (f : Band) : Nat := 1300000000 * (f.hi - f.lo)

def tier (s : Fin 4) : Int :=
  if s = 0 then 253 * 39 * 8388608 else if s = 1 then 71 * 195 * 8388608 else
  if s = 2 then 11339 * 8388608 else 27349 * 8388608

def mb (x : GridPt) (i : MBlock) : Int :=
  if i.1 then (x i.2 : Int) else tier i.2 - (x i.2 : Int)

def mq (f : Band) (x : GridPt) (j : Fin 7) : Int :=
  let a : Int := (sumFour (fun i => (x i : Int)))
  (f.hi - a) * f.l j + (a - f.lo) * f.u j

abbrev Node65 := Option MBlock
abbrev Coef := Node65 → Node65 → Int
abbrev Vec := Vector Int 81

def num65 : Node65 → Nat
  | none => 8
  | some i => (if i.1 then 0 else 4) + i.2.val

def pos65 (i j : Node65) : Fin 81 :=
  ⟨num65 i * 9 + num65 j, by
    have h (x : Node65) : num65 x ≤ 8 := by
      rcases x with _|⟨b,k⟩
      · decide
      · cases b <;> simp [num65] <;> omega
    have hi := h i
    have hj := h j
    omega⟩

def read65 (a : Vec) (i j : Node65) : Int := a[(pos65 i j).val]
def add65 (a : Vec) (i j : Node65) (v : Int) : Vec :=
  a.set (pos65 i j).val (read65 a i j + v)

inductive Gen65
  | tri (i j k : Node65)
  | ord (i j : MBlock)
  deriving Inhabited

def step65 (a : Vec) (w : Gen65 × Nat) : Vec :=
  let n := (w.2 : Int)
  match w.1 with
  | .tri i j k => add65 (add65 (add65 a i k n) k j n) i j (-n)
  | .ord i j => if i.2 < j.2 then add65 (add65 a (some i) none n) (some j) none (-n)
                else a

def buildVec (ws : List (Gen65 × Nat)) := ws.foldl step65 (Vector.replicate 81 0)


def ns65 : List Node65 :=
  [none, some (true,0), some (true,1), some (true,2), some (true,3),
    some (false,0), some (false,1), some (false,2), some (false,3)]

def coneCheck (c : Coef) (scale den : Nat) (ws : List (Gen65 × Nat)) : Bool :=
  let v := buildVec ws
  decide (0 < den) && ns65.all (fun i => ns65.all (fun j =>
    decide (num65 i ≤ num65 j →
      (read65 v i j + read65 v j i) * (scale : Int) ≤ 2 * (den : Int) * c i j)))

abbrev K65 : Nat := 2734900
abbrev U65 : Nat := 1300000000
def kh (i : MBlock) : Int :=
  if i.2.val = 0 then 40 else if i.2.val = 1 then 23 else if i.2.val = 2 then 15 else 0
def kk (i : MBlock) : Int :=
  if i.2.val = 0 then 1367450 else if i.2.val = 1 then 4211746 else
  if i.2.val = 2 then 4457887 else 1766263
def target65 (i j : MBlock) : Int :=
  2 * (812500 * (40 * (kh i + kh j) - 2 * kh i * kh j) -
    (if i.1 = j.1 then 0 else 840000000))
def ib (e : Bool) : Int := if e then 1 else 0
def radI (e : Bool) (i : MBlock) : Fin 7 :=
  if e then (if i.1 then 0 else 1) else (if i.1 then 2 else 3)
structure FastPt where
  b : MBlock → Int
  q : Fin 7 → Int
  drift : Int

@[noinline] def pack65 (a b : Vector Int 4) (q : Vector Int 7) (d : Int) : FastPt :=
  ⟨fun i => if i.1 then a[i.2.val] else b[i.2.val], fun j => q[j.val], d⟩

def prepare (f : Band) (e : Bool) (x : GridPt) : FastPt :=
  let a := Vector.ofFn fun i => mb x (true,i)
  let b := Vector.ofFn fun i => mb x (false,i)
  pack65 a b (Vector.ofFn (mq f x))
    (ib e * S65 * K65 - sumFour (fun i => a[i.val] * kk (true,i)))

def intPair (f : Band) (e : Bool) (u v w z : FastPt) : Coef
  | none, none => 0
  | some i, none | none, some i =>
    2 * (S65 : Int)^2 * K65 * (u.b i * v.q (radI e i) + v.b i * u.q (radI e i))
  | some i, some j =>
    (u.b i * v.b j + v.b i * u.b j) *
    (target65 i j * (f.hi - f.lo : Nat) * K65 * S65 -
      (kk i * (w.q (idx i j) + z.q (idx i j)) +
       kk j * (w.q (idx j i) + z.q (idx j i))) * S65 +
      w.drift * z.q (tag i j) + z.drift * w.q (tag i j))

def huge (f : Band) := S65^3 * K65 * scaleQ f

def six65 (f : Band) (e : Bool) (a b c d : FastPt) : Coef :=
  fun i j =>
    intPair f e a b c d i j + intPair f e a c b d i j + intPair f e a d b c i j +
    intPair f e b c a d i j + intPair f e b d a c i j + intPair f e c d a b i j

def test65 (f : Band) (e : Bool) (a b c d : GridPt) (den : Nat) (terms : List (Gen65 × Nat)) :=
  let p := prepare f e
  coneCheck (six65 f e (p a) (p b) (p c) (p d)) (48 * huge f) (den * 2^48) terms

@[inline] def digit65 (s : ByteArray) (p : Nat) : Nat :=
  if hp : p < s.size then s[p].toNat - 35 else 0
@[inline] def two65 (s : ByteArray) (p : Nat) : Nat :=
  digit65 s p + 64 * digit65 s (p+1)
@[inline] def three65 (s : ByteArray) (p : Nat) : Nat :=
  two65 s p + 4096 * digit65 s (p+2)
@[inline] def four65 (s : ByteArray) (p : Nat) : Nat :=
  two65 s p + 4096 * two65 s (p+2)
@[inline] def seven65 (s : ByteArray) (p : Nat) : Nat :=
  four65 s p + 16777216 * three65 s (p+4)
@[inline] def eight65 (s : ByteArray) (p : Nat) : Nat :=
  four65 s p + 16777216 * four65 s (p+4)

structure Page65 where
  src : ByteArray
  nRoots : Nat
  nControls : Nat
  keys : Nat
  terms : Nat
  refs : Nat
  forest : Nat

def page65 (s : String) : Page65 :=
  let t := s.toUTF8
  let keys := 20 + 28 * four65 t 0
  let terms := keys + 15 * four65 t 8
  let refs := terms + 10 * four65 t 12
  let forest := refs + 3 * four65 t 16
  ⟨t, four65 t 4, four65 t 8, keys, terms, refs, forest⟩

def readPt (p : Page65) (i : Nat) : GridPt :=
  fun j => seven65 p.src (20 + 28*i + 7*j.val)

def readKey (p : Page65) (i : Nat) : Bool × Nat × Nat × Nat × Nat :=
  let off := p.keys + 15 * i
  let s := p.src
  (digit65 s off == 1, two65 s (off+1), two65 s (off+3), two65 s (off+5), two65 s (off+7))

def readBlock (n : Nat) : MBlock := (decide (n < 4), ⟨n%4, Nat.mod_lt _ (by decide)⟩)
def readNode (n : Nat) : Node65 := if n = 8 then none else some (readBlock n)

def readGen (g : Nat) : Gen65 :=
  if g < 729 then .tri (readNode (g/81)) (readNode (g/9%9)) (readNode (g%9))
  else .ord (readBlock ((g-729)/9)) (readBlock ((g-729)%9))

def readWeights (p : Page65) (i : Nat) : List (Gen65 × Nat) :=
  let off := p.keys + 15 * i
  let start := p.terms + 10 * four65 p.src (off+11)
  (List.range (digit65 p.src (off+10))).map fun j =>
    let a := start + 10*j
    (readGen (two65 p.src a), eight65 p.src (a+2))

def readDen (p : Page65) (i : Nat) : Nat := digit65 p.src (p.keys + 15 * i + 9)
def readRef (p : Page65) (i : Nat) : Nat := three65 p.src (p.refs + 3 * i)

def checkControl (f : Band) (p : Page65) (i : Nat) : Bool :=
  let (e,a,b,c,d) := readKey p i
  test65 f e (readPt p a) (readPt p b) (readPt p c) (readPt p d)
    (readDen p i) (readWeights p i)

def checkAll (f : Band) (p : Page65) : Bool :=
  (List.range p.nControls).all (checkControl f p)

end OrdinalMaxCut.Blocks
