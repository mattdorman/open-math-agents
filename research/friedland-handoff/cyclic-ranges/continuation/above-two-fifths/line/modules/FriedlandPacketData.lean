import FriedlandBinaryRows
import SectorStarGeometry

/-! Binary word representation of mixed-star normal systems of arbitrary finite sizes. -/

namespace FriedlandPacketChart

open FriedlandBinaryRows

/-- Raw point factors, normal bases, pivot coordinates and coupling tables
for one binary star. Weight words may contain any combination of relations. -/
structure Data where
  b : ℕ
  S : ℕ
  o : ℕ
  e : ℕ
  w : ℕ
  hO : ℕ
  hE : ℕ
  D : ℕ
  bpos : 0 < b
  Dpos : 0 < D
  sample : Fin o ↪ Fin S
  xi : ℕ → ℕ
  eta : ℕ → ℕ
  betaXi : ℕ → ℕ
  sampleExpanded : ℕ → ℕ
  extraExpanded : ℕ → ℕ
  groups : ℕ → ℕ
  commonFree : ℕ → ℕ
  freePos : ℕ → ℕ
  basis : ℕ → ℕ
  column : ℕ → ℕ
  weights : ℕ → ℕ
  charMask : ℕ → ℕ
  tagWeight : ℕ → ℕ

namespace Data

variable (a : Data)

abbrev cols := a.o*a.hO+a.e*a.hE
abbrev localRows := max (a.S+9+a.hO) (a.S+a.hE)
abbrev globalRows := a.w*a.D

def rawIndex (t : ℕ) : ℕ := if h : t<a.o then (a.sample ⟨t,h⟩).val else 0
def tagXi (t : ℕ) : ℕ := if t<a.o then a.xi (a.rawIndex t) else a.betaXi (t-a.o)
def tagExpanded (t : ℕ) : ℕ := if t<a.o then a.sampleExpanded (a.rawIndex t) else a.extraExpanded (t-a.o)
def dimension (t : ℕ) : ℕ := if t<a.o then a.hO else a.hE
def numEq (t : ℕ) : ℕ := if t<a.o then a.S+9 else a.S
def position (t l : ℕ) : ℕ := if t<a.o then a.hO*t+l else a.o*a.hO+a.hE*(t-a.o)+l

/-- Product constraints, the ordinary left arm, and enough coordinate pins
to test independent columns in each local normal chart. -/
def localRow (t i : ℕ) : ℕ :=
  if i<a.S then a.eta i &&& (a.sampleExpanded i ^^^ a.tagExpanded t)
  else if i<a.numEq t then a.eta (a.rawIndex t) &&& a.groups (i-a.S)
  else if i<a.numEq t+a.dimension t then 2^(a.freePos (a.position t (i-a.numEq t)))
  else 0

/-- A row of the three-factor coupling, tested in selected physical coordinates. -/
def globalRow (i : ℕ) : ℕ :=
  let loc := a.commonFree (i%a.D)
  let base := a.column (loc%a.b) &&& a.weights (i/a.D)
  if loc<a.b then base &&& a.charMask (loc%9) else base

end Data

/-- The ten finite identities that link the bit-packed tables to physical
normal equations. The last bound records the common-coordinate selection. -/
structure Readbacks (a : Data) : Prop where
  sampleBits (s : Fin a.S) (j : Fin a.b) :
    bit (a.sampleExpanded s.val) j.val=bit (a.xi s.val) (j.val%9)
  extraBits (e : Fin a.e) (j : Fin a.b) :
    bit (a.extraExpanded e.val) j.val=bit (a.betaXi e.val) (j.val%9)
  groupBits (k : Fin 9) (j : Fin a.b) :
    bit (a.groups k.val) j.val=if k.val=j.val%9 then 1 else 0
  freeBound (t : Fin (a.o+a.e)) (l : Fin (a.dimension t.val)) :
    a.freePos (a.position t.val l.val)<a.b
  basisFree (t : Fin (a.o+a.e)) (l v : Fin (a.dimension t.val)) :
    bit (a.basis (a.position t.val l.val)) (a.freePos (a.position t.val v.val))=if l=v then 1 else 0
  basisKills (t : Fin (a.o+a.e)) (i : Fin (a.numEq t.val)) (l : Fin (a.dimension t.val)) :
    ∑ j : Fin a.b,bit (a.localRow t.val i.val) j.val*bit (a.basis (a.position t.val l.val)) j.val=0
  columnBits (j : Fin a.b) (i : Fin a.cols) : bit (a.column j.val) i.val=bit (a.basis i.val) j.val
  weightBits (t : Fin (a.o+a.e)) (l : Fin (a.dimension t.val)) (w : Fin a.w) :
    bit (a.weights w.val) (a.position t.val l.val)=bit (a.tagWeight t.val) w.val
  charBits (t : Fin (a.o+a.e)) (l : Fin (a.dimension t.val)) (k : Fin 9) :
    bit (a.charMask k.val) (a.position t.val l.val)=bit (a.tagXi t.val) k.val
  commonBound (i : Fin a.D) : a.commonFree i.val<2*a.b

abbrev LocalKernel (a : Data) : Prop :=
  ∀ t : Fin (a.o+a.e), ∀ v : Fin a.b → ZMod 2,
    (∀ i : Fin a.localRows, (∑ j : Fin a.b, bit (a.localRow t.val i.val) j.val*v j)=0) → v=0

abbrev GlobalKernel (a : Data) : Prop :=
  ∀ v : Fin a.cols → ZMod 2,
    (∀ i : Fin a.globalRows, (∑ j : Fin a.cols, bit (a.globalRow i.val) j.val*v j)=0) → v=0

end FriedlandPacketChart
