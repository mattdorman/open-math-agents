import Sector71ReadTools

/-! Binary coordinate, transpose, and pivot comparisons for the mixed cap. -/

namespace FriedlandSector71Readbacks
open FriedlandSector71Data FriedlandBinaryRows

private theorem bitEq {x y i j : ℕ} (e : x.testBit i=y.testBit j) : bit x i=bit y j := by
  simp only [bit,e]

private theorem bitFlag {w j : ℕ} {P : Prop} [Decidable P] (e : w.testBit j=decide P) :
    bit w j=if P then 1 else 0 := by
  by_cases h : P <;> simp [bit,e,h]

private def sampleRawAt (index : ℕ) : Prop := ∀ j : Fin 240,(sampleExpanded index).testBit j.val=(xi index).testBit (j.val%9)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt0 : RowBlock sampleRawAt 0 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt12 : RowBlock sampleRawAt 12 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt24 : RowBlock sampleRawAt 24 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt36 : RowBlock sampleRawAt 36 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt48 : RowBlock sampleRawAt 48 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt60 : RowBlock sampleRawAt 60 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt72 : RowBlock sampleRawAt 72 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt84 : RowBlock sampleRawAt 84 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt96 : RowBlock sampleRawAt 96 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt108 : RowBlock sampleRawAt 108 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt120 : RowBlock sampleRawAt 120 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt132 : RowBlock sampleRawAt 132 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt144 : RowBlock sampleRawAt 144 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt156 : RowBlock sampleRawAt 156 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt168 : RowBlock sampleRawAt 168 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt180 : RowBlock sampleRawAt 180 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt192 : RowBlock sampleRawAt 192 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt204 : RowBlock sampleRawAt 204 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt216 : RowBlock sampleRawAt 216 12 := by
  unfold RowBlock sampleRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem sampleRawAt228 : RowBlock sampleRawAt 228 2 := by
  unfold RowBlock sampleRawAt
  decide +kernel

private theorem sampleRaw (index : Fin 230) : ∀ j : Fin 240,(sampleExpanded index.val).testBit j.val=(xi index.val).testBit (j.val%9) := by
  simpa only [sampleRawAt,Nat.zero_add] using ((rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append sampleRawAt0 sampleRawAt12) (rowBlock_append sampleRawAt24 sampleRawAt36)) (rowBlock_append (rowBlock_append sampleRawAt48 sampleRawAt60) (rowBlock_append sampleRawAt72 sampleRawAt84))) (rowBlock_append (rowBlock_append (rowBlock_append sampleRawAt96 sampleRawAt108) (rowBlock_append sampleRawAt120 sampleRawAt132)) (rowBlock_append (rowBlock_append sampleRawAt144 sampleRawAt156) (rowBlock_append sampleRawAt168 sampleRawAt180)))) (rowBlock_append (rowBlock_append sampleRawAt192 sampleRawAt204) (rowBlock_append sampleRawAt216 sampleRawAt228))) index)

theorem sampleBits (s : Fin 230) (j : Fin 240) :
    bit (sampleExpanded s.val) j.val=bit (xi s.val) (j.val%9) :=
  bitEq (sampleRaw s j)

private def extraRawAt (index : ℕ) : Prop := ∀ j : Fin 240,(extraExpanded index).testBit j.val=(betaXi index).testBit (j.val%9)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem extraRawAt0 : RowBlock extraRawAt 0 10 := by
  unfold RowBlock extraRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem extraRawAt10 : RowBlock extraRawAt 10 10 := by
  unfold RowBlock extraRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem extraRawAt20 : RowBlock extraRawAt 20 10 := by
  unfold RowBlock extraRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem extraRawAt30 : RowBlock extraRawAt 30 10 := by
  unfold RowBlock extraRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem extraRawAt40 : RowBlock extraRawAt 40 5 := by
  unfold RowBlock extraRawAt
  decide +kernel

private theorem extraRaw (index : Fin 45) : ∀ j : Fin 240,(extraExpanded index.val).testBit j.val=(betaXi index.val).testBit (j.val%9) := by
  simpa only [extraRawAt,Nat.zero_add] using ((rowBlock_append (rowBlock_append (rowBlock_append extraRawAt0 extraRawAt10) (rowBlock_append extraRawAt20 extraRawAt30)) extraRawAt40) index)

theorem extraBits (e : Fin 45) (j : Fin 240) :
    bit (extraExpanded e.val) j.val=bit (betaXi e.val) (j.val%9) :=
  bitEq (extraRaw e j)

private def groupRawAt (index : ℕ) : Prop := ∀ j : Fin 240,(groups index).testBit j.val=decide (index=j.val%9)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem groupRawAt0 : RowBlock groupRawAt 0 9 := by
  unfold RowBlock groupRawAt
  decide +kernel

private theorem groupRaw (index : Fin 9) : ∀ j : Fin 240,(groups index.val).testBit j.val=decide (index.val=j.val%9) := by
  simpa only [groupRawAt,Nat.zero_add] using (groupRawAt0 index)

theorem groupBits (k : Fin 9) (j : Fin 240) :
    bit (groups k.val) j.val=if k.val=j.val%9 then 1 else 0 :=
  bitFlag (groupRaw k j)

private def freeRawAt (index : ℕ) : Prop := ∀ l : Fin (dimension index),freePos (position index l.val)<240

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt0 : RowBlock freeRawAt 0 20 := by
  unfold RowBlock freeRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt20 : RowBlock freeRawAt 20 20 := by
  unfold RowBlock freeRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt40 : RowBlock freeRawAt 40 20 := by
  unfold RowBlock freeRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt60 : RowBlock freeRawAt 60 20 := by
  unfold RowBlock freeRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt80 : RowBlock freeRawAt 80 20 := by
  unfold RowBlock freeRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt100 : RowBlock freeRawAt 100 20 := by
  unfold RowBlock freeRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt120 : RowBlock freeRawAt 120 20 := by
  unfold RowBlock freeRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt140 : RowBlock freeRawAt 140 20 := by
  unfold RowBlock freeRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt160 : RowBlock freeRawAt 160 20 := by
  unfold RowBlock freeRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem freeRawAt180 : RowBlock freeRawAt 180 14 := by
  unfold RowBlock freeRawAt
  decide +kernel

private theorem freeRaw (index : Fin 194) : ∀ l : Fin (dimension index.val),freePos (position index.val l.val)<240 := by
  have got : freeRawAt (0+index.val) := (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append freeRawAt0 freeRawAt20) (rowBlock_append freeRawAt40 freeRawAt60)) (rowBlock_append (rowBlock_append freeRawAt80 freeRawAt100) (rowBlock_append freeRawAt120 freeRawAt140))) (rowBlock_append freeRawAt160 freeRawAt180)) index
  rw [Nat.zero_add] at got
  exact got

theorem freeBound (t : Fin 194) (l : Fin (dimension t.val)) :
    freePos (position t.val l.val)<240 := freeRaw t l

private def pivotRawAt (index : ℕ) : Prop := ∀ l v : Fin (dimension index),(basis (position index l.val)).testBit (freePos (position index v.val))=decide (l=v)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt0 : RowBlock pivotRawAt 0 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt12 : RowBlock pivotRawAt 12 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt24 : RowBlock pivotRawAt 24 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt36 : RowBlock pivotRawAt 36 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt48 : RowBlock pivotRawAt 48 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt60 : RowBlock pivotRawAt 60 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt72 : RowBlock pivotRawAt 72 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt84 : RowBlock pivotRawAt 84 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt96 : RowBlock pivotRawAt 96 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt108 : RowBlock pivotRawAt 108 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt120 : RowBlock pivotRawAt 120 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt132 : RowBlock pivotRawAt 132 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt144 : RowBlock pivotRawAt 144 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt156 : RowBlock pivotRawAt 156 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt168 : RowBlock pivotRawAt 168 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt180 : RowBlock pivotRawAt 180 12 := by
  unfold RowBlock pivotRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem pivotRawAt192 : RowBlock pivotRawAt 192 2 := by
  unfold RowBlock pivotRawAt
  decide +kernel

private theorem pivotRaw (index : Fin 194) : ∀ l v : Fin (dimension index.val),(basis (position index.val l.val)).testBit (freePos (position index.val v.val))=decide (l=v) := by
  have got : pivotRawAt (0+index.val) := (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append pivotRawAt0 pivotRawAt12) (rowBlock_append pivotRawAt24 pivotRawAt36)) (rowBlock_append (rowBlock_append pivotRawAt48 pivotRawAt60) (rowBlock_append pivotRawAt72 pivotRawAt84))) (rowBlock_append (rowBlock_append (rowBlock_append pivotRawAt96 pivotRawAt108) (rowBlock_append pivotRawAt120 pivotRawAt132)) (rowBlock_append (rowBlock_append pivotRawAt144 pivotRawAt156) (rowBlock_append pivotRawAt168 pivotRawAt180)))) pivotRawAt192) index
  rw [Nat.zero_add] at got
  exact got

theorem basisFree (t : Fin 194) (l v : Fin (dimension t.val)) :
    bit (basis (position t.val l.val)) (freePos (position t.val v.val))=if l=v then 1 else 0 :=
  bitFlag (pivotRaw t l v)

private def columnRawAt (index : ℕ) : Prop := ∀ i : Fin 748,(column index).testBit i.val=(basis i.val).testBit index

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt0 : RowBlock columnRawAt 0 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt4 : RowBlock columnRawAt 4 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt8 : RowBlock columnRawAt 8 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt12 : RowBlock columnRawAt 12 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt16 : RowBlock columnRawAt 16 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt20 : RowBlock columnRawAt 20 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt24 : RowBlock columnRawAt 24 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt28 : RowBlock columnRawAt 28 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt32 : RowBlock columnRawAt 32 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt36 : RowBlock columnRawAt 36 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt40 : RowBlock columnRawAt 40 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt44 : RowBlock columnRawAt 44 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt48 : RowBlock columnRawAt 48 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt52 : RowBlock columnRawAt 52 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt56 : RowBlock columnRawAt 56 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt60 : RowBlock columnRawAt 60 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt64 : RowBlock columnRawAt 64 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt68 : RowBlock columnRawAt 68 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt72 : RowBlock columnRawAt 72 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt76 : RowBlock columnRawAt 76 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt80 : RowBlock columnRawAt 80 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt84 : RowBlock columnRawAt 84 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt88 : RowBlock columnRawAt 88 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt92 : RowBlock columnRawAt 92 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt96 : RowBlock columnRawAt 96 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt100 : RowBlock columnRawAt 100 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt104 : RowBlock columnRawAt 104 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt108 : RowBlock columnRawAt 108 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt112 : RowBlock columnRawAt 112 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt116 : RowBlock columnRawAt 116 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt120 : RowBlock columnRawAt 120 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt124 : RowBlock columnRawAt 124 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt128 : RowBlock columnRawAt 128 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt132 : RowBlock columnRawAt 132 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt136 : RowBlock columnRawAt 136 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt140 : RowBlock columnRawAt 140 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt144 : RowBlock columnRawAt 144 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt148 : RowBlock columnRawAt 148 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt152 : RowBlock columnRawAt 152 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt156 : RowBlock columnRawAt 156 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt160 : RowBlock columnRawAt 160 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt164 : RowBlock columnRawAt 164 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt168 : RowBlock columnRawAt 168 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt172 : RowBlock columnRawAt 172 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt176 : RowBlock columnRawAt 176 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt180 : RowBlock columnRawAt 180 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt184 : RowBlock columnRawAt 184 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt188 : RowBlock columnRawAt 188 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt192 : RowBlock columnRawAt 192 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt196 : RowBlock columnRawAt 196 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt200 : RowBlock columnRawAt 200 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt204 : RowBlock columnRawAt 204 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt208 : RowBlock columnRawAt 208 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt212 : RowBlock columnRawAt 212 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt216 : RowBlock columnRawAt 216 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt220 : RowBlock columnRawAt 220 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt224 : RowBlock columnRawAt 224 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt228 : RowBlock columnRawAt 228 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt232 : RowBlock columnRawAt 232 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem columnRawAt236 : RowBlock columnRawAt 236 4 := by
  unfold RowBlock columnRawAt
  decide +kernel

private theorem columnRaw (index : Fin 240) : ∀ i : Fin 748,(column index.val).testBit i.val=(basis i.val).testBit index.val := by
  simpa only [columnRawAt,Nat.zero_add] using ((rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append columnRawAt0 columnRawAt4) (rowBlock_append columnRawAt8 columnRawAt12)) (rowBlock_append (rowBlock_append columnRawAt16 columnRawAt20) (rowBlock_append columnRawAt24 columnRawAt28))) (rowBlock_append (rowBlock_append (rowBlock_append columnRawAt32 columnRawAt36) (rowBlock_append columnRawAt40 columnRawAt44)) (rowBlock_append (rowBlock_append columnRawAt48 columnRawAt52) (rowBlock_append columnRawAt56 columnRawAt60)))) (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append columnRawAt64 columnRawAt68) (rowBlock_append columnRawAt72 columnRawAt76)) (rowBlock_append (rowBlock_append columnRawAt80 columnRawAt84) (rowBlock_append columnRawAt88 columnRawAt92))) (rowBlock_append (rowBlock_append (rowBlock_append columnRawAt96 columnRawAt100) (rowBlock_append columnRawAt104 columnRawAt108)) (rowBlock_append (rowBlock_append columnRawAt112 columnRawAt116) (rowBlock_append columnRawAt120 columnRawAt124))))) (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append columnRawAt128 columnRawAt132) (rowBlock_append columnRawAt136 columnRawAt140)) (rowBlock_append (rowBlock_append columnRawAt144 columnRawAt148) (rowBlock_append columnRawAt152 columnRawAt156))) (rowBlock_append (rowBlock_append (rowBlock_append columnRawAt160 columnRawAt164) (rowBlock_append columnRawAt168 columnRawAt172)) (rowBlock_append (rowBlock_append columnRawAt176 columnRawAt180) (rowBlock_append columnRawAt184 columnRawAt188)))) (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append columnRawAt192 columnRawAt196) (rowBlock_append columnRawAt200 columnRawAt204)) (rowBlock_append (rowBlock_append columnRawAt208 columnRawAt212) (rowBlock_append columnRawAt216 columnRawAt220))) (rowBlock_append (rowBlock_append columnRawAt224 columnRawAt228) (rowBlock_append columnRawAt232 columnRawAt236))))) index)

theorem columnBits (j : Fin 240) (i : Fin 748) :
    bit (column j.val) i.val=bit (basis i.val) j.val := bitEq (columnRaw j i)

private def weightRawAt (index : ℕ) : Prop := ∀ (l : Fin (dimension index)) (w : Fin 3),(weights w.val).testBit (position index l.val)=decide (w.val=groupIndex index)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt0 : RowBlock weightRawAt 0 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt16 : RowBlock weightRawAt 16 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt32 : RowBlock weightRawAt 32 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt48 : RowBlock weightRawAt 48 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt64 : RowBlock weightRawAt 64 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt80 : RowBlock weightRawAt 80 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt96 : RowBlock weightRawAt 96 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt112 : RowBlock weightRawAt 112 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt128 : RowBlock weightRawAt 128 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt144 : RowBlock weightRawAt 144 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt160 : RowBlock weightRawAt 160 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt176 : RowBlock weightRawAt 176 16 := by
  unfold RowBlock weightRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem weightRawAt192 : RowBlock weightRawAt 192 2 := by
  unfold RowBlock weightRawAt
  decide +kernel

private theorem weightRaw (index : Fin 194) : ∀ (l : Fin (dimension index.val)) (w : Fin 3),(weights w.val).testBit (position index.val l.val)=decide (w.val=groupIndex index.val) := by
  have got : weightRawAt (0+index.val) := (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append weightRawAt0 weightRawAt16) (rowBlock_append weightRawAt32 weightRawAt48)) (rowBlock_append (rowBlock_append weightRawAt64 weightRawAt80) (rowBlock_append weightRawAt96 weightRawAt112))) (rowBlock_append (rowBlock_append (rowBlock_append weightRawAt128 weightRawAt144) (rowBlock_append weightRawAt160 weightRawAt176)) weightRawAt192)) index
  rw [Nat.zero_add] at got
  exact got

theorem weightBits (t : Fin 194) (l : Fin (dimension t.val)) (w : Fin 3) :
    bit (weights w.val) (position t.val l.val)=if w.val=groupIndex t.val then 1 else 0 :=
  bitFlag (weightRaw t l w)

private def charRawAt (index : ℕ) : Prop := ∀ (l : Fin (dimension index)) (k : Fin 9),(charMask k.val).testBit (position index l.val)=(tagXi index).testBit k.val

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt0 : RowBlock charRawAt 0 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt12 : RowBlock charRawAt 12 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt24 : RowBlock charRawAt 24 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt36 : RowBlock charRawAt 36 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt48 : RowBlock charRawAt 48 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt60 : RowBlock charRawAt 60 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt72 : RowBlock charRawAt 72 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt84 : RowBlock charRawAt 84 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt96 : RowBlock charRawAt 96 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt108 : RowBlock charRawAt 108 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt120 : RowBlock charRawAt 120 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt132 : RowBlock charRawAt 132 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt144 : RowBlock charRawAt 144 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt156 : RowBlock charRawAt 156 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt168 : RowBlock charRawAt 168 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt180 : RowBlock charRawAt 180 12 := by
  unfold RowBlock charRawAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem charRawAt192 : RowBlock charRawAt 192 2 := by
  unfold RowBlock charRawAt
  decide +kernel

private theorem charRaw (index : Fin 194) : ∀ (l : Fin (dimension index.val)) (k : Fin 9),(charMask k.val).testBit (position index.val l.val)=(tagXi index.val).testBit k.val := by
  have got : charRawAt (0+index.val) := (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append charRawAt0 charRawAt12) (rowBlock_append charRawAt24 charRawAt36)) (rowBlock_append (rowBlock_append charRawAt48 charRawAt60) (rowBlock_append charRawAt72 charRawAt84))) (rowBlock_append (rowBlock_append (rowBlock_append charRawAt96 charRawAt108) (rowBlock_append charRawAt120 charRawAt132)) (rowBlock_append (rowBlock_append charRawAt144 charRawAt156) (rowBlock_append charRawAt168 charRawAt180)))) charRawAt192) index
  rw [Nat.zero_add] at got
  exact got

theorem charBits (t : Fin 194) (l : Fin (dimension t.val)) (k : Fin 9) :
    bit (charMask k.val) (position t.val l.val)=bit (tagXi t.val) k.val :=
  bitEq (charRaw t l k)

theorem commonBound (i : Fin 250) : commonFree i.val<480 :=
  (show ∀ t : Fin 250,commonFree t.val<480 by decide +kernel) i

end FriedlandSector71Readbacks

#print axioms FriedlandSector71Readbacks.sampleBits
#print axioms FriedlandSector71Readbacks.extraBits
#print axioms FriedlandSector71Readbacks.groupBits
#print axioms FriedlandSector71Readbacks.freeBound
#print axioms FriedlandSector71Readbacks.basisFree
#print axioms FriedlandSector71Readbacks.columnBits
#print axioms FriedlandSector71Readbacks.weightBits
#print axioms FriedlandSector71Readbacks.charBits
#print axioms FriedlandSector71Readbacks.commonBound
