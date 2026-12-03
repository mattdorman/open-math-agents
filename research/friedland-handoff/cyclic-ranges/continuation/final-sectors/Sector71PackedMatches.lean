import MixedCapData
import Sector71Data
import MixedCapReadTools

/-! The 193 unchanged marked-point systems from the previous cap. -/
namespace FriedlandSector71Packed
open FriedlandMixedReadbacks
set_option maxRecDepth 500000
set_option maxHeartbeats 0

def promote (t : ℕ) := if t<148 then t else t+1
private abbrev MatchRow (old : ℕ) : Prop :=
  ∀ i : Fin 241, FriedlandSector71Data.localRow (promote old) i.val=FriedlandMixedData.localRow old i.val

private theorem match0 : RowBlock MatchRow 0 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match12 : RowBlock MatchRow 12 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match24 : RowBlock MatchRow 24 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match36 : RowBlock MatchRow 36 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match48 : RowBlock MatchRow 48 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match60 : RowBlock MatchRow 60 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match72 : RowBlock MatchRow 72 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match84 : RowBlock MatchRow 84 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match96 : RowBlock MatchRow 96 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match108 : RowBlock MatchRow 108 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match120 : RowBlock MatchRow 120 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match132 : RowBlock MatchRow 132 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match144 : RowBlock MatchRow 144 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match156 : RowBlock MatchRow 156 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match168 : RowBlock MatchRow 168 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match180 : RowBlock MatchRow 180 12 := by
  unfold RowBlock MatchRow
  decide +kernel

private theorem match192 : RowBlock MatchRow 192 1 := by
  unfold RowBlock MatchRow
  decide +kernel

theorem oldRows (t : Fin 193) (i : Fin 241) :
    FriedlandSector71Data.localRow (promote t.val) i.val=FriedlandMixedData.localRow t.val i.val := by
  simpa only [MatchRow,Nat.zero_add] using (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append match0 match12) (rowBlock_append match24 match36)) (rowBlock_append (rowBlock_append match48 match60) (rowBlock_append match72 match84))) (rowBlock_append (rowBlock_append (rowBlock_append match96 match108) (rowBlock_append match120 match132)) (rowBlock_append (rowBlock_append match144 match156) (rowBlock_append match168 match180)))) match192) t i

end FriedlandSector71Packed

#print axioms FriedlandSector71Packed.oldRows
