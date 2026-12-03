import Sector71ReadTools
import MixedCapParity

/-! Orthogonality of every row to each proposed local null vector. -/

namespace FriedlandSector71Readbacks
open FriedlandSector71Data FriedlandBinaryRows

open FriedlandMixedReadbacks (dotOk dot_sound)

private def localBatch (t : ℕ) : Bool :=
  (List.range (dimension t)).all (fun l =>
    (List.range (numEq t)).all (fun i => dotOk (localRow t i) (basis (position t l))))

private def localPassAt (index : ℕ) : Prop := localBatch index=true

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt0 : RowBlock localPassAt 0 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt4 : RowBlock localPassAt 4 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt8 : RowBlock localPassAt 8 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt12 : RowBlock localPassAt 12 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt16 : RowBlock localPassAt 16 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt20 : RowBlock localPassAt 20 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt24 : RowBlock localPassAt 24 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt28 : RowBlock localPassAt 28 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt32 : RowBlock localPassAt 32 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt36 : RowBlock localPassAt 36 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt40 : RowBlock localPassAt 40 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt44 : RowBlock localPassAt 44 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt48 : RowBlock localPassAt 48 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt52 : RowBlock localPassAt 52 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt56 : RowBlock localPassAt 56 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt60 : RowBlock localPassAt 60 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt64 : RowBlock localPassAt 64 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt68 : RowBlock localPassAt 68 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt72 : RowBlock localPassAt 72 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt76 : RowBlock localPassAt 76 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt80 : RowBlock localPassAt 80 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt84 : RowBlock localPassAt 84 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt88 : RowBlock localPassAt 88 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt92 : RowBlock localPassAt 92 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt96 : RowBlock localPassAt 96 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt100 : RowBlock localPassAt 100 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt104 : RowBlock localPassAt 104 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt108 : RowBlock localPassAt 108 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt112 : RowBlock localPassAt 112 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt116 : RowBlock localPassAt 116 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt120 : RowBlock localPassAt 120 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt124 : RowBlock localPassAt 124 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt128 : RowBlock localPassAt 128 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt132 : RowBlock localPassAt 132 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt136 : RowBlock localPassAt 136 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt140 : RowBlock localPassAt 140 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt144 : RowBlock localPassAt 144 4 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt148 : RowBlock localPassAt 148 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt149 : RowBlock localPassAt 149 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt150 : RowBlock localPassAt 150 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt151 : RowBlock localPassAt 151 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt152 : RowBlock localPassAt 152 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt153 : RowBlock localPassAt 153 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt154 : RowBlock localPassAt 154 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt155 : RowBlock localPassAt 155 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt156 : RowBlock localPassAt 156 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt157 : RowBlock localPassAt 157 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt158 : RowBlock localPassAt 158 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt159 : RowBlock localPassAt 159 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt160 : RowBlock localPassAt 160 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt161 : RowBlock localPassAt 161 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt162 : RowBlock localPassAt 162 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt163 : RowBlock localPassAt 163 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt164 : RowBlock localPassAt 164 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt165 : RowBlock localPassAt 165 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt166 : RowBlock localPassAt 166 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt167 : RowBlock localPassAt 167 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt168 : RowBlock localPassAt 168 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt169 : RowBlock localPassAt 169 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt170 : RowBlock localPassAt 170 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt171 : RowBlock localPassAt 171 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt172 : RowBlock localPassAt 172 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt173 : RowBlock localPassAt 173 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt174 : RowBlock localPassAt 174 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt175 : RowBlock localPassAt 175 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt176 : RowBlock localPassAt 176 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt177 : RowBlock localPassAt 177 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt178 : RowBlock localPassAt 178 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt179 : RowBlock localPassAt 179 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt180 : RowBlock localPassAt 180 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt181 : RowBlock localPassAt 181 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt182 : RowBlock localPassAt 182 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt183 : RowBlock localPassAt 183 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt184 : RowBlock localPassAt 184 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt185 : RowBlock localPassAt 185 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt186 : RowBlock localPassAt 186 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt187 : RowBlock localPassAt 187 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt188 : RowBlock localPassAt 188 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt189 : RowBlock localPassAt 189 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt190 : RowBlock localPassAt 190 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt191 : RowBlock localPassAt 191 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt192 : RowBlock localPassAt 192 1 := by
  unfold RowBlock localPassAt
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem localPassAt193 : RowBlock localPassAt 193 1 := by
  unfold RowBlock localPassAt
  decide +kernel

private theorem localPass (index : Fin 194) : localBatch index.val=true := by
  simpa only [localPassAt,Nat.zero_add] using ((rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append localPassAt0 localPassAt4) (rowBlock_append localPassAt8 localPassAt12)) (rowBlock_append (rowBlock_append localPassAt16 localPassAt20) (rowBlock_append localPassAt24 localPassAt28))) (rowBlock_append (rowBlock_append (rowBlock_append localPassAt32 localPassAt36) (rowBlock_append localPassAt40 localPassAt44)) (rowBlock_append (rowBlock_append localPassAt48 localPassAt52) (rowBlock_append localPassAt56 localPassAt60)))) (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append localPassAt64 localPassAt68) (rowBlock_append localPassAt72 localPassAt76)) (rowBlock_append (rowBlock_append localPassAt80 localPassAt84) (rowBlock_append localPassAt88 localPassAt92))) (rowBlock_append (rowBlock_append (rowBlock_append localPassAt96 localPassAt100) (rowBlock_append localPassAt104 localPassAt108)) (rowBlock_append (rowBlock_append localPassAt112 localPassAt116) (rowBlock_append localPassAt120 localPassAt124))))) (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append localPassAt128 localPassAt132) (rowBlock_append localPassAt136 localPassAt140)) (rowBlock_append (rowBlock_append localPassAt144 localPassAt148) (rowBlock_append localPassAt149 localPassAt150))) (rowBlock_append (rowBlock_append (rowBlock_append localPassAt151 localPassAt152) (rowBlock_append localPassAt153 localPassAt154)) (rowBlock_append (rowBlock_append localPassAt155 localPassAt156) (rowBlock_append localPassAt157 localPassAt158)))) (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append localPassAt159 localPassAt160) (rowBlock_append localPassAt161 localPassAt162)) (rowBlock_append (rowBlock_append localPassAt163 localPassAt164) (rowBlock_append localPassAt165 localPassAt166))) (rowBlock_append (rowBlock_append (rowBlock_append localPassAt167 localPassAt168) (rowBlock_append localPassAt169 localPassAt170)) (rowBlock_append (rowBlock_append localPassAt171 localPassAt172) (rowBlock_append localPassAt173 localPassAt174)))))) (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append (rowBlock_append localPassAt175 localPassAt176) (rowBlock_append localPassAt177 localPassAt178)) (rowBlock_append (rowBlock_append localPassAt179 localPassAt180) (rowBlock_append localPassAt181 localPassAt182))) (rowBlock_append (rowBlock_append (rowBlock_append localPassAt183 localPassAt184) (rowBlock_append localPassAt185 localPassAt186)) (rowBlock_append (rowBlock_append localPassAt187 localPassAt188) (rowBlock_append localPassAt189 localPassAt190)))) (rowBlock_append (rowBlock_append localPassAt191 localPassAt192) localPassAt193))) index)

theorem basisKills (t : Fin 194) (i : Fin (numEq t.val)) (l : Fin (dimension t.val)) :
    (∑ j : Fin 240,bit (localRow t.val i.val) j.val * bit (basis (position t.val l.val)) j.val)=0 := by
  have ok := localPass t
  unfold localBatch at ok
  have atBasis := (List.all_eq_true.mp ok) l.val (List.mem_range.mpr l.isLt)
  exact dot_sound ((List.all_eq_true.mp atBasis) i.val (List.mem_range.mpr i.isLt))


end FriedlandSector71Readbacks

#print axioms FriedlandSector71Readbacks.basisKills
