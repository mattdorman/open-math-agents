import Sector71Readbacks
import FriedlandSector71Ranks
import SectorStarCap

/-! A single already-verified mixed packet saturates an exact two-period cap. -/

namespace FriedlandSaturatedCap

open FriedlandPeriodCore CriticalAugmented

private theorem sum_supported {I J V : Type*} [Fintype I] [Fintype J] [AddCommMonoid V]
    (emb : I ↪ J) (f : J → V) (outside : ∀ j, (¬∃ i,emb i=j) → f j=0) :
    ∑ j,f j=∑ i,f (emb i) := by
  classical
  calc
    ∑ j,f j=∑ j ∈ Finset.univ.map emb,f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ miss
      apply outside j
      rintro ⟨i,rfl⟩
      exact miss (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    _ = _ := Finset.sum_map _ _ _

/-- A subset of marks on which each old weight row is constant admits an ordinary
one-relation packet. Zero extension supplies all the equations at discarded labels. -/
theorem restrict_packet {K A B P O E O' E' W : Type*} [Field K] [Fintype A] [Fintype B]
    [Fintype O] [Fintype E] [Fintype O'] [Fintype E']
    (label : O → P) (wt : Matrix W (O ⊕ E) K)
    (x : P → A → K) (y : P → B → K) (extra : E → A → K)
    (oi : O' ↪ O) (ei : E' ↪ E) (value : W → K)
    (constant : ∀ w t,wt w (oi.sumMap ei t)=value w)
    (good : FriedlandMixedCap.Kernel label wt x y extra) :
    FriedlandMixedCap.Kernel (label ∘ oi) (fun (_ : Fin 1) (_ : O' ⊕ E') => (1:K))
      x y (extra ∘ ei) := by
  classical
  intro F outer left right other sums
  let em := oi.sumMap ei
  let H := Function.extend em F (fun _=>0)
  have hit (t : O' ⊕ E') : H (em t)=F t := em.injective.extend_apply F _ t
  have miss (t : O ⊕ E) (no : ¬∃ i,em i=t) : H t=0 := Function.extend_apply' F _ t no
  have missO (o : O) (no : ¬∃ t,oi t=o) : H (.inl o)=0 := by
    apply miss
    rintro ⟨i|e,eq⟩
    · exact no ⟨i,Sum.inl.inj eq⟩
    · change Sum.inr (ei e)=Sum.inl o at eq
      cases eq
  have missE (e : E) (no : ¬∃ t,ei t=e) : H (.inr e)=0 := by
    apply miss
    rintro ⟨i|j,eq⟩
    · change Sum.inl (oi i)=Sum.inr e at eq
      cases eq
    · exact no ⟨j,Sum.inr.inj eq⟩
  have hitO (o : O') : H (.inl (oi o))=F (.inl o) := hit (.inl o)
  have hitE (e : E') : H (.inr (ei e))=F (.inr e) := hit (.inr e)
  have total : (∑ t,F t)=0 := by simpa only [one_smul] using sums 0
  have vanish := good H (fun t s => by
      by_cases inImage : ∃ i,em i=t
      · obtain ⟨i,rfl⟩ := inImage
        rw [hit];exact outer i s
      · simp [miss t inImage])
    (fun o i => by
      by_cases inImage : ∃ z,oi z=o
      · obtain ⟨z,rfl⟩ := inImage;rw [hitO];exact left z i
      · simp [missO o inImage])
    (fun o j => by
      by_cases inImage : ∃ z,oi z=o
      · obtain ⟨z,rfl⟩ := inImage;rw [hitO];exact right z j
      · simp [missO o inImage])
    (fun e j => by
      by_cases inImage : ∃ z,ei z=e
      · obtain ⟨z,rfl⟩ := inImage;rw [hitE];exact other z j
      · simp [missE e inImage])
    (fun w => by
      rw [sum_supported em (fun t=>wt w t • H t) (fun t no=>by rw [miss t no,smul_zero])]
      change (∑ t,wt w (oi.sumMap ei t) • H (em t))=0
      simp only [constant,hit,←Finset.smul_sum,total,smul_zero])
  funext t
  exact (hit t).symm.trans (congrFun vanish (em t))

/-- One complete 50-point/15-middle-fibre packet extracted from the public class-71 certificate. -/
theorem unit_packet : Aug 10 240 64 50 0 15 2100 := by
  classical
  let oi : Fin 50 ↪ Fin 149 := Fin.castLEEmb (by decide)
  let ei : Fin 15 ↪ Fin 45 := Fin.castLEEmb (by decide)
  have data:=FriedlandSector71Logic.reduced FriedlandSector71Readbacks.verified
    FriedlandSector71Ranks.localKernel FriedlandSector71Ranks.globalKernel
  have original:=FriedlandSectorStar.of_reduced _ _ _ _ _ _ data
  let mark := FriedlandSectorStar.mark (b:=240) FriedlandSector71Logic.sample
  have contrast (w : Fin 3) (t : Fin 50 ⊕ Fin 15) :
      FriedlandSector71Logic.weight w (oi.sumMap ei t) = (if w.val=0 then (1:ZMod 2) else 0) := by
    rcases t with t|t
    · change (if w.val=FriedlandSector71Data.groupIndex t.val then _ else _)=_
      have zz : FriedlandSector71Data.groupIndex t.val=0 := by
        unfold FriedlandSector71Data.groupIndex
        rw [if_pos t.isLt]
      rw [zz]
    · change (if w.val=FriedlandSector71Data.groupIndex (149+t.val) then _ else _)=_
      have zz : FriedlandSector71Data.groupIndex (149+t.val)=0 := by
        unfold FriedlandSector71Data.groupIndex
        rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by have := t.isLt;omega)]
      rw [zz]
  have packet:=restrict_packet mark FriedlandSector71Logic.weight _ _ _ oi ei _ contrast original
  apply FriedlandMixedCap.of_binary_kernel (oi.trans mark) (fun (_ : Fin 1) (_ : Fin 50 ⊕ Fin 15) => (1:ZMod 2))
  · simp only [FriedlandSectorStar.Point,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  · decide
  · exact packet

/-- Three separate copies of the same perfect packet attain the saturated cap.
The split theorem supplies simultaneous compatible coordinates over the complex numbers. -/
theorem verified : Aug 10 240 192 150 0 45 2000 :=
  CriticalFourGap.repeat_third (L:=2150) (r₀:=50) (m:=50) unit_packet unit_packet 2 (by decide)

end FriedlandSaturatedCap

#print axioms FriedlandSaturatedCap.restrict_packet
#print axioms FriedlandSaturatedCap.unit_packet
#print axioms FriedlandSaturatedCap.verified
