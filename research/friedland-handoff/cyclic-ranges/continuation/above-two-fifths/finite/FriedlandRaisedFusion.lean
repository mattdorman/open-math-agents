import FriedlandRaisedFiniteCore

/-! Checked finite heterogeneous gluing certificates for neighboring integer slices. -/

namespace FriedlandRaisedFinite
open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap

structure Piece where
  width : ℕ
  slices : ℕ
  points : ℕ
  parts : List ℕ
deriving Inhabited

structure Fusion where
  width : ℕ
  shift : ℕ
  front : Piece
  rear : Piece
deriving Inhabited

abbrev Feed (p : Piece) (c other : ℕ) : Prop :=
  direct p.width p.slices p.points ∧ p.slices ≤ c ∧ p.points < 9*p.width ∧
    (c-p.slices)+p.parts.sum=other ∧ (p.parts.all (fun k => decide (k ≤ 8)))=true ∧
    c-p.slices ≤ (p.parts.map (fun k => k*p.width/(9*p.width-p.points))).sum

private theorem feed {p : Piece} {c other : ℕ} (good : Feed p c other) :
    Aug 10 p.width p.slices p.points 0 0 0 ∧
    Aug 10 p.width (c-p.slices) 0 0 other p.points := by
  obtain ⟨diagonal,_,cut,total,small,fits⟩:=good
  have fpos : 0 < 9*p.width-p.points := by omega
  have w := pure_parts p.width (9*p.width-p.points) (c-p.slices) p.parts
    (by have:=diagonal.1;omega) fpos
    (fun i hi => of_decide_eq_true ((List.all_eq_true.mp small) i hi)) fits
  rw [total,show 9*p.width-(9*p.width-p.points)=p.points by omega] at w
  exact ⟨direct_witness diagonal,w⟩

abbrev Fuses (g : Fusion) : Prop :=
  let C:=n g.width g.shift
  let R:=count g.width C
  10 ≤ g.width ∧ g.width ≤ C ∧ g.front.width+g.rear.width=g.width ∧
    g.front.points+g.rear.points=R ∧ Feed g.front C g.rear.points ∧ Feed g.rear C g.front.points

theorem fusion_witness (g : Fusion) (ok : Fuses g) :
    Aug 10 g.width (n g.width g.shift) (count g.width (n g.width g.shift)) 0 0 0 := by
  obtain ⟨_,_,wid,price,h₀,h₁⟩:=ok
  obtain ⟨d₀,x₀⟩:=feed h₀
  obtain ⟨d₁,x₁⟩:=feed h₁
  have w:=heterogeneous h₀.2.1 h₁.2.1 d₀ d₁ x₀ x₁
  rwa [wid,price] at w

theorem fusion_rank (g : Fusion) (ok : Fuses g) :
    IsGenericRank [10,g.width,n g.width g.shift] (count g.width (n g.width g.shift)) :=
  CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) ok.1 ok.2.1 rfl
    (zero_iff_spans.mp (fusion_witness g ok))

end FriedlandRaisedFinite

#print axioms FriedlandRaisedFinite.fusion_rank
