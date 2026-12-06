import FiveWedgeFlanks

/-! # An unordered five-point test in a common cap wedge

The old points can be sorted by their rays from the first upper flank
because they are strictly across the anchor line. This removes any
stipulated ordering of the five from the wedge-and-flanks test.
-/
namespace E107FiveWedgeFlanks
open Finset
open E107MutationSaturation (Point orient)
open E107CommonSixCap E107OpposedTriples
open E107OldChainCriterion (HasSeven)
noncomputable section

private theorem sort_rays {a c p : Point} (y : Fin 5→Point)
    (high : 0 < orient a c p) (low : ∀i,orient a c (y i)<0)
    (reg : ∀i j,i≠j → orient p (y i) (y j)≠0) :
    ∃f : Fin 5 ↪ Fin 5, sees p (y ∘ f) := by
  classical
  let level (i : Fin 5) := orient a c p-orient a c (y i)
  let key (i : Fin 5) := orient p (y 0) (y i) / level i
  have positive i : 0 < level i := sub_pos.mpr ((low i).trans high)
  have cmp (i j : Fin 5) : key i < key j ↔ 0 < orient p (y i) (y j) := by
    have id : level i*orient p (y 0) (y j)-level j*orient p (y 0) (y i)=
        level 0*orient p (y i) (y j) := by dsimp only [level];unfold orient;ring
    change _/_ < _/_ ↔ _
    rw [div_lt_div_iff₀ (positive i) (positive j)]
    rw [←mul_pos_iff_of_pos_left (positive 0),←id]
    rw [sub_pos]
    ring_nf
  have inj : Function.Injective key := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne (reg i j ne) with neg|pos
    · have sw : orient p (y j) (y i) = -orient p (y i) (y j) := by unfold orient;ring
      exact ((cmp j i).mpr (sw.trans_gt (neg_pos.mpr neg))).ne eq.symm
    · exact ((cmp i j).mpr pos).ne eq
  let T:=univ.image key
  have five : T.card=5 := by rw [card_image_of_injective _ inj];rfl
  let e:=T.orderEmbOfFin five
  have get (i:Fin 5) : ∃j,key j=e i := by
    obtain ⟨j,_,ok⟩:=mem_image.mp (T.orderEmbOfFin_mem five i)
    exact ⟨j,ok⟩
  choose f hit using get
  have fi : Function.Injective f := by
    intro i j eq
    exact e.injective ((hit i).symm.trans ((congrArg key eq).trans (hit j)))
  refine ⟨⟨f,fi⟩,?_⟩
  intro i j ij
  change 0<orient p (y (f i)) (y (f j))
  exact (cmp _ _).mp ((hit i).trans_lt ((e.strictMono ij).trans_eq (hit j).symm))

/-- The five points may be supplied in any order. The separating line
test quantifies over their ten undirected pairs; the product is invariant
under reversing the two members. -/
theorem unordered_five_with_flanks {S : Finset Point} {a c : Point} (q : Fin 6→Point) (j : Fin 6) (k : Fin 3)
    (p : Fin 4→Point) (y : Fin 5→Point) (caps : ∀i,q i∈S) (ps : ∀i,p i∈S) (ys : ∀i,y i∈S)
    (high : ∀i,0<orient a c (q i)) (flankSide : 0<orient a c (p 0)) (below : ∀i,orient a c (y i)<0)
    (wedge : ∀i,InWedge q j k (y i)) (flank : Positive p) (common : ∀i,sees (y i) p)
    (split : ∀t i h b, i≠h → (b=wedgeStart j k ∨ b=wedgeStart j k+1+1) →
      orient (p t) (y i) (y h)*orient (q b) (y i) (y h)<0)
    (ordinary : ∀i h l, i≠h → h≠l → i≠l → orient (y i) (y h) (y l)≠0) : HasSeven S := by
  have rg (i h : Fin 5) (ne : i≠h) : orient (p 0) (y i) (y h) ≠ 0 := by
    intro eq
    have wrong := split 0 i h _ ne (Or.inl rfl)
    rw [eq,zero_mul] at wrong
    exact wrong.false
  obtain ⟨f,sorted⟩:=sort_rays y flankSide below rg
  exact five_with_flanks q j k p (y ∘ f) caps ps (fun i=>ys (f i)) high (fun i=>below (f i))
    (fun i=>wedge (f i)) flank (fun i=>common (f i)) sorted
    (fun t i h b ih role => split t _ _ b (f.injective.ne ih.ne) role)
    (fun i h l ih hl=>ordinary _ _ _ (f.injective.ne ih.ne) (f.injective.ne hl.ne)
      (f.injective.ne (ih.trans hl).ne))

#print axioms unordered_five_with_flanks
end
end E107FiveWedgeFlanks
