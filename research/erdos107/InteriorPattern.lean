import MarkedCut

/-! # The seven colors of a stationary interior swap

The distinguished colors are the two endpoints and the two exchanged
vertices. The other replacement-side colors precede or follow both
exchanged vertices in the endpoint orders. The last color consists of
the thirteen vertices across the line.
-/
namespace E107InteriorPattern
open Finset E107SignedSplit E107MarkedCut

def direct (i j k : Mark) : Prop :=
  (i=0 ∧ j=1 ∧ (k=2 ∨ k=3 ∨ k=4 ∨ k=5)) ∨
  (i=1 ∧ j=0 ∧ k=6) ∨ (i=0 ∧ j=2 ∧ k=3) ∨ (i=1 ∧ j=3 ∧ k=2) ∨
  ((i=0 ∨ i=1) ∧ ((j=4 ∧ (k=2 ∨ k=3)) ∨ ((j=2 ∨ j=3) ∧ k=5)))

instance (i j k : Mark) : Decidable (direct i j k) := by unfold direct; infer_instance

/-- The positive rules, with their cyclic permutations. -/
def pos (i j k : Mark) : Bool := decide (direct i j k ∨ direct j k i ∨ direct k i j)

def posMask (i j : Mark) : ℕ :=
  ![![0,60,40,32,12,0,2],
    ![64,0,33,37,13,1,0],
    ![18,24,0,1,0,3,0],
    ![22,16,2,0,0,3,0],
    ![2,0,3,3,0,0,0],
    ![14,12,0,0,0,0,0],
    ![0,1,0,0,0,0,0]] i j

theorem pos_eq_testBit : ∀ i j k : Mark, pos i j k = (posMask i j).testBit k.val := by decide +kernel

def counts (k : ℕ) : Counts := ![1,1,1,1,k,15-k,13]

private def rankColor (u v i : Fin 17) : Mark :=
  if i=u then 2 else if i=v then 3 else if i < u then 4 else 5

private theorem rank_facts : ∀ u v : Fin 17, v.val = u.val+1 → ∀ i : Fin 17,
    (rankColor u v i = 2 ↔ i=u) ∧ (rankColor u v i = 3 ↔ i=v) ∧
    (rankColor u v i = 4 ↔ i < u) ∧ (rankColor u v i = 5 ↔ v < i) ∧
    rankColor u v i ≠ 0 ∧ rankColor u v i ≠ 1 ∧ rankColor u v i ≠ 6 := by decide +kernel

private theorem rank_counts : ∀ u v : Fin 17, v.val = u.val+1 →
    ∀ i : Mark, ((univ : Finset (Fin 17)).filter (fun r => rankColor u v r=i)).card =
      ![0,0,1,1,u.val,15-u.val,0] i := by decide +kernel

private noncomputable def tagger (a c : ℕ) (R : Fin 17 → ℕ) (u v : Fin 17) (x : ℕ) : Mark :=
  if x=a then 0 else if x=c then 1 else if h : ∃ i, R i=x then rankColor u v h.choose else 6

theorem root_coloring {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (p : ℕ → F × F) {S : Finset ℕ} {a c : ℕ} (size : S.card=32) (am : a∈S) (cm : c∈S)
    (R : Fin 17 → ℕ) (rm : ∀ i, R i∈S) (u v : Fin 17) (adj : v.val=u.val+1)
    (interior : 2 ≤ u.val ∧ u.val ≤ 13)
    (above : ∀ i, 0 < area (p a) (p c) (p (R i)))
    (below : ∀ x∈S, x≠a → x≠c → (∀ i, R i≠x) → area (p a) (p c) (p x) < 0)
    (atA : ∀ i j : Fin 17, i < j → 0 < area (p a) (p (R i)) (p (R j)))
    (swap : 0 < area (p c) (p (R v)) (p (R u)))
    (atC : ∀ i j : Fin 17, i < j → (i≠u ∨ j≠v) → 0 < area (p c) (p (R i)) (p (R j))) :
    ∃ tag : ℕ → Mark, Coloring p S tag pos (fun _ _ => false) (counts u.val) := by
  classical
  let tag := tagger a c R u v
  have ac : a≠c := by intro eq; have h := above 0; simp [eq,area] at h
  have ra (i) : R i≠a := by intro eq; have h := above i; simp [eq,area] at h
  have rc (i) : R i≠c := by intro eq; have h := above i; simp [eq,area,mul_comm] at h
  have inj : Function.Injective R := by
    intro i j eq
    rcases lt_trichotomy i j with ij | same | ji
    · have h := atA i j ij; simp [eq,area,mul_comm] at h
    · exact same
    · have h := atA j i ji; simp [eq,area,mul_comm] at h
  have uv : u < v := show u.val < v.val by omega
  have ta : tag a=0 := by simp [tag,tagger]
  have tc : tag c=1 := by simp [tag,tagger,ac.symm]
  have tr (i : Fin 17) : tag (R i) = rankColor u v i := by
    have ex : ∃ j, R j=R i := ⟨i,rfl⟩
    have eq : ex.choose=i := inj ex.choose_spec
    simp only [tag,tagger,if_neg (ra i),if_neg (rc i),dif_pos ex,eq]
  have other {x} (xa : x≠a) (xc : x≠c) (nR : ¬ ∃ i, R i=x) : tag x=6 := by
    simp [tag,tagger,xa,xc,nR]
  have facts (i) := rank_facts u v adj i
  have src {x : ℕ} : tag x=0 ↔ x=a := by
    refine ⟨?_,fun h => h ▸ ta⟩
    intro h
    by_contra xa
    by_cases xc : x=c
    · simp [xc,tc] at h
    by_cases ex : ∃ i, R i=x
    · obtain ⟨i,rfl⟩ := ex; exact (facts i).2.2.2.2.1 ((tr i).symm.trans h)
    · simp [other xa xc ex] at h
  have dst {x : ℕ} : tag x=1 ↔ x=c := by
    refine ⟨?_,fun h => h ▸ tc⟩
    intro h
    by_contra xc
    by_cases xa : x=a
    · simp [xa,ta] at h
    by_cases ex : ∃ i, R i=x
    · obtain ⟨i,rfl⟩ := ex; exact (facts i).2.2.2.2.2.1 ((tr i).symm.trans h)
    · simp [other xa xc ex] at h
  have member {x : ℕ} {j : Mark} (j0 : j≠0) (j1 : j≠1) (j6 : j≠6) (tx : tag x=j) :
      ∃ i, R i=x ∧ rankColor u v i=j := by
    by_cases ex : ∃ i, R i=x
    · obtain ⟨i,rfl⟩ := ex; exact ⟨i,rfl,(tr i).symm.trans tx⟩
    · have xa : x≠a := fun e => j0 (tx.symm.trans (src.mpr e))
      have xc : x≠c := fun e => j1 (tx.symm.trans (dst.mpr e))
      exact (j6 (tx.symm.trans (other xa xc ex))).elim
  have oldside {x} (hx : x ∈ S) (h : tag x=6) : area (p a) (p c) (p x)<0 := by
    apply below x hx
    · intro e; simp [e,ta] at h
    · intro e; simp [e,tc] at h
    · intro i e; exact (facts i).2.2.2.2.2.2 ((tr i).symm.trans (e ▸ h))
  have count_a : freq S tag 0=1 := by
    have one : S.filter (fun x => tag x=0) = {a} := by
      ext x; simp only [mem_filter,mem_singleton,src]
      exact ⟨fun z => z.2,fun z => ⟨z.symm ▸ am,z⟩⟩
    rw [freq,one,card_singleton]
  have count_c : freq S tag 1=1 := by
    have one : S.filter (fun x => tag x=1) = {c} := by
      ext x; simp only [mem_filter,mem_singleton,dst]
      exact ⟨fun z => z.2,fun z => ⟨z.symm ▸ cm,z⟩⟩
    rw [freq,one,card_singleton]
  have count_R (j : Mark) (j0 : j≠0) (j1 : j≠1) (j6 : j≠6) :
      freq S tag j = ![0,0,1,1,u.val,15-u.val,0] j := by
    have eq : S.filter (fun x => tag x=j) =
        (univ.filter (fun r : Fin 17 => rankColor u v r=j)).image R := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hit,t⟩ := member j0 j1 j6 (mem_filter.mp hx).2
        exact mem_image.mpr ⟨i,by simpa using t,hit⟩
      · intro hx
        obtain ⟨i,t,rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨rm i,(tr i).trans (mem_filter.mp t).2⟩
    rw [freq,eq,card_image_of_injective _ inj]
    exact rank_counts u v adj j
  have n2 : freq S tag 2=1 := count_R 2 (by decide) (by decide) (by decide)
  have n3 : freq S tag 3=1 := count_R 3 (by decide) (by decide) (by decide)
  have n4 : freq S tag 4=u.val := count_R 4 (by decide) (by decide) (by decide)
  have n5 : freq S tag 5=15-u.val := count_R 5 (by decide) (by decide) (by decide)
  have n6 : freq S tag 6=13 := by
    have total := (sum_freq S tag).trans size
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at total
    change freq S tag 0+(freq S tag 1+(freq S tag 2+(freq S tag 3+(freq S tag 4+(freq S tag 5+freq S tag 6)))))=32 at total
    omega
  have tu {x} (h : tag x=2) : R u=x := by
    obtain ⟨i,hit,t⟩ := member (by decide) (by decide) (by decide) h
    exact (congrArg R ((facts i).1.mp t)).symm.trans hit
  have tv {x} (h : tag x=3) : R v=x := by
    obtain ⟨i,hit,t⟩ := member (by decide) (by decide) (by decide) h
    exact (congrArg R ((facts i).2.1.mp t)).symm.trans hit
  have early {x} (h : tag x=4) : ∃ i, R i=x ∧ i < u := by
    obtain ⟨i,hit,t⟩ := member (by decide) (by decide) (by decide) h
    exact ⟨i,hit,(facts i).2.2.1.mp t⟩
  have late {x} (h : tag x=5) : ∃ i, R i=x ∧ v < i := by
    obtain ⟨i,hit,t⟩ := member (by decide) (by decide) (by decide) h
    exact ⟨i,hit,(facts i).2.2.2.1.mp t⟩
  have mid {x} (h : tag x=2 ∨ tag x=3) : ∃ i, R i=x ∧ u ≤ i ∧ i ≤ v := by
    rcases h with h | h
    · exact ⟨u,tu h,le_rfl,uv.le⟩
    · exact ⟨v,tv h,uv.le,le_rfl⟩
  have forward {x} {i j : Fin 17} (anchor : tag x=0 ∨ tag x=1) (ij : i < j)
      (ordinary : i≠u ∨ j≠v) : 0 < area (p x) (p (R i)) (p (R j)) := by
    rcases anchor with h | h
    · exact (src.mp h).symm ▸ atA i j ij
    · exact (dst.mp h).symm ▸ atC i j ij ordinary
  have rule {x y z : ℕ} (hx : x∈S) (hy : y∈S) (hz : z∈S) (h : direct (tag x) (tag y) (tag z)) :
      0 < area (p x) (p y) (p z) := by
    rcases h with ⟨xa,yc,n⟩ | ⟨xc,ya,zo⟩ | ⟨xa,yu,zv⟩ | ⟨xc,yv,zu⟩ | ⟨anchor,h⟩
    · have rz : ∃ i, R i=z := by
        rcases n with n | n | n | n
        · exact ⟨u,tu n⟩
        · exact ⟨v,tv n⟩
        · obtain ⟨i,hit,_⟩ := early n; exact ⟨i,hit⟩
        · obtain ⟨i,hit,_⟩ := late n; exact ⟨i,hit⟩
      obtain ⟨i,hit⟩ := rz
      simpa only [src.mp xa,dst.mp yc,←hit] using above i
    · rw [dst.mp xc,src.mp ya,show area (p c) (p a) (p z) = -area (p a) (p c) (p z) by unfold area; ring]
      exact neg_pos.mpr (oldside hz zo)
    · rw [src.mp xa,←tu yu,←tv zv]; exact atA u v uv
    · rw [dst.mp xc,←tv yv,←tu zu]; exact swap
    · rcases h with ⟨ye,zm⟩ | ⟨ym,zl⟩
      · obtain ⟨i,iy,iu⟩ := early ye
        obtain ⟨j,jz,uj,_⟩ := mid zm
        rw [←iy,←jz]; exact forward anchor (iu.trans_le uj) (Or.inl iu.ne)
      · obtain ⟨j,jz,vj⟩ := late zl
        obtain ⟨i,iy,_,iv⟩ := mid ym
        rw [←iy,←jz]; exact forward anchor (iv.trans_lt vj) (Or.inr vj.ne')
  refine ⟨tag,?_,fun _ _ _ _ h => by contradiction,?_⟩
  · intro k
    fin_cases k <;> first | exact count_a | exact count_c | exact n2 | exact n3 | exact n4 | exact n5 | exact n6
  · intro x hx y hy z hz h
    rcases of_decide_eq_true h with b | b | b
    · exact rule hx hy hz b
    · have s := rule hy hz hx b
      rwa [show area (p y) (p z) (p x) = area (p x) (p y) (p z) by unfold area; ring] at s
    · have s := rule hz hx hy b
      rwa [show area (p z) (p x) (p y) = area (p x) (p y) (p z) by unfold area; ring] at s

#print axioms pos_eq_testBit
#print axioms root_coloring
end E107InteriorPattern
