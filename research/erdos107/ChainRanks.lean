import ChainForcing

/-! # Pair ranks and the angular-chain bottleneck

The rank of an ordered pair is the greatest length of a cup ending or
starting with that pair. A triple admits a path of the requested length
with only its own turn unchecked exactly when the two pair ranks have
large enough sum. This condition involves attainable finite maxima.
-/

namespace E107ChainRanks
open Finset E107AdjacentHull E107EdgeChainChart E107ChainForcing
open scoped Classical

/-- An increasing path with a nonnegative turn at every consecutive triple. -/
structure CupPath {m n : ℕ} (x : Fin m→Point) (v : Fin n→Fin m) : Prop where
  order : StrictMono v
  steps : ConsecutiveTurns (x∘v)

/-- In angular order this path test is equivalent to the usual cup
condition on every ordered triple. -/
theorem cupPath_iff {m n : ℕ} {h : Point} {x : Fin m→Point} (angular : Angular h x)
    (v : Fin n→Fin m) : CupPath x v ↔ StrictMono v ∧ Turns (x∘v) := by
  constructor
  · intro cup
    exact ⟨cup.order,(turns_iff_consecutive (fun _ _ ab => angular _ _ (cup.order ab))).mpr cup.steps⟩
  · rintro ⟨order,all⟩
    exact ⟨order,(turns_iff_consecutive (fun _ _ ab => angular _ _ (order ab))).mp all⟩

/-- a is the number of vertices preceding the final pair. -/
def EndCup {m : ℕ} (x : Fin m→Point) (u v : Fin m) (a : ℕ) : Prop :=
  ∃ f : Fin (a+2)→Fin m, CupPath x f ∧ f ⟨a,by omega⟩=u ∧ f ⟨a+1,by omega⟩=v

/-- b is the number of vertices following the initial pair. -/
def StartCup {m : ℕ} (x : Fin m→Point) (v w : Fin m) (b : ℕ) : Prop :=
  ∃ f : Fin (b+2)→Fin m, CupPath x f ∧ f 0=v ∧ f ⟨1,by omega⟩=w

/-- Length of the longest cup ending with the indicated ordered pair. -/
noncomputable def endRank {m : ℕ} (x : Fin m→Point) (u v : Fin m) : ℕ :=
  if u < v then Nat.findGreatest (EndCup x u v) m+2 else 0

/-- Length of the longest cup starting with the indicated ordered pair. -/
noncomputable def startRank {m : ℕ} (x : Fin m→Point) (u v : Fin m) : ℕ :=
  if u < v then Nat.findGreatest (StartCup x u v) m+2 else 0

private theorem pair_path {m : ℕ} (x : Fin m→Point) {u v : Fin m} (uv : u < v) :
    CupPath x ![u,v] := by
  constructor
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact uv
  · intro i j k ij jk
    have := k.isLt
    omega

/-- On ordered pairs both ranks are attained and bound every witnessing cup. -/
theorem attained_ranks {m : ℕ} (x : Fin m→Point) {u v : Fin m} (uv : u < v) :
    (∃a, endRank x u v=a+2 ∧ EndCup x u v a) ∧
    (∃b, startRank x u v=b+2 ∧ StartCup x u v b) ∧
    (∀a, EndCup x u v a → a+2 ≤ endRank x u v) ∧
    (∀b, StartCup x u v b → b+2 ≤ startRank x u v) := by
  classical
  have e0 : EndCup x u v 0 := ⟨![u,v],pair_path _ uv,rfl,rfl⟩
  have s0 : StartCup x u v 0 := ⟨![u,v],pair_path _ uv,rfl,rfl⟩
  unfold endRank startRank
  simp only [if_pos uv]
  refine ⟨⟨_,rfl,Nat.findGreatest_spec (Nat.zero_le _) e0⟩,
    ⟨_,rfl,Nat.findGreatest_spec (Nat.zero_le _) s0⟩,?_,?_⟩
  · intro a witness
    have keep := witness
    obtain ⟨f,path,_,_⟩ := witness
    have bound : a+2 ≤ m := by simpa using Fintype.card_le_of_injective f path.order.injective
    exact Nat.add_le_add_right (Nat.le_findGreatest (by omega : a ≤ m) keep) 2
  · intro b witness
    have keep := witness
    obtain ⟨f,path,_,_⟩ := witness
    have bound : b+2 ≤ m := by simpa using Fintype.card_le_of_injective f path.order.injective
    exact Nat.add_le_add_right (Nat.le_findGreatest (by omega : b ≤ m) keep) 2

private theorem local_step {m k : ℕ} {x : Fin m→Point} {p : Fin (k+2)→Fin m} {t : Fin k}
    (good : ∀ j, j≠t → 0 ≤ turn (x∘p) j) (i j l : Fin (k+2))
    (ij : j.val=i.val+1) (jl : l.val=j.val+1) (away : i.val≠t.val) :
    0 ≤ area (x (p i)) (x (p j)) (x (p l)) := by
  let s : Fin k := ⟨i.val,by have := l.isLt; omega⟩
  have a : s.castSucc.castSucc=i := Fin.ext rfl
  have b : s.succ.castSucc=j := Fin.ext (by change i.val+1=j.val; omega)
  have c : s.succ.succ=l := Fin.ext (by change i.val+1+1=l.val; omega)
  have neq : s≠t := fun eq => away (congrArg Fin.val eq)
  simpa only [turn,Function.comp_apply,a,b,c] using good s neq

private theorem split_threat {m k : ℕ} {x : Fin m→Point} {p : Fin (k+2)→Fin m}
    {i : Fin k} (w : Threat x p i) :
    ∃a b, EndCup x (p i.castSucc.castSucc) (p i.succ.castSucc) a ∧
      StartCup x (p i.succ.castSucc) (p i.succ.succ) b ∧ k+3 ≤ (a+2)+(b+2) := by
  let s := w.missing
  let left (j : Fin (s.val+2)) : Fin (k+2) := ⟨j.val,by have := j.isLt; have := s.isLt; omega⟩
  let right (j : Fin (k-1-s.val+2)) : Fin (k+2) := ⟨s.val+1+j.val,by have := j.isLt; have := s.isLt; omega⟩
  have t1 : w.path s.castSucc.castSucc=p i.castSucc.castSucc := congrArg Prod.fst w.shared
  have t2 : w.path s.succ.castSucc=p i.succ.castSucc := congrArg (fun y => y.2.1) w.shared
  have t3 : w.path s.succ.succ=p i.succ.succ := congrArg (fun y => y.2.2) w.shared
  refine ⟨s.val,k-1-s.val,⟨w.path∘left,⟨?_,?_⟩,t1,t2⟩,⟨w.path∘right,⟨?_,?_⟩,?_,?_⟩,by have := s.isLt; omega⟩
  · intro u v uv
    exact w.order (show u.val < v.val from uv)
  · intro u v z uv vz
    apply local_step w.others (left u) (left v) (left z) uv vz
    change u.val≠s.val
    have := z.isLt
    omega
  · intro u v uv
    have uv' : u.val < v.val := uv
    exact w.order (show s.val+1+u.val < s.val+1+v.val by omega)
  · intro u v z uv vz
    apply local_step w.others (right u) (right v) (right z)
    · change s.val+1+v.val=s.val+1+u.val+1
      omega
    · change s.val+1+z.val=s.val+1+v.val+1
      omega
    · change s.val+1+u.val≠s.val
      omega
  · have same : right 0=s.succ.castSucc := Fin.ext (by simp [right])
    simpa only [Function.comp_apply,same] using t2
  · have same : right ⟨1,by omega⟩=s.succ.succ := Fin.ext rfl
    simpa only [Function.comp_apply,same] using t3

private noncomputable def join {m k a b : ℕ} (f : Fin (a+2)→Fin m) (g : Fin (b+2)→Fin m)
    (s : Fin k) (leftSize : s.val ≤ a) (rightSize : k ≤ s.val+b+1) (j : Fin (k+2)) : Fin m :=
  if h : j.val ≤ s.val then f ⟨a-s.val+j.val,by omega⟩
  else g ⟨j.val-(s.val+1),by have := j.isLt; omega⟩

private theorem join_left {m k a b : ℕ} {f : Fin (a+2)→Fin m} {g : Fin (b+2)→Fin m}
    {s : Fin k} {l : s.val ≤ a} {r : k ≤ s.val+b+1} (eq : f ⟨a+1,by omega⟩=g 0)
    {j : Fin (k+2)} (hj : j.val ≤ s.val+1) :
    join f g s l r j=f ⟨a-s.val+j.val,by omega⟩ := by
  by_cases before : j.val ≤ s.val
  · simp [join,before]
  · have same : j.val=s.val+1 := by omega
    have fi : (⟨a-s.val+j.val,by omega⟩ : Fin (a+2))=⟨a+1,by omega⟩ := Fin.ext (by change a-s.val+j.val=a+1; omega)
    have gi : (⟨j.val-(s.val+1),by omega⟩ : Fin (b+2))=0 := Fin.ext (by change j.val-(s.val+1)=0; omega)
    rw [join,dif_neg before,gi,fi,eq]

private theorem join_right {m k a b : ℕ} (f : Fin (a+2)→Fin m) (g : Fin (b+2)→Fin m)
    (s : Fin k) (l : s.val ≤ a) (r : k ≤ s.val+b+1) {j : Fin (k+2)} (hj : s.val+1 ≤ j.val) :
    join f g s l r j=g ⟨j.val-(s.val+1),by have := j.isLt; omega⟩ := by
  simp [join,show ¬j.val ≤ s.val by omega]

private theorem from_arms {m k : ℕ} {x : Fin m→Point} {p : Fin (k+2)→Fin m}
    {i : Fin k} {a b : ℕ} (left : EndCup x (p i.castSucc.castSucc) (p i.succ.castSucc) a)
    (right : StartCup x (p i.succ.castSucc) (p i.succ.succ) b)
    (space : k+3 ≤ (a+2)+(b+2)) : Nonempty (Threat x p i) := by
  obtain ⟨f,L,fu,fv⟩ := left
  obtain ⟨g,R,gv,gw⟩ := right
  let s : Fin k := ⟨min a (k-1),by have := i.isLt; omega⟩
  have l : s.val ≤ a := min_le_left _ _
  have r : k ≤ s.val+b+1 := by dsimp [s]; omega
  let v := join f g s l r
  have pivot := fv.trans gv.symm
  have jl {j : Fin (k+2)} (h : j.val ≤ s.val+1) : v j=f ⟨a-s.val+j.val,by omega⟩ := join_left pivot h
  have jr {j : Fin (k+2)} (h : s.val+1 ≤ j.val) : v j=g ⟨j.val-(s.val+1),by have := j.isLt; omega⟩ :=
    join_right f g s l r h
  refine ⟨⟨v,?_,s,?_,?_⟩⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    by_cases before : j.val ≤ s.val
    · rw [jl (j:=j.castSucc) (by change j.val ≤ s.val+1; omega),jl (j:=j.succ) (by change j.val+1 ≤ s.val+1; omega)]
      exact L.order (show a-s.val+j.val < a-s.val+(j.val+1) by omega)
    · rw [jr (j:=j.castSucc) (by change s.val+1 ≤ j.val; omega),jr (j:=j.succ) (by change s.val+1 ≤ j.val+1; omega)]
      exact R.order (show j.val-(s.val+1) < (j.val+1)-(s.val+1) by omega)
  · unfold triple
    rw [jl (j:=s.castSucc.castSucc) (by change s.val ≤ s.val+1; omega),
      jr (j:=s.succ.castSucc) (le_refl _),jr (j:=s.succ.succ) (by change s.val+1 ≤ s.val+1+1; omega)]
    have e1 : (⟨a-s.val+s.castSucc.castSucc.val,by change a-s.val+s.val < a+2; omega⟩ : Fin (a+2))=⟨a,by omega⟩ :=
      Fin.ext (by change a-s.val+s.val=a; omega)
    have e2 : (⟨s.succ.castSucc.val-(s.val+1),by simp⟩ : Fin (b+2))=0 :=
      Fin.ext (by simp)
    have e3 : (⟨s.succ.succ.val-(s.val+1),by simp⟩ : Fin (b+2))=⟨1,by omega⟩ :=
      Fin.ext (by simp)
    rw [e1,e2,e3,fu,gv,gw]
  · intro j other
    have ne : j.val≠s.val := fun eq => other (Fin.ext eq)
    unfold turn
    simp only [Function.comp_apply]
    by_cases before : j.val < s.val
    · rw [jl (j:=j.castSucc.castSucc) (by change j.val ≤ s.val+1; omega),
        jl (j:=j.succ.castSucc) (by change j.val+1 ≤ s.val+1; omega),
        jl (j:=j.succ.succ) (by change j.val+1+1 ≤ s.val+1; omega)]
      exact L.steps _ _ _ (show a-s.val+(j.val+1)=a-s.val+j.val+1 by omega)
        (show a-s.val+(j.val+1+1)=a-s.val+(j.val+1)+1 by omega)
    · rw [jr (j:=j.castSucc.castSucc) (by change s.val+1 ≤ j.val; omega),
        jr (j:=j.succ.castSucc) (by change s.val+1 ≤ j.val+1; omega),
        jr (j:=j.succ.succ) (by change s.val+1 ≤ j.val+1+1; omega)]
      exact R.steps _ _ _ (show (j.val+1)-(s.val+1)=(j.val-(s.val+1))+1 by omega)
        (show (j.val+1+1)-(s.val+1)=((j.val+1)-(s.val+1))+1 by omega)

/-- A threat is exactly a pair of attainable cups of sufficient total
length. The common pivot contributes once to the joined path. -/
theorem threat_iff_arms {m k : ℕ} (x : Fin m→Point) (p : Fin (k+2)→Fin m) (i : Fin k) :
    Nonempty (Threat x p i) ↔
    ∃a b, EndCup x (p i.castSucc.castSucc) (p i.succ.castSucc) a ∧
      StartCup x (p i.succ.castSucc) (p i.succ.succ) b ∧ k+3 ≤ (a+2)+(b+2) := by
  constructor
  · rintro ⟨w⟩
    exact split_threat w
  · rintro ⟨_,_,left,right,length⟩
    exact from_arms left right length

/-- The exact local numerical threshold for a polygon with n=k+3 vertices. -/
theorem threat_iff_pair_ranks {m k : ℕ} (x : Fin m→Point) (p : Fin (k+2)→Fin m)
    (order : StrictMono p) (i : Fin k) :
    Nonempty (Threat x p i) ↔ k+3 ≤
      endRank x (p i.castSucc.castSucc) (p i.succ.castSucc) +
      startRank x (p i.succ.castSucc) (p i.succ.succ) := by
  have uv := order (show i.castSucc.castSucc < i.succ.castSucc from Nat.lt_succ_self _)
  have vw := order (show i.succ.castSucc < i.succ.succ from Nat.lt_succ_self _)
  have el := attained_ranks x uv
  have sr := attained_ranks x vw
  rw [threat_iff_arms]
  constructor
  · rintro ⟨a,b,left,right,length⟩
    exact length.trans (Nat.add_le_add (el.2.2.1 _ left) (sr.2.2.2 _ right))
  · intro length
    obtain ⟨a,ha,left⟩ := el.1
    obtain ⟨b,hb,right⟩ := sr.2.1
    exact ⟨a,b,left,right,by rwa [←ha,←hb]⟩

/-- Every angular path spanning an opposite three-cup in an n-gon-free
configuration contains a consecutive triple whose two pair ranks sum
to at most n−1. -/
theorem rank_bottleneck {m k : ℕ} {h : Point} {x : Fin m→Point}
    (angular : Angular h x) (gp : GP (insert h (points x)))
    (p : Fin (k+2)→Fin m) (order : StrictMono p) (q : Fin m)
    (lo : p 0 < q) (hi : q < p (Fin.last (k+1)))
    (cup : 0 < area (x (p 0)) (x q) (x (p (Fin.last (k+1)))))
    (avoid : ¬∃S⊆insert h (points x), S.card=k+3 ∧ E107AdjacentHull.Poly S) :
    ∃i : Fin k, endRank x (p i.castSucc.castSucc) (p i.succ.castSucc) +
      startRank x (p i.succ.castSucc) (p i.succ.succ) ≤ k+2 := by
  by_contra! no
  apply avoid
  apply threatened_chain_forces_polygon angular gp p order q lo hi cup
  intro i
  exact (threat_iff_pair_ranks x p order i).mpr (by have := no i; omega)

#print axioms cupPath_iff
#print axioms attained_ranks
#print axioms threat_iff_arms
#print axioms threat_iff_pair_ranks
#print axioms rank_bottleneck

end E107ChainRanks
