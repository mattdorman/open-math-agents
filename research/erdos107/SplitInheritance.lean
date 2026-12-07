import SixPointSplit

/-! # Signed homogeneous splits are inherited by arbitrary point subsets

Restrict the ordered list of leaves and compress any cut whose left or
right child has disappeared. The two signs at each surviving cut are
inherited independently. The selection need not be consecutive.
-/
namespace E107SplitInheritance
open Finset E107SignedSplit
open E107SixPointSplit (Role Separated)

def pullback (C : Color) (f : ℕ → ℕ) : Color := fun i j k => C (f i) (f j) (f k)

private def Rises (f : ℕ → ℕ) (w n : ℕ) :=
  ∀ i j, w ≤ i → j < w+n → i < j → f i < f j

private theorem crossing_index {f : ℕ → ℕ} {w n : ℕ} (order : Rises f w n) (pivot : ℕ) :
    ∃ m, m ≤ n ∧
      (∀ i, w ≤ i → i < w+m → f i < pivot) ∧
      (∀ i, w+m ≤ i → i < w+n → pivot ≤ f i) := by
  classical
  let reached k := k=n ∨ (k < n ∧ pivot ≤ f (w+k))
  have someIndex : ∃ k, reached k := ⟨n,Or.inl rfl⟩
  let m := Nat.find someIndex
  have found : reached m := Nat.find_spec someIndex
  have bound : m ≤ n := found.elim (fun e=>e.le) (fun h=>h.1.le)
  refine ⟨m,bound,?_,?_⟩
  · intro i low stop
    by_contra! late
    have eq : w + (i-w) = i := by omega
    have candidate : reached (i-w) := Or.inr ⟨by omega,by simpa only [eq] using late⟩
    have smaller : m ≤ i-w := Nat.find_min' someIndex candidate
    omega
  · intro i start stop
    rcases found with full|⟨_,first⟩
    · omega
    rcases start.eq_or_lt with eq|lt
    · exact eq ▸ first
    · exact first.trans (order _ _ (by omega) stop lt).le

/-- Pull a signed split tree back to any nonempty ordered selection of
its leaves. Leaf indices start at w in the induced drawing and at z in
the ambient drawing. -/
theorem restrict_tree (T : Tree) (C : Color) (f : ℕ → ℕ) (z w n : ℕ)
    (fit : T.Consistent C z) (pos : 0 < n)
    (inside : ∀i,w ≤ i → i < w+n → z ≤ f i ∧ f i < z+T.size)
    (order : ∀i j,w ≤ i → j < w+n → i < j → f i < f j) :
    ∃ U : Tree, U.size=n ∧ U.Consistent (pullback C f) w := by
  induction T generalizing z w n with
  | leaf =>
    have one : n=1 := by
      by_contra ne
      have a:=inside w (le_refl _) (by omega)
      have b:=inside (w+1) (by omega) (by omega)
      have up:=order w (w+1) (by omega) (by omega) (by omega)
      simp only [Tree.size] at a b
      omega
    exact ⟨.leaf,by simp [Tree.size,one],trivial⟩
  | cut s t L R left right =>
    obtain ⟨mix,lc,rc⟩:=fit
    obtain ⟨m,bound,lower,upper⟩:=crossing_index order (z+L.size)
    have before (i : ℕ) (start : w ≤ i) (end' : i < w+m) :
        z ≤ f i ∧ f i < z+L.size :=
      ⟨(inside i start (by omega)).1,lower _ start end'⟩
    have after (i : ℕ) (start : w+m ≤ i) (end' : i < w+m+(n-m)) :
        z+L.size ≤ f i ∧ f i < z+L.size+R.size := by
      have h:=inside i (by omega) (by omega)
      simp only [Tree.size] at h
      exact ⟨upper _ start (by omega),by omega⟩
    have ltree (hp : 0 < m) := left z w m lc hp before
      (fun i j low hi ij=>order _ _ low (by omega) ij)
    have rtree (hp : 0 < n-m) := right (z+L.size) (w+m) (n-m) rc hp after
      (fun i j low hi ij=>order _ _ (by omega) (by omega) ij)
    by_cases empty : m=0
    · subst m;simpa using rtree (by omega)
    by_cases full : m=n
    · subst m;exact ltree pos
    obtain ⟨A,sa,ca⟩:=ltree (by omega)
    obtain ⟨B,sb,cb⟩:=rtree (by omega)
    have amem {i : ℕ} (hi : i∈A.span w) : w ≤ i ∧ i < w+m := by
      simpa only [Tree.span,mem_Ico,sa] using hi
    have bmem {i : ℕ} (hi : i∈B.span (w+m)) : w+m ≤ i ∧ i < w+m+(n-m) := by
      simpa only [Tree.span,mem_Ico,sb] using hi
    have aa {i : ℕ} (hi : i∈A.span w) : f i∈L.span z :=
      mem_Ico.mpr (before _ (amem hi).1 (amem hi).2)
    have bb {i : ℕ} (hi : i∈B.span (w+m)) : f i∈R.span (z+L.size) :=
      mem_Ico.mpr (after _ (bmem hi).1 (bmem hi).2)
    refine ⟨.cut s t A B,by simp only [Tree.size,sa,sb];omega,?_⟩
    change Mixed (pullback C f) (A.span w) (B.span (w+A.size)) s t ∧
      A.Consistent (pullback C f) w ∧ B.Consistent (pullback C f) (w+A.size)
    rw [sa]
    refine ⟨⟨?_,?_⟩,ca,cb⟩
    · intro i hi j hj k hk ij
      exact mix.1 _ (aa hi) _ (aa hj) _ (bb hk)
        (order i j (amem hi).1 (by have:= (amem hj).2; omega) ij)
    · intro i hi j hj k hk jk
      exact mix.2 _ (aa hi) _ (bb hj) _ (bb hk)
        (order j k (by have:=(bmem hj).1; omega) (by have:=(bmem hk).2;omega) jk)

/-- Sort arbitrary selected leaf indices and read the induced signed tree
in that order. The permutation accounts for a source labeling unrelated
to the original order of leaves. -/
theorem ordered_selection {k : ℕ} (hk : 0<k) (T : Tree) (C : Color) (z : ℕ) (fit : T.Consistent C z)
    (D : Fin k → Fin k → Fin k → Bool) (h : Fin k ↪ ℕ) (member : ∀i,h i∈T.span z)
    (signs : ∀i j l,C (h i) (h j) (h l)=D i j l) :
    ∃ (U : Tree) (e : Equiv.Perm (Fin k)), U.size=k ∧
      U.Consistent (fun i j l=>D (e ⟨i%k,Nat.mod_lt _ hk⟩) (e ⟨j%k,Nat.mod_lt _ hk⟩) (e ⟨l%k,Nat.mod_lt _ hk⟩)) 0 := by
  classical
  let A := (univ : Finset (Fin k)).image h
  have sz : A.card=k := by simp [A,card_image_of_injective _ h.injective]
  let g := A.orderEmbOfFin sz
  have sub i : ∃ j, h j = g i := by
    obtain ⟨j,_,ej⟩:=mem_image.mp (A.orderEmbOfFin_mem sz i)
    exact ⟨_,ej⟩
  choose label lab using sub
  have inj : Function.Injective label := fun i j eq=>g.injective ((lab i).symm.trans ((congrArg h eq).trans (lab j)))
  let e : Equiv.Perm (Fin k) := Equiv.ofBijective label ⟨inj,Finite.surjective_of_injective inj⟩
  let idx (i : ℕ) : Fin k := ⟨i%k,Nat.mod_lt _ hk⟩
  let f (i : ℕ) := h (e (idx i))
  have names (i : ℕ) : f i=g (idx i) := lab (idx i)
  have inside (i : ℕ) (_ : 0 ≤ i) (_ : i < 0+k) : z ≤ f i ∧ f i < z+T.size := mem_Ico.mp (member _)
  have ord (i j : ℕ) (_ : 0 ≤ i) (bound : j < 0+k) (ij : i < j) : f i < f j := by
    rw [names,names];apply g.strictMono
    change i%k < j%k
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];exact ij
  obtain ⟨U,hs,tree⟩:=restrict_tree T C f z 0 k fit hk inside ord
  refine ⟨U,e,hs,?_⟩
  have eq : pullback C f = (fun i j l=>D (e (idx i)) (e (idx j)) (e (idx l))) := by
    funext i j l;exact signs _ _ _
  exact eq ▸ tree

/-- A six-point subconfiguration of any signed split drawing admits a
signed split in some order of its own six labels. -/
theorem six_inherits {F : Type*} [CommRing F] [LinearOrder F]
    (T : Tree) (C : Color) (z : ℕ) (fit : T.Consistent C z)
    (q : Role → F×F) (h : Role ↪ ℕ) (member : ∀ i, h i ∈ T.span z)
    (signs : ∀i j k, C (h i) (h j) (h k) = decide (0 < area (q i) (q j) (q k))) :
    Separated q := by
  obtain ⟨U,e,size,tree⟩ := ordered_selection (k:=6) (by decide) T C z fit
    (fun i j k=>decide (0<area (q i) (q j) (q k))) h member signs
  exact ⟨U,e,size,tree⟩

#print axioms restrict_tree
#print axioms six_inherits
end E107SplitInheritance
