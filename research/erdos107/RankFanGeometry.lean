import RankFan
import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1

/-! A seven-sign obstruction in actual ordered plane coordinates. -/

namespace E107RankFan
open Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

def det (x y : ℝ² →ₗ[ℝ] ℝ) (a b c : ℝ²) : ℝ :=
  (x b-x a)*(y c-y a)-(y b-y a)*(x c-x a)

noncomputable def pointSign {N : Nat} (p : Fin N ↪ ℝ²) (x y : ℝ² →ₗ[ℝ] ℝ) : Signs :=
  fun a b c =>
    if h : a<N ∧ b<N ∧ c<N then
      decide (0 < det x y (p ⟨a,h.1⟩) (p ⟨b,h.2.1⟩) (p ⟨c,h.2.2⟩))
    else false

private theorem bool_between {A B C : Prop} [Decidable A] [Decidable B] [Decidable C]
    (rule : (A ↔ C) → (A ↔ B)) : Between (decide A) (decide B) (decide C) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp_all [Between]

theorem point_packet {N : Nat} (p : Fin N ↪ ℝ²) (x y : ℝ² →ₗ[ℝ] ℝ)
    (order : StrictMono (fun i=>x (p i))) : Packet (pointSign p x y) := by
  intro a b c d ab bc cd
  by_cases hd : d<N
  · have hc : c<N := by omega
    have hb : b<N := by omega
    have ha : a<N := by omega
    let a' : Fin N := ⟨a,ha⟩
    let b' : Fin N := ⟨b,hb⟩
    let c' : Fin N := ⟨c,hc⟩
    let d' : Fin N := ⟨d,hd⟩
    have res := E107Signs.signotope (fun i:Fin N=>x (p i)) (fun i:Fin N=>y (p i))
      (fun i j k => det x y (p i) (p j) (p k)) (fun _ _ _ => rfl)
      a' b' c' d' (order (show a'<b' from ab)) (order (show b'<c' from bc))
        (order (show c'<d' from cd))
    simpa only [pointSign,ha,hb,hc,hd,and_self,dif_pos] using
      And.intro (bool_between res.1) (bool_between res.2.2.1)
  · have tail : ∀ u v, pointSign p x y u v d=false := by simp [pointSign,hd]
    rw [tail,tail,tail]
    cases pointSign p x y a b c <;> simp [Between]

/-- Any ten ordered selected points satisfying the seven signs contain a
six-cup or force a registered convex heptagon in their ambient real set. -/
theorem real_seven_signs (p : Fin 10 ↪ ℝ²) (x y : ℝ² →ₗ[ℝ] ℝ)
    (order : StrictMono (fun i=>x (p i))) (S : Set ℝ²)
    (inside : ∀ i, p i ∈ S) (gp : NonTrilinear S)
    (nonzero : ∀ a b c : Fin 10, a<b → b<c → det x y (p a) (p b) (p c)≠0)
    (head₁ : pointSign p x y 0 1 2=true) (head₂ : pointSign p x y 1 2 3=true)
    (fan : ∀ t, t<5 → pointSign p x y 2 (t+3) (t+4)=true) :
    (∃ a b, b<10 ∧ End (pointSign p x y) true a b 6) ∨ HasConvexNGon 7 S := by
  classical
  let s := pointSign p x y
  let f := fun t : Nat => t+3
  have inc : StrictMono f := fun _ _ h=>Nat.add_lt_add_right h 3
  have seed : End s true 2 (f 0) 4 :=
    .step (.step (.pair (by decide : 0<1)) (by decide : 1<2) head₁) (by decide : 2<3) head₂
  by_cases cup : ∃ a b, b<10 ∧ End s true a b 6
  · exact Or.inl cup
  · right
    have no : ∀ a b, b≤f 6 → ¬ End s true a b (4+2) :=
      fun a b h w=>cup ⟨a,b,by change b≤9 at h; omega,w⟩
    have negative := opposite_triples (m:=6) (point_packet p x y order) f inc (by decide : 2<3)
      seed (fun t ht=>fan t (by omega)) no
    let e : Fin 7 ↪ Fin 10 :=
      ⟨fun i=>⟨i.val+3,by omega⟩,fun i j h=>Fin.ext (by
        have h' := congrArg Fin.val h;dsimp at h';omega)⟩
    let q : Fin 7 ↪ ℝ² := ⟨fun i=>p (e i),fun _ _ eq=>e.injective (p.injective eq)⟩
    have incE : StrictMono e := fun _ _ h=>Nat.add_lt_add_right h 3
    have neg (a b c : Fin 7) (ab : a<b) (bc : b<c) : ¬ 0<det x y (q a) (q b) (q c) := by
      have w := negative a.val b.val c.val ab bc (by omega)
      have aa : a.val+3<10 := by omega
      have bb : b.val+3<10 := by omega
      have cc : c.val+3<10 := by omega
      change ¬ 0<det x y (p ⟨a.val+3,aa⟩) (p ⟨b.val+3,bb⟩) (p ⟨c.val+3,cc⟩)
      simpa [s,pointSign,f,aa,bb,cc] using w
    apply E107Image.polygon_of_ordered_four q univ (by simp) (fun i _=>inside (e i)) gp
    intro a _ b _ c _ d _ ab bc cd
    exact E107Signs.convex_of_signs x y (det x y) (fun _ _ _=>rfl)
      (q a) (q b) (q c) (q d) (q.injective.ne ab.ne) (q.injective.ne cd.ne)
      (nonzero _ _ _ (incE ab) (incE bc)) (nonzero _ _ _ (incE ab) (incE (bc.trans cd)))
      (nonzero _ _ _ (incE (ab.trans bc)) (incE cd)) (nonzero _ _ _ (incE bc) (incE cd))
      (iff_of_false (neg _ _ _ ab bc) (neg _ _ _ ab (bc.trans cd)))
      (iff_of_false (neg _ _ _ (ab.trans bc) cd) (neg _ _ _ bc cd))

#print axioms point_packet
#print axioms real_seven_signs
end E107RankFan
