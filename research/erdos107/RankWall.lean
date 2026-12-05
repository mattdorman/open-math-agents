import RankFan

/-! Cup ranks at an upward flip, with no fixed exterior triple signs. -/
namespace E107RankFan

private theorem end_replace {s : Signs} {side : Bool} {i j k h : Nat}
    (_ij : i<j) (ik : i<k)
    (agree : ∀ a, a < i → s a i j=s a i k) (tail : End s side i j h) :
    End s side i k h := by
  cases tail with
  | pair _ => exact .pair ik
  | @step a _ _ _ prev _ turn =>
    exact .step prev ik ((agree a prev.increasing).symm.trans turn)

theorem wall_ending {s : Signs} {side : Bool} {i j k h : Nat}
    (ij : i<j) (jk : j<k)
    (agree : ∀ a, a < i → s a i j=s a i k) :
    End s side i j h ↔ End s side i k h :=
  ⟨end_replace ij (ij.trans jk) agree,
    end_replace (ij.trans jk) ij (fun a ha=>(agree a ha).symm)⟩

private theorem start_replace {s : Signs} {side : Bool} {i j k h : Nat}
    (_ik : i<k) (jk : j<k)
    (agree : ∀ b, k<b → s i k b=s j k b) (tail : Start s side i k h) :
    Start s side j k h := by
  cases tail with
  | pair _ => exact .pair jk
  | @step _ _ b _ rest _ turn =>
    have kb : k<b := by cases rest <;> assumption
    exact .step rest jk ((agree b kb).symm.trans turn)

theorem wall_starting {s : Signs} {side : Bool} {i j k h : Nat}
    (ij : i<j) (jk : j<k)
    (agree : ∀ b, k<b → s i k b=s j k b) :
    Start s side i k h ↔ Start s side j k h :=
  ⟨start_replace (ij.trans jk) jk agree,
    start_replace jk (ij.trans jk) (fun b hb=>(agree b hb).symm)⟩

/-- Inserting a single changed turn uses the old left and right chains.
This lemma extracts their four possible length pairs from an actual new six-cup. -/
theorem gained_six {s after : Signs} {i j k a b c d e f : Nat}
    (only : ∀ u v w, after u v w=true → s u v w=true ∨ (u=i ∧ v=j ∧ w=k))
    (cap : ∀ u v l, End s true u v l → l≤5)
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (ef : e<f)
    (w₀ : after a b c=true) (w₁ : after b c d=true)
    (w₂ : after c d e=true) (w₃ : after d e f=true) :
    ∃ l r, End s true i j l ∧ Start s true j k r ∧
      ((l=2 ∧ r=5) ∨ (l=3 ∧ r=4) ∨ (l=4 ∧ r=3) ∨ (l=5 ∧ r=2)) := by
  have old {u v w : Nat} (yes : after u v w=true) (diff : u≠i) : s u v w=true :=
    (only u v w yes).resolve_right (fun eq=>diff eq.1)
  rcases only a b c w₀ with y₀|⟨rfl,rfl,rfl⟩
  · rcases only b c d w₁ with y₁|⟨rfl,rfl,rfl⟩
    · rcases only c d e w₂ with y₂|⟨rfl,rfl,rfl⟩
      · rcases only d e f w₃ with y₃|⟨rfl,rfl,rfl⟩
        · have h : End s true e f 6 := .step (.step (.step (.step (.pair ab) bc y₀) cd y₁) de y₂) ef y₃
          have := cap _ _ _ h;omega
        · exact ⟨5,2,.step (.step (.step (.pair ab) bc y₀) cd y₁) de y₂,.pair ef,by decide⟩
      · exact ⟨4,3,.step (.step (.pair ab) bc y₀) cd y₁,
          .step (.pair ef) de (old w₃ (by omega)),by decide⟩
    · exact ⟨3,4,.step (.pair ab) bc y₀,
        .step (.step (.pair ef) de (old w₃ (by omega))) cd (old w₂ (by omega)),by decide⟩
  · exact ⟨2,5,.pair ab,
      .step (.step (.step (.pair ef) de (old w₃ (by omega))) cd (old w₂ (by omega))) bc
        (old w₁ (by omega)),by decide⟩

/-- At a wall which gains a six-cup, maximal left and right cup ranks on
the long edge sum to precisely seven. -/
theorem wall_six_rank_sum {s after : Signs} {i j k a b c d e f E F : Nat}
    (ij : i<j) (jk : j<k)
    (left_wall : ∀ t, t < i → s t i j=s t i k)
    (right_wall : ∀ t, k<t → s i k t=s j k t)
    (only : ∀ u v w, after u v w=true → s u v w=true ∨ (u=i ∧ v=j ∧ w=k))
    (cap : ∀ u v n, End s true u v n → n≤5)
    (left : End s true i k E) (max_left : ∀ l, End s true i k l → l≤E)
    (right : Start s true i k F) (max_right : ∀ l, Start s true i k l → l≤F)
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (ef : e<f)
    (w₀ : after a b c=true) (w₁ : after b c d=true)
    (w₂ : after c d e=true) (w₃ : after d e f=true) : E+F=7 := by
  obtain ⟨l,r,hL,hR,values⟩ := gained_six only cap ab bc cd de ef w₀ w₁ w₂ w₃
  have le := max_left _ ((wall_ending ij jk left_wall).mp hL)
  have re := max_right _ ((wall_starting ij jk right_wall).mpr hR)
  have upper := shared_edge_bound left right cap
  rcases values with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

#print axioms wall_ending
#print axioms wall_starting
#print axioms gained_six
#print axioms wall_six_rank_sum
end E107RankFan
