import Mathlib.Tactic

/- A rank obstruction for arbitrary ordered sign sequences. -/
namespace E107RankFan

abbrev Signs := Nat → Nat → Nat → Bool

def Between (a b c : Bool) : Prop := a = c → b = a

/-- Four clauses suffice: the second entry lies between the first and third,
and the third between the first and fourth, in lexicographic triple order. -/
def Packet (s : Signs) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    Between (s a b c) (s a b d) (s a c d) ∧
    Between (s a b c) (s a c d) (s b c d)

inductive End (s : Signs) (side : Bool) : Nat → Nat → Nat → Prop
  | pair {a b} (up : a<b) : End s side a b 2
  | step {a b c l} (previous : End s side a b l) (up : b<c)
      (turn : s a b c=side) : End s side b c (l+1)

theorem End.increasing {s : Signs} {side : Bool} {a b l : Nat}
    (w : End s side a b l) : a<b := by cases w <;> assumption

theorem replace_last {s : Signs} (law : Packet s) {side : Bool} {a b c l : Nat}
    (w : End s side a b l) (up : b<c) (last : s a b c=side) : End s side a c l := by
  cases w with
  | pair ab => exact .pair (ab.trans up)
  | @step x _ _ len earlier yz tail =>
    obtain ⟨h₁,h₂⟩ := law x a b c earlier.increasing yz up
    have middle : s x b c=side := (h₂ (tail.trans last.symm)).trans tail
    have needed : s x a c=side := (h₁ (tail.trans middle.symm)).trans tail
    exact .step earlier (yz.trans up) needed

private theorem fan_pairs {s : Signs} (law : Packet s) {side : Bool} {r m : Nat}
    (f : Nat → Nat) (inc : StrictMono f) (first : r<f 0)
    (steps : ∀ t, t+1<m → s r (f t) (f (t+1))=side) :
    ∀ i j, i<j → j<m → s r (f i) (f j)=side := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro ij jm
    by_cases eq : i=j
    · subst i; exact steps j jm
    · have before : i<j := by omega
      have left := ih before (by omega)
      have right := steps j jm
      have ordered := law r (f i) (f j) (f (j+1))
        (first.trans_le (inc.monotone (Nat.zero_le i))) (inc before) (inc (Nat.lt_succ_self _))
      exact (ordered.1 (left.trans right.symm)).trans left

/-- A fan whose initial edge ends a same-colored length-k chain forces every
triple, including triples using one unrestricted last vertex, to have the
opposite color whenever length k+2 is forbidden. -/
theorem opposite_triples {s : Signs} (law : Packet s) {side : Bool} {r k m : Nat}
    (f : Nat → Nat) (inc : StrictMono f) (first : r<f 0)
    (base : End s side r (f 0) k)
    (steps : ∀ t, t+1<m → s r (f t) (f (t+1))=side)
    (avoid : ∀ a b, b≤f m → ¬ End s side a b (k+2)) :
    ∀ i j l, i<j → j<l → l≤m → s (f i) (f j) (f l)=!side := by
  intro i j l ij jl lm
  have fan := fan_pairs law f inc first steps
  have seed : End s side r (f i) k := by
    by_cases eq : i=0
    · simpa only [eq] using base
    · have pos : 0 < i := by omega
      exact replace_last law base (inc pos) (fan 0 i pos (by omega))
  have extended := End.step seed (inc ij) (fan i j ij (by omega))
  have bad : s (f i) (f j) (f l) ≠ side :=
    fun same => avoid _ _ (inc.monotone lm) (.step extended (inc jl) same)
  cases side <;> cases v : s (f i) (f j) (f l) <;> simp_all

private theorem from_consecutive {s : Signs} {side : Bool} (f : Nat → Nat)
    (inc : StrictMono f) (q : Nat)
    (turns : ∀ i, i<q → s (f i) (f (i+1)) (f (i+2))=side) :
    End s side (f q) (f (q+1)) (q+2) := by
  induction q with
  | zero => exact .pair (inc (by decide : 0<1))
  | succ q ih =>
    exact .step (ih (fun i hi => turns i (by omega)))
      (inc (by omega : q+1<q+2)) (turns q (by omega))

theorem fan_dichotomy {s : Signs} (law : Packet s) {side : Bool} {r k q : Nat}
    (f : Nat → Nat) (inc : StrictMono f) (first : r<f 0)
    (base : End s side r (f 0) k)
    (steps : ∀ t, t+1<q+1 → s r (f t) (f (t+1))=side) :
    (∃ a b, b≤f (q+1) ∧ End s side a b (k+2)) ∨
      End s (!side) (f q) (f (q+1)) (q+2) := by
  classical
  by_cases longer : ∃ a b, b≤f (q+1) ∧ End s side a b (k+2)
  · exact Or.inl longer
  · apply Or.inr
    have no : ∀ a b, b≤f (q+1) → ¬ End s side a b (k+2) :=
      fun a b bound h => longer ⟨a,b,bound,h⟩
    have opp := opposite_triples law f inc first base steps no
    exact from_consecutive f inc q (fun i hi => opp i (i+1) (i+2) (by omega) (by omega) (by omega))

/-- Two head turns and five consecutive fan turns suffice. The seventh member
has no prescribed orientation. The indices may be embedded anywhere in an
ordered set. -/
theorem seven_signs {s : Signs} (law : Packet s) {a b r : Nat}
    (f : Nat → Nat) (inc : StrictMono f) (ab : a<b) (br : b<r) (rf : r<f 0)
    (head₁ : s a b r=true) (head₂ : s b r (f 0)=true)
    (steps : ∀ t, t<5 → s r (f t) (f (t+1))=true) :
    (∃ y z, z≤f 6 ∧ End s true y z 6) ∨ End s false (f 5) (f 6) 7 := by
  have seed : End s true r (f 0) 4 := .step (.step (.pair ab) br head₁) rf head₂
  exact fan_dichotomy (q:=5) law f inc rf seed (fun t ht => steps t (by omega))

inductive Start (s : Signs) (side : Bool) : Nat → Nat → Nat → Prop
  | pair {a b} (up : a<b) : Start s side a b 2
  | step {a b c l} (tail : Start s side b c l) (up : a<b)
      (turn : s a b c=side) : Start s side a b (l+1)

private theorem Start.increasing {s : Signs} {side : Bool} {a b l : Nat}
    (w : Start s side a b l) : a<b := by cases w <;> assumption

theorem splice {s : Signs} {side : Bool} {a b l : Nat} (right : Start s side a b l) :
    ∀ {k : Nat}, End s side a b k → ∃ u v, End s side u v (k+l-2) := by
  induction right with
  | pair up =>
    intro k left
    exact ⟨_,_,by simpa using left⟩
  | step tail up turn ih =>
    intro k left
    obtain ⟨u,v,w⟩ := ih (End.step left tail.increasing turn)
    exact ⟨u,v,by simpa only [Nat.add_assoc, Nat.add_comm 1] using w⟩

theorem shared_edge_bound {s : Signs} {side : Bool} {a b k l L : Nat}
    (left : End s side a b k) (right : Start s side a b l)
    (bound : ∀ i j t, End s side i j t → t≤L) : k+l≤L+2 := by
  obtain ⟨i,j,w⟩ := splice right left
  have := bound i j _ w
  omega

#print axioms replace_last
#print axioms opposite_triples
#print axioms fan_dichotomy
#print axioms seven_signs
#print axioms splice
#print axioms shared_edge_bound
end E107RankFan
