import StationaryChainSemantics
import Mathlib.Tactic.Sat.FromLRAT

/-! # A six-cap disjoint from the adjacent angular inversion

At the sharp mixed four-cup/seven-gon threshold, the two sixteen-point
deletions share a six-cap. The finite calculation treats the position of
the exceptional pair as a variable. Its source clauses have meanings in
the ordinary ordered cap and cup chain model.
-/
namespace E107CommonSixCap
open E107MutationSaturation E107StationaryChains
open Lean Elab Command Meta

abbrev I := Fin 17
abbrev Gap := Fin 16

/-- Every four-cup contains both marked vertices. -/
def EveryFour (w : Word 17) (s : Gap) : Prop :=
  ∀ a b c d : I, a < b → b < c → c < d → w a b c=true → w b c d=true →
    s.castSucc ∈ [a,b,c,d] ∧ s.succ ∈ [a,b,c,d]

def SharedSix (w : Word 17) (s : Gap) : Prop :=
  ∃ f : Fin 6 ↪o I, (∀ i, f i ≠ s.castSucc ∧ f i ≠ s.succ) ∧ Consecutive w false f

private theorem make_six {w : Word 17} {s : Gap} {a b c d e f : I}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (outside : s.castSucc ∉ [a,b,c,d,e,f] ∧ s.succ ∉ [a,b,c,d,e,f])
    (one : w a b c=false) (two : w b c d=false) (three : w c d e=false)
    (four : w d e f=false) : SharedSix w s := by
  let g : Fin 6 → I := ![a,b,c,d,e,f]
  have inc : StrictMono g := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i <;> first | exact ab | exact bc | exact cd | exact de | exact ef)
  refine ⟨OrderEmbedding.ofStrictMono g inc,?_,?_⟩
  · intro i
    have member : g i ∈ [a,b,c,d,e,f] := by fin_cases i <;> simp [g]
    change g i ≠ _ ∧ g i ≠ _
    exact ⟨fun h=>outside.1 (h ▸ member),fun h=>outside.2 (h ▸ member)⟩
  · intro i j k ij jk
    have : (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=3) ∨
      (i=2 ∧ j=3 ∧ k=4) ∨ (i=3 ∧ j=4 ∧ k=5) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption

def gaps : List Gap := [2,3,4,5,6,7,8,9,10,11,12,13]
private theorem in_gaps (s : Gap) (hs : 2 ≤ s.val ∧ s.val ≤ 13) : s ∈ gaps := by
  revert s
  decide +kernel

private def push (n : Nat) (i : I) := 17*n+i.val
private def digit (n : Nat) : I := ⟨n%17,Nat.mod_lt _ (by decide)⟩
private theorem pop_push (n : Nat) (i : I) : push n i / 17 = n := by dsimp [push];omega
private theorem digit_push (n : Nat) (i : I) : digit (push n i) = i := by
  apply Fin.ext;dsimp [digit,push];omega

def index (k : Nat) (a b c : I) := push (push (push k a) b) c
def pivot (s : Gap) : Nat := index 4 0 0 s.castSucc
def red (a b c : I) := index 0 a b c

def valuation (s : Gap) (w : Word 17) (M : ChainModel w) (n : Nat) : Prop :=
  let v := n/17
  let u := v/17
  let k := u/17
  if k=4 then digit n=s.castSucc else if k=0 then w (digit u) (digit v) (digit n)=true
  else M.chain false k (digit u) (digit v) (digit n)

private theorem val_index {s w M} (k : Nat) (a b c : I) :
    valuation s w M (index k a b c) ↔
      if k=4 then c=s.castSucc else if k=0 then w a b c=true else M.chain false k a b c := by
  simp only [valuation,index,pop_push,digit_push]
private theorem val_red {s w M} (a b c : I) : valuation s w M (red a b c) ↔ w a b c=true := by
  simp [red,val_index]
private theorem val_pivot {s w M} (j : Gap) : valuation s w M (pivot j) ↔ j=s := by
  simp [pivot,val_index]

def capLit (k : Nat) (a b c : I) : Sat.Literal :=
  if k=0 then .neg (red a b c) else .pos (index k a b c)
def flip : Sat.Literal → Sat.Literal
  | .pos n => .neg n
  | .neg n => .pos n
private theorem cap_neg {s w M} (k : Nat) (hk : k < 4) (a b c : I) (ab : a < b) (bc : b < c) :
    Sat.Valuation.neg (valuation s w M) (capLit k a b c) ↔ ¬M.chain false k a b c := by
  by_cases k0 : k=0
  · subst k; simp [capLit,Sat.Valuation.neg,val_red,M.initial false _ _ _ ab bc]
  · simp [capLit,k0,Sat.Valuation.neg,val_index,show k≠4 by omega]

private theorem flipped {v : Sat.Valuation} (l : Sat.Literal) :
    v.neg (flip l) ↔ ¬v.neg l := by cases l <;> simp [Sat.Valuation.neg,flip]

inductive Rule where
  | pick
  | distinct (i j : Gap)
  | before (s : Gap) (i : I)
  | after (s : Gap) (i : I)
  | four (a b c d : I)
  | stop (a b c d : I)
  | extend (k : Nat) (a b c d : I)
  | threeSix (a b c m : I)
  | fourFive (a b c i j : I)
  | common (a b c d e f : I)
  deriving Inhabited, Lean.ToExpr

def Rule.valid : Rule → Prop
  | .pick => True
  | .distinct i j => i≠j
  | .before s i => i < s.castSucc
  | .after s i => s.succ < i
  | .four a b c d | .stop a b c d => a < b ∧ b < c ∧ c < d
  | .extend k a b c d => k < 3 ∧ a < b ∧ b < c ∧ c < d
  | .threeSix a b c m => a < b ∧ b < c ∧ a < m ∧ m < c
  | .fourFive a b c i j => a < b ∧ b < c ∧ a < i ∧ i < j ∧ j < c
  | .common a b c d e f => a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f
instance (r : Rule) : Decidable r.valid := by cases r <;> unfold Rule.valid <;> infer_instance
def pivots (ls : List Gap) : Sat.Clause := ls.map fun s=>.pos (pivot s)

def Rule.row : Rule → Sat.Clause
  | .pick => pivots gaps
  | .distinct i j => [.neg (pivot i),.neg (pivot j)]
  | .before s i => [.neg (pivot s),.neg (red i s.castSucc s.succ)]
  | .after s i => [.neg (pivot s),.pos (red s.castSucc s.succ i)]
  | .four a b c d => .neg (red a b c) :: .neg (red b c d) ::
      pivots (gaps.filter (fun s => decide (s.castSucc ∈ [a,b,c,d] ∧ s.succ ∈ [a,b,c,d])))
  | .stop a b c d => [flip (capLit 3 a b c),.pos (red b c d)]
  | .extend k a b c d => [flip (capLit k a b c),.pos (red b c d),capLit (k+1) a c d]
  | .threeSix a b c m => [flip (capLit 3 a b c),.neg (red a m c)]
  | .fourFive a b c i j => [flip (capLit 2 a b c),.neg (red a i j),.neg (red i j c)]
  | .common a b c d e f => .pos (red a b c) :: .pos (red b c d) :: .pos (red c d e) :: .pos (red d e f) ::
      pivots (gaps.filter (fun s => decide (s.castSucc ∈ [a,b,c,d,e,f] ∨ s.succ ∈ [a,b,c,d,e,f])))

private theorem pivots_sat {s w M} {ls : List Gap} (h : s∈ls) :
    Sat.Valuation.satisfies (valuation s w M) (pivots ls) := by
  induction ls with
  | nil => simp at h
  | cons x xs ih =>
    change (¬valuation s w M (pivot x)) → _
    intro off
    exact ih ((List.mem_cons.mp h).resolve_left (fun eq=>off (val_pivot x |>.mpr eq.symm)))

theorem valid_row {s : Gap} {w : Word 17} (M : ChainModel w) (hs : 2 ≤ s.val ∧ s.val ≤ 13)
    (first : ∀i, i < s.castSucc → w i s.castSucc s.succ=false)
    (last : ∀i, s.succ < i → w s.castSucc s.succ i=true) (four : EveryFour w s) (no : ¬SharedSix w s)
    (r : Rule) (checked : r.valid) : Sat.Valuation.satisfies (valuation s w M) r.row := by
  have member := in_gaps s hs
  cases r with
  | pick => exact pivots_sat member
  | distinct i j =>
    change valuation s w M (pivot i) → valuation s w M (pivot j) → False
    intro hi hj; exact checked ((val_pivot i |>.mp hi).trans (val_pivot j |>.mp hj).symm)
  | before q i =>
    change valuation s w M (pivot q) → valuation s w M (red i q.castSucc q.succ) → False
    intro sel pos
    obtain rfl := (val_pivot _).mp sel
    simpa only [first _ checked,Bool.false_eq_true] using (val_red _ _ _).mp pos
  | after q i =>
    change valuation s w M (pivot q) → (¬valuation s w M (red q.castSucc q.succ i)) → False
    intro sel missing
    obtain rfl := (val_pivot _).mp sel
    exact missing ((val_red _ _ _).mpr (last _ checked))
  | four a b c d =>
    obtain ⟨ab,bc,cd⟩:=checked
    intro x y
    exact pivots_sat (List.mem_filter.mpr ⟨member,decide_eq_true (four _ _ _ _ ab bc cd
      ((val_red _ _ _).mp x) ((val_red _ _ _).mp y))⟩)
  | stop a b c d =>
    obtain ⟨ab,bc,cd⟩:=checked
    intro x y
    have path := not_not.mp (((flipped _).mp x) ∘ ((cap_neg 3 (by decide) a b c ab bc).mpr))
    exact M.noSeven false _ _ _ _ cd path (Bool.eq_false_iff.mpr (fun h=>y ((val_red _ _ _).mpr h)))
  | extend k a b c d =>
    obtain ⟨bound,ab,bc,cd⟩:=checked
    intro x y z
    have path := not_not.mp (((flipped _).mp x) ∘ ((cap_neg k (by omega) a b c ab bc).mpr))
    exact (cap_neg (k+1) (by omega) a c d (ab.trans bc) cd).mp z
      (M.extend false _ _ _ _ _ bound cd path (Bool.eq_false_iff.mpr (fun h=>y ((val_red _ _ _).mpr h))))
  | threeSix a b c m =>
    obtain ⟨ab,bc,am,mc⟩:=checked
    intro x y
    have path := not_not.mp (((flipped _).mp x) ∘ ((cap_neg 3 (by decide) a b c ab bc).mpr))
    exact M.mixed 0 3 a c (by decide) ⟨M.record _ _ _ _ _ ((M.initial true _ _ _ am mc).mpr
      ((val_red _ _ _).mp y)), M.record _ _ _ _ _ path⟩
  | fourFive a b c i j =>
    obtain ⟨ab,bc,ai,ij,jc⟩:=checked
    intro x y z
    have path := not_not.mp (((flipped _).mp x) ∘ ((cap_neg 2 (by decide) a b c ab bc).mpr))
    have start := (M.initial true _ _ _ ai ij).mpr ((val_red _ _ _).mp y)
    have finish := M.extend true 0 _ _ _ _ (by decide) jc start ((val_red _ _ _).mp z)
    exact M.mixed 1 2 a c (by decide) ⟨M.record _ _ _ _ _ finish, M.record _ _ _ _ _ path⟩
  | common a b c d e f =>
    obtain ⟨ab,bc,cd,de,ef⟩:=checked
    intro x y z t
    apply pivots_sat
    apply List.mem_filter.mpr
    refine ⟨member,decide_eq_true ?_⟩
    by_contra! miss
    apply no
    exact make_six ab bc cd de ef miss
      (Bool.eq_false_iff.mpr (fun h=>x ((val_red _ _ _).mpr h)))
      (Bool.eq_false_iff.mpr (fun h=>y ((val_red _ _ _).mpr h)))
      (Bool.eq_false_iff.mpr (fun h=>z ((val_red _ _ _).mpr h)))
      (Bool.eq_false_iff.mpr (fun h=>t ((val_red _ _ _).mpr h)))

#print axioms valid_row
end E107CommonSixCap
