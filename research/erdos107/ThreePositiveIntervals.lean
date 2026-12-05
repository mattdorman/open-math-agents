import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Tactic.Tauto

/-! # Packing three positive turns into fourteen ordered labels

The certificate consists of increasing tuples used by four direct chain
constraints. The signs of all triples are arbitrary. Every source tuple is
checked for its index inequalities, and a unit-propagation trace for the selected clauses
is replayed in the kernel.
-/

namespace E107ThreeIntervals

abbrev I := Fin 14
abbrev Word := I → I → I → Prop

inductive Row where
  | cup (a b c d : I)
  | cap (a b c d e f g : I)
  | chord (a b c d e f m : I)
  | pack (a b c d e f g h i : I)
  deriving DecidableEq

def Row.ordered : Row → Bool
  | .cup a b c d => decide (a<b ∧ b<c ∧ c<d)
  | .cap a b c d e f g => decide (a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g)
  | .chord a b c d e f m => decide (a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ a<m ∧ m<f)
  | .pack a b c d e f g h i => decide (a<b ∧ b<c ∧ c≤d ∧ d<e ∧ e<f ∧ f≤g ∧ g<h ∧ h<i)

def Row.witness (w : Word) : Row → Prop
  | .cup a b c d => w a b c ∧ w b c d
  | .cap a b c d e f g => ¬w a b c ∧ ¬w b c d ∧ ¬w c d e ∧ ¬w d e f ∧ ¬w e f g
  | .chord a b c d e f m => ¬w a b c ∧ ¬w b c d ∧ ¬w c d e ∧ ¬w d e f ∧ w a m f
  | .pack a b c d e f g h i => w a b c ∧ w d e f ∧ w g h i

open Std.Internal

private def code (a b c : I) : ℕ := 196*a.val+14*b.val+c.val
private def pos (a b c : I) := Sat.Literal.pos (code a b c)
private def neg (a b c : I) := Sat.Literal.neg (code a b c)

private def clause : Row → Sat.Clause
  | .cup a b c d => [neg a b c, neg b c d]
  | .cap a b c d e f g => [pos a b c, pos b c d, pos c d e, pos d e f, pos e f g]
  | .chord a b c d e f m => [pos a b c, pos b c d, pos c d e, pos d e f, neg a m f]
  | .pack a b c d e f g h i => [neg a b c, neg d e f, neg g h i]

private def val (w : Word) (t : ℕ) : Prop := ∃ a b c, code a b c=t ∧ w a b c

private theorem val_code (w : Word) (i j k : I) : val w (code i j k) ↔ w i j k := by
  constructor
  · rintro ⟨a,b,c,h,yes⟩
    unfold code at h
    have ha : a=i := Fin.ext (by omega)
    have hb : b=j := Fin.ext (by omega)
    have hc : c=k := Fin.ext (by omega)
    simpa only [ha,hb,hc] using yes
  · exact fun yes => ⟨i,j,k,rfl,yes⟩

private theorem sat_of_missed (w : Word) (r : Row) (missed : ¬r.witness w) :
    Sat.Valuation.satisfies (val w) (clause r) := by
  cases r <;> simp only [Row.witness,clause,pos,neg,Sat.Valuation.satisfies,Sat.Valuation.neg,val_code] at *
  all_goals tauto

private def core : List Row := [
  .cup 1 2 3 4,
  .cup 2 3 4 5,
  .cup 2 3 5 6,
  .cup 3 4 5 6,
  .cup 3 4 5 7,
  .cup 3 4 5 8,
  .cup 3 4 5 9,
  .cup 3 4 6 7,
  .cup 3 4 7 9,
  .cup 3 4 8 9,
  .cup 3 4 8 10,
  .cup 3 4 9 10,
  .cup 3 5 9 10,
  .cup 3 7 9 11,
  .cup 4 5 6 7,
  .cup 4 5 6 9,
  .cup 4 5 7 8,
  .cup 4 5 9 10,
  .cup 4 7 9 11,
  .cup 5 6 7 9,
  .cup 5 7 8 9,
  .cup 5 7 9 10,
  .cup 6 7 8 9,
  .cup 6 7 9 11,
  .cup 7 8 9 10,
  .cup 7 8 10 11,
  .cup 7 9 10 11,
  .cup 8 9 10 11,
  .cup 8 9 11 12,
  .cup 9 11 12 13,
  .cup 10 11 12 13,
  .cap 0 1 2 3 4 5 6,
  .cap 0 1 2 3 4 5 7,
  .cap 0 1 2 3 4 5 9,
  .cap 0 1 2 3 4 5 10,
  .cap 0 1 2 3 4 5 13,
  .cap 0 1 2 3 4 7 9,
  .cap 0 1 2 3 4 7 13,
  .cap 0 1 2 3 4 8 9,
  .cap 0 1 2 3 4 8 13,
  .cap 0 1 2 3 4 9 13,
  .cap 0 1 2 3 7 9 10,
  .cap 0 3 4 5 6 7 9,
  .cap 0 3 4 5 7 9 11,
  .cap 0 4 9 10 11 12 13,
  .cap 0 5 6 7 8 9 10,
  .cap 0 5 9 10 11 12 13,
  .cap 0 7 9 10 11 12 13,
  .cap 0 8 9 10 11 12 13,
  .cap 1 2 3 4 5 6 8,
  .cap 1 2 3 4 5 7 9,
  .cap 1 4 5 6 7 9 10,
  .cap 2 3 4 5 6 7 9,
  .cap 2 3 4 5 7 8 13,
  .cap 2 3 4 5 7 9 11,
  .cap 3 4 5 6 7 8 9,
  .cap 3 4 5 6 7 8 13,
  .cap 3 4 5 7 9 11 12,
  .cap 3 4 5 7 9 11 13,
  .cap 3 4 9 10 11 12 13,
  .cap 3 8 9 10 11 12 13,
  .cap 4 5 6 7 8 9 10,
  .cap 4 5 6 7 8 9 11,
  .cap 4 5 6 7 9 10 11,
  .cap 4 5 7 9 11 12 13,
  .cap 4 5 8 9 10 11 12,
  .cap 4 5 9 10 11 12 13,
  .cap 4 7 9 10 11 12 13,
  .cap 4 8 9 10 11 12 13,
  .cap 5 6 7 8 9 10 11,
  .cap 5 6 9 10 11 12 13,
  .cap 5 7 8 9 10 11 12,
  .cap 5 7 8 9 11 12 13,
  .cap 5 7 8 10 11 12 13,
  .cap 6 7 9 10 11 12 13,
  .cap 7 8 9 10 11 12 13,
  .chord 0 1 2 3 4 6 5,
  .chord 0 1 2 3 4 9 5,
  .chord 0 1 2 3 4 9 7,
  .chord 0 1 2 3 4 9 8,
  .chord 0 1 2 3 5 9 4,
  .chord 3 4 5 6 7 9 8,
  .chord 3 5 6 7 8 9 4,
  .chord 4 5 6 7 8 9 8,
  .chord 4 5 6 7 8 10 9,
  .chord 4 6 7 8 9 10 5,
  .chord 4 8 10 11 12 13 9,
  .chord 4 9 10 11 12 13 5,
  .chord 4 9 10 11 12 13 7,
  .chord 4 9 10 11 12 13 8,
  .chord 7 9 10 11 12 13 8,
  .pack 0 1 2 2 3 4 7 9 11,
  .pack 0 1 2 3 4 5 5 7 9,
  .pack 0 1 2 3 4 5 7 9 11,
  .pack 0 1 2 4 5 6 6 9 10,
  .pack 0 1 2 4 5 6 9 10 11,
  .pack 0 1 2 4 5 7 7 8 10,
  .pack 0 1 2 4 5 7 8 10 11,
  .pack 0 1 2 4 5 7 10 11 12,
  .pack 0 1 2 5 6 8 8 9 10,
  .pack 0 1 2 5 6 8 9 10 11,
  .pack 0 1 2 5 6 8 10 11 12,
  .pack 0 1 2 5 7 9 11 12 13,
  .pack 0 1 2 7 9 11 11 12 13,
  .pack 0 3 4 6 7 8 9 11 12,
  .pack 0 3 4 7 8 9 9 11 12,
  .pack 0 3 4 7 9 10 10 11 12,
  .pack 1 2 3 3 4 5 5 7 9,
  .pack 1 2 3 3 4 5 7 9 11,
  .pack 1 2 3 4 5 6 7 9 11,
  .pack 1 2 3 4 5 7 7 8 9,
  .pack 1 2 3 4 5 7 8 9 10,
  .pack 1 2 3 4 5 7 9 10 11,
  .pack 1 2 3 4 5 7 10 11 12,
  .pack 1 2 3 5 6 7 7 9 11,
  .pack 1 2 3 5 7 8 8 9 10,
  .pack 1 2 3 5 7 9 9 10 11,
  .pack 1 2 3 5 7 9 10 11 12,
  .pack 1 2 3 5 7 9 11 12 13,
  .pack 1 2 3 7 9 11 11 12 13,
  .pack 1 4 5 6 7 8 9 10 11,
  .pack 2 3 4 4 5 6 6 9 10,
  .pack 2 3 4 4 5 6 7 9 11,
  .pack 2 3 4 4 5 6 9 10 11,
  .pack 2 3 4 4 5 6 9 11 13,
  .pack 2 3 4 4 5 7 7 8 9,
  .pack 2 3 4 4 5 7 8 9 11,
  .pack 2 3 4 4 5 7 9 11 12,
  .pack 2 3 4 5 6 7 7 9 11,
  .pack 2 3 4 5 6 7 9 11 13,
  .pack 2 3 4 5 7 9 9 10 11,
  .pack 2 3 4 5 7 9 10 11 12,
  .pack 2 3 4 5 7 9 11 12 13,
  .pack 2 3 4 6 7 8 8 9 10,
  .pack 2 3 4 7 9 11 11 12 13,
  .pack 2 3 7 7 8 9 9 10 11,
  .pack 3 4 5 5 6 7 7 9 11,
  .pack 3 4 5 5 6 7 9 10 11,
  .pack 3 4 5 5 6 7 9 11 12,
  .pack 3 4 5 5 7 9 10 11 12,
  .pack 3 4 5 5 8 9 11 12 13,
  .pack 3 4 5 6 7 8 8 9 10,
  .pack 3 4 5 6 7 8 9 10 11,
  .pack 3 4 5 6 7 8 9 11 12,
  .pack 3 4 5 7 8 9 9 10 11,
  .pack 3 4 5 7 8 9 9 11 12,
  .pack 3 4 5 7 9 10 10 11 12,
  .pack 3 4 5 8 9 10 11 12 13,
  .pack 3 4 5 9 10 11 11 12 13,
  .pack 3 4 7 7 9 11 11 12 13,
  .pack 4 5 6 6 7 8 9 10 11,
  .pack 4 5 6 6 7 8 10 11 12,
  .pack 4 5 6 7 8 9 9 10 11,
  .pack 4 5 6 7 8 9 10 11 12,
  .pack 4 5 6 8 9 10 10 11 12,
  .pack 4 5 7 7 8 9 11 12 13,
  .pack 4 5 7 8 9 10 11 12 13,
  .pack 4 5 7 9 10 11 11 12 13
]

private def dimacsLiteral : Sat.Literal → String
  | .pos k => toString (k+1)
  | .neg k => "-" ++ toString (k+1)

private def dimacs : String :=
  "p cnf 2744 " ++ toString core.length ++ "\n" ++
  String.intercalate "\n" (core.map fun r => String.intercalate " " ((clause r : List Sat.Literal).map dimacsLiteral ++ ["0"]))

private def trace : String :=
"159 -1510 -2338 0 19 104 120 135 150 37 0
160 -1916 -2338 0 159 30 149 158 58 103 117 131 33 0
161 -650 -2338 0 160 31 6 141 148 66 0
162 -862 -2338 0 160 31 17 156 157 72 0
163 -2338 0 30 159 161 162 58 103 119 33 133 0
164 -861 2127 1916 -439 0 163 16 122 71 0
165 -1072 1510 2127 862 1916 -439 0 163 2 20 130 75 59 22 0
166 1510 -1494 2127 862 1916 -439 0 163 23 164 2 165 57 91 22 44 58 106 0
167 1705 2127 862 1916 -439 0 163 164 2 61 76 166 24 129 82 0
168 2127 862 1916 -439 0 2 164 167 25 134 56 129 165 0
169 -1072 1088 862 -439 0 2 129 130 59 0
170 1510 1088 862 -439 0 169 2 44 58 59 105 106 125 56 0
171 862 1916 -439 0 2 168 132 169 170 24 123 64 43 107 0
172 -862 -439 0 163 17 126 127 128 73 0
173 -439 0 1 2 172 171 27 124 131 169 170 14 24 52 121 56 92 42 136 0
174 228 -1494 -1916 862 0 173 153 145 33 50 101 0
175 -1494 -1916 862 0 173 145 153 174 117 55 24 115 53 0
176 1088 650 862 0 173 55 51 24 110 115 53 0
177 650 -1916 862 0 173 176 117 33 96 101 50 0
178 -1916 862 0 28 175 177 4 138 143 62 0
179 -1088 -650 1916 0 173 163 22 140 93 108 48 68 79 9 12 38 89 0
180 921 668 2127 228 17 1283 1494 1072 1916 0 163 45 60 81 83 3 0
181 1283 1494 1072 -650 862 0 173 163 178 179 7 4 63 84 29 65 24 94 109 64 39 147 11 67 13 180 12 85 41 26 87 0
182 1494 1072 -650 862 0 163 178 179 4 181 142 144 76 65 147 24 64 0
183 1072 -650 862 0 173 163 178 179 4 182 25 146 65 24 94 109 64 147 69 49 10 80 40 12 90 0
184 -650 862 0 163 178 179 183 137 139 65 0
185 -1072 862 0 163 173 184 176 22 178 15 20 75 118 33 50 102 0
186 -2127 862 0 173 185 184 176 178 118 33 102 50 152 154 155 70 0
187 862 0 173 163 178 184 176 22 186 91 54 21 76 116 33 100 50 16 95 71 0
188 -650 0 187 5 0
189 -1087 0 187 17 0
190 228 17 652 -108 2127 1916 0 173 163 79 38 12 89 0
191 -228 2127 1916 0 187 189 111 112 72 0
192 228 652 1916 -108 2127 0 189 163 187 190 97 98 74 0
193 2127 1509 1916 0 163 48 68 9 191 192 0
194 -2127 1072 1916 0 187 173 188 99 114 32 152 154 155 70 0
195 17 2127 1916 0 188 163 173 191 34 36 18 88 47 12 78 0
196 2127 1916 0 189 163 187 195 97 98 74 0
197 1916 0 187 173 188 196 99 114 194 32 15 0
198 -1509 0 197 27 0
199 -1705 0 197 28 0
200 -228 0 197 187 113 0
201 17 0 188 197 199 173 200 32 35 15 151 153 46 86 77 8 0
202 -861 0 201 197 96 0
203 -1073 0 201 197 101 0
204 -1495 0 201 187 97 0
205 -1720 0 201 187 98 0
206 -2127 0 201 187 99 0
207 0 203 202 200 173 188 50 0"

elab "verify_three_intervals" : term => do
  let (_,_,_,proof) ← Mathlib.Tactic.Sat.fromLRATAux dimacs trace (← Lean.Elab.Term.mkAuxName `threeIntervals)
  return proof

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem certificate : Sat.Fmla.proof (core.map clause) [] := verify_three_intervals
private theorem ordered_core : core.all Row.ordered = true := by decide +kernel

/-- Fourteen ordered labels force two consecutive positive turns, a negative
seven-chain, a negative six-chain with a positive turn on its endpoint
chord, or three positive triples with disjoint open index intervals. -/
theorem unavoidable (w : Word) : ∃ r : Row, r.ordered=true ∧ r.witness w := by
  by_contra! none
  apply certificate (val w)
  constructor
  intro c mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  exact sat_of_missed w r (none r (List.all_eq_true.mp ordered_core r hr))

#print axioms unavoidable
end E107ThreeIntervals
