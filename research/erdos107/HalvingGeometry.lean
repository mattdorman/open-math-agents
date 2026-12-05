import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Bitwise

/-! Exact inherited-order predicates for a counterexample to normalized discard-one halving. -/
namespace NormalizedHalving
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
abbrev I := Fin 15
def xs : Array ℤ := #[0,106832,1968915,1969132,2055317,3784856,3784905,3959601,3959951,4904911,14928960,14928963,14933492,21537877,1000000000]
def ys : Array ℤ := #[0,-131837936,-10711523,-4841171,-4944803,-9366169,-9803674,-9716253,-9802022,-90717953,-4783300,-4839185,-37181389,-4840791,0]
def xx (i:I) : ℤ := xs[i.val]!
def yy (i:I) : ℤ := ys[i.val]!
def area (a b c:I) : ℤ := (xx b-xx a)*(yy c-yy a)-(yy b-yy a)*(xx c-xx a)
def four (a b c d:I) := area a b c * area a b d * area a c d * area b c d
def signBits : Array (Array Nat) := #[#[0x0,0x7ffc,0x7df8,0x6c90,0x6c00,0x6c98,0x7db8,0x6c10,0x6cb8,0x7dfc,0x6000,0x6400,0x6db8,0x4000,0x0],#[0x0,0x0,0x19,0x1,0x9,0x1d,0x3d,0x7d,0xfd,0x5fd,0x1fd,0x7fd,0xffd,0x1ffd,0x3ffd],#[0x202,0x7fe0,0x0,0x3,0xb,0x19,0xb9,0x39,0x4f9,0x7df8,0xf9,0x5f9,0x6df9,0xdf9,0x2df9],#[0x1366,0x7ff4,0x7ff0,0x0,0x6c01,0x6d90,0x7db0,0x6c11,0x6c90,0x7df0,0x4001,0x4401,0x6db0,0x4c01,0x1],#[0x13ee,0x7fe4,0x7fe0,0x13e6,0x0,0x7d80,0x7da0,0x7c00,0x7c80,0x7de0,0x9,0x409,0x6c00,0xc09,0x2c09],#[0x1346,0x7fc0,0x7fc2,0x1247,0x24f,0x0,0x7f80,0x6c19,0x6c98,0x7d80,0x19,0x419,0x6d90,0xc19,0x2c19],#[0x206,0x7f80,0x7f02,0x207,0x20f,0x1f,0x0,0x3d,0x6cb9,0x7da0,0xb9,0x4b9,0x6db9,0xcb9,0x2cb9],#[0x136e,0x7f00,0x7f42,0x1366,0x36f,0x1346,0x7f02,0x0,0x7e00,0x7c00,0x39,0x439,0x6c10,0xc39,0x2c39],#[0x1246,0x7e00,0x7a02,0x1267,0x26f,0x1247,0x1206,0x7f,0x0,0x7c80,0xfd,0x4f9,0x6c90,0xcf9,0x2cf9],#[0x2,0x7800,0x3,0x7,0xf,0x5f,0x1f,0x17f,0x7f,0x0,0x1ff,0x5fd,0xdfd,0x1dfd,0x3dfd],#[0x1bfe,0x7a00,0x7b02,0x3bf6,0x7be6,0x7bc6,0x7b06,0x7b46,0x7a02,0x7800,0x0,0x7000,0x6000,0x4001,0x9],#[0x13fe,0x7000,0x7202,0x33f6,0x73e6,0x73c6,0x7306,0x7346,0x7206,0x7002,0x3ff,0x0,0x6400,0x4401,0x409],#[0x246,0x6000,0x202,0x247,0x3ef,0x24f,0x206,0x36f,0x26f,0x6002,0xbff,0x3ff,0x0,0xdfd,0x2dfd],#[0x1ffe,0x4000,0x5202,0x13f6,0x53e6,0x53c6,0x5306,0x5346,0x5206,0x4002,0x1bfe,0x13fe,0x4202,0x0,0xc09],#[0x3ffe,0x0,0x1202,0x3ff6,0x13e6,0x13c6,0x1306,0x1346,0x1206,0x2,0x3bf6,0x33f6,0x202,0x13f6,0x0]]
def turnsUp (a b c:I) : Bool := ((signBits[a.val]!)[b.val]!).testBit c.val
def fourCheck (a b c d:I) : Bool :=
  if a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d then true
  else (turnsUp a b c == turnsUp a b d) == (turnsUp a c d == turnsUp b c d)
def Poly (T:Finset I) : Prop := ∀ a∈T, ∀ b∈T, ∀ c∈T, ∀ d∈T, 0≤four a b c d
def Cup (T:Finset I) : Prop := ∀ a∈T, ∀ b∈T, ∀ c∈T, a<b → b<c → 0 < area a b c
def Good (k:Nat) (S:Finset I) : Prop :=
  (∀ T⊆S, T.card=k → ¬Poly T) ∧ (∀ T⊆S, T.card=k-1 → ¬Cup T)

theorem ordered : StrictMono xx := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
theorem general (a:I) : ∀ b c:I, a≠b → a≠c → b≠c → area a b c≠0 := by
  fin_cases a <;> decide +kernel
theorem signs (a:I) : ∀ b c:I, turnsUp a b c=decide (0 < area a b c) := by
  fin_cases a <;> decide +kernel
set_option maxRecDepth 12000 in
theorem fours (a:I) : ∀ b c d:I, fourCheck a b c d=decide (0≤four a b c d) := by
  fin_cases a <;> decide +kernel
def polygonSix (a b c d e f:I) : Bool := fourCheck a b c d && fourCheck a b c e && fourCheck a b c f && fourCheck a b d e && fourCheck a b d f && fourCheck a b e f && fourCheck a c d e && fourCheck a c d f && fourCheck a c e f && fourCheck a d e f && fourCheck b c d e && fourCheck b c d f && fourCheck b c e f && fourCheck b d e f && fourCheck c d e f
private theorem ban6 (a:I) : ∀ b:I, a<b → ∀ c:I, b<c → ∀ d:I, c<d → ∀ e:I, d<e →
    ∀ f:I, e<f → polygonSix a b c d e f=false := by
  fin_cases a <;> decide +kernel
private theorem ban5 (a:I) : ∀ b:I, a<b → ∀ c:I, b<c → ∀ d:I, c<d → ∀ e:I, d<e →
    (turnsUp a b c && turnsUp b c d && turnsUp c d e)=false := by
  fin_cases a <;> decide +kernel

theorem admissible : Good 6 univ := by
  constructor
  · intro T _ size h
    let f:=T.orderEmbOfFin size
    have hit (i:Fin 6) : f i∈T := T.orderEmbOfFin_mem size i
    have yes (a b c d:Fin 6) : fourCheck (f a) (f b) (f c) (f d)=true := by
      rw [fours,decide_eq_true_eq]
      exact h _ (hit a) _ (hit b) _ (hit c) _ (hit d)
    have good : polygonSix (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)=true := by simp [polygonSix,yes]
    have no:=ban6 (f 0) (f 1) (f.strictMono (by decide)) (f 2) (f.strictMono (by decide)) (f 3)
      (f.strictMono (by decide)) (f 4) (f.strictMono (by decide)) (f 5) (f.strictMono (by decide))
    simp_all
  · intro T _ size h
    have count : T.card=5 := size
    let f:=T.orderEmbOfFin count
    have hit (i:Fin 5) : f i∈T := T.orderEmbOfFin_mem count i
    have yes (a b c:Fin 5) (ab:a<b) (bc:b<c) : turnsUp (f a) (f b) (f c)=true := by
      rw [signs,decide_eq_true_eq]
      exact h _ (hit a) _ (hit b) _ (hit c) (f.strictMono ab) (f.strictMono bc)
    have no:=ban5 (f 0) (f 1) (f.strictMono (by decide)) (f 2) (f.strictMono (by decide)) (f 3)
      (f.strictMono (by decide)) (f 4) (f.strictMono (by decide))
    rw [yes 0 1 2 (by decide) (by decide),yes 1 2 3 (by decide) (by decide),yes 2 3 4 (by decide) (by decide)] at no
    contradiction

inductive Rule where
  | edge (polygon red:Bool) (points:List I)
  | omit (a b:I)
def polyList (s:List I) := s.all fun a=>s.all fun b=>s.all fun c=>s.all fun d=>fourCheck a b c d
def cupList (s:List I) := s.all fun a=>s.all fun b=>s.all fun c=>decide ((a<b ∧ b<c) → turnsUp a b c=true)
def valid : Rule → Bool
  | .omit a b => decide (a≠b)
  | .edge true _ s => decide (s.toFinset.card=5) && polyList s
  | .edge false _ s => decide (s.toFinset.card=4) && cupList s

theorem excludes_member {kind red : Bool} {s:List I} (checked : valid (.edge kind red s)=true)
    {T:Finset I} (good : Good 5 T) : ¬∀i∈s, i∈T := by
  intro all
  have subset : s.toFinset⊆T := fun i hi=>all i (List.mem_toFinset.mp hi)
  cases kind
  · have h : s.toFinset.card=4 ∧ cupList s=true := by simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using checked
    apply good.2 _ subset h.1
    intro a ha b hb c hc ab bc
    have pair : ∀ a∈s,∀ b∈s,∀ c∈s,(a<b ∧ b<c) → turnsUp a b c=true := by
      simpa only [cupList,List.all_eq_true,decide_eq_true_eq] using h.2
    have ver:=pair a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) ⟨ab,bc⟩
    rwa [signs,decide_eq_true_eq] at ver
  · have h : s.toFinset.card=5 ∧ polyList s=true := by simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using checked
    apply good.1 _ subset h.1
    intro a ha b hb c hc d hd
    have quad : ∀ a∈s,∀ b∈s,∀ c∈s,∀ d∈s,fourCheck a b c d=true := by
      simpa only [polyList,List.all_eq_true] using h.2
    have ver:=quad a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) d (List.mem_toFinset.mp hd)
    rwa [fours,decide_eq_true_eq] at ver

private def label (w i:Nat) : I := Fin.ofNat 15 ((w >>> (3+4*i))%16)
def decode (w:Nat) : Rule :=
  let k:=w%8
  if k=0 then .omit (label w 0) (label w 1) else
    let q:=[label w 0,label w 1,label w 2,label w 3]
    .edge (decide (3≤k)) (decide (k=2 ∨ k=4)) (if 3≤k then q++[label w 4] else q)
private def batch0 : List Rule := [3315843,4888707,6461571,6461572,4921475,4921476,4987011,4987012,6559875,3317891,3317892,4890755,4890756,4923523,4923524,4432003,4432004,4956291,4956292,4989059,4989060,4991107,4991108,6563971].map decode
private theorem valid0 : (batch0.all valid)=true := by decide +kernel
private def batch1 : List Rule := [6563972,3315971,3315972,6461699,6461700,6560003,6560004,3318019,3318020,3875075,3875076,4432131,4432132,6564099,6564100,6498691,6498692,6596995,6596996,6566275,6566276,6603139,6603140,4436483].map decode
private theorem valid1 : (batch1.all valid)=true := by decide +kernel
private def batch2 : List Rule := [4436484,6566531,6566532,6603395,6603396,4434187,4434188,6531339,6531340,4991243,4991244,6564107,6564108,5548299,6105355,6629643,6629644,7153931,7153932,7678219,6662411,7186699,7186700,7710987].map decode
private theorem valid2 : (batch2.all valid)=true := by decide +kernel
private def batch3 : List Rule := [7710988,7776523,7776524,4993291,6566155,6566156,5550347,5550348,6107403,6107404,6631692,7155979,7155980,7680267,7680268,6664460,7188747,7713035,7713036,7778571,7778572,6109451,6109452,6633740].map decode
private theorem valid3 : (batch3.all valid)=true := by decide +kernel
private def batch4 : List Rule := [7158028,7682316,6666507,7715083,7715084,7780619,7780620,6668555,6668556,7782667,7782668,3318155,3318156,4891019,4891020,4923787,4923788,4432267,4432268,4956555,4956556,4989323,4989324,5552907].map decode
private theorem valid4 : (batch4.all valid)=true := by decide +kernel
private def batch5 : List Rule := [5552908,6109963,6109964,6634251,6634252,7158539,7158540,7682827,7682828,6667019,6667020,7191308,7715596,7781131,7781132,7791755,7791756,3318163,3318164,4891027,4891028,3875219,3875220,4923795].map decode
private theorem valid5 : (batch5.all valid)=true := by decide +kernel
private def batch6 : List Rule := [4923796,4432275,4432276,4956563,4956564,4989331,4989332,6594964,6597011,6597012,6601107,6601108,6603155,6603156,6113683,6113684,6637971,6637972,7162260,6670739,7195028,7229844,6113811,6113812].map decode
private theorem valid6 : (batch6.all valid)=true := by decide +kernel
private def batch7 : List Rule := [7162387,7162388,7686675,7686676,7195155,7719444,7784979,7784980,7754259,7754260,7791123,7791124,6601364,6603411,6603412,6113939,6638227,6638228,7162515,7162516,7686803,6670995,6670996,7719571].map decode
private theorem valid7 : (batch7.all valid)=true := by decide +kernel
private def batch8 : List Rule := [7719572,7785107,7785108,7230099,7230100,7754387,7754388,7232148,7791251,7791252,6603539,6114067,6638355,6638356,7162643,7686931,7686932,6671123,6671124,7195412,7719699,7719700,7785235,7785236].map decode
private theorem valid8 : (batch8.all valid)=true := by decide +kernel
private def batch9 : List Rule := [7756564,7791379,7791380,6114195,6114196,6638483,6638484,7162772,7687060,6671251,6671252,7719828,7785363,7785364,7230356,7754644,7791507,7791508,6671379,6671380,7195667,7195668,7719955,7785491].map decode
private theorem valid9 : (batch9.all valid)=true := by decide +kernel
private def batch10 : List Rule := [7785492,7232531,7232532,7756819,7756820,7791635,7791636,4434459,4434460,4436507,4436508,7160604,7193372,7230236,7232283,6109859,7781028,7684771,7783076,7230115,7754404,7684900,7754532,7232292].map decode
private theorem valid10 : (batch10.all valid)=true := by decide +kernel
private def batch11 : List Rule := [7754659,7754660,7791524,7791652,6603564,7783212,7162667,7785260,7230251,7754539,7232299,6112180,7160755,7160756,7685044,7717812,7783347,7783348,6114227,6114228,6638515,6638516,7162803,7162804].map decode
private theorem valid11 : (batch11.all valid)=true := by decide +kernel
private def batch12 : List Rule := [7687091,7687092,6671283,6671284,7195571,7195572,7719859,7719860,7785395,7785396,7230387,7230388,7754675,7754676,7232436,7791539,6638652,7687227,6671420,7785532,7230523,7230524,7232572,102529].map decode
private theorem valid12 : (batch12.all valid)=true := by decide +kernel
private def batch13 : List Rule := [135297,135298,346241,346242,241921,241922,344321,344322,450817,450818,483585,483586,336257,336258,369025,369026,434561,434562,467329,467330,342401,342402,375169,375170].map decode
private theorem valid13 : (batch13.all valid)=true := by decide +kernel
private def batch14 : List Rule := [440705,440706,473473,473474,479617,479618,481665,485761,485762,342657,342658,375425,375426,440961,440962,473729,473730,344833,344834,377601,377602,443137,443138,475905].map decode
private theorem valid14 : (batch14.all valid)=true := by decide +kernel
private def batch15 : List Rule := [475906,451329,451330,484097,484098,486657,486658,486785,486786,342681,342682,375449,375450,440985,440986,473753,473754,344729,344730,377497,377498,443033,443034,475801].map decode
private theorem valid15 : (batch15.all valid)=true := by decide +kernel
private def batch16 : List Rule := [475802,344857,344858,377625,377626,443161,443162,475929,475930,451353,451354,484121,484122,342689,342690,375457,375458,440993,440994,473761,473762,344737,344738,377505].map decode
private theorem valid16 : (batch16.all valid)=true := by decide +kernel
private def batch17 : List Rule := [377506,443041,443042,475809,475810,451233,451234,484001,484002,344865,344866,377633,377634,443169,443170,475937,475938,451361,451362,484129,484130,451489,451490,484257].map decode
private theorem valid17 : (batch17.all valid)=true := by decide +kernel
private def batch18 : List Rule := [484258,451617,451618,484385,484386,344873,344874,377641,377642,443177,443178,475945,475946,346921,346922,379689,379690,412457,412458,445225,445226,477993,477994,451369].map decode
private theorem valid18 : (batch18.all valid)=true := by decide +kernel
private def batch19 : List Rule := [451370,484137,484138,347193,347194,379961,379962,412729,412730,445497,445498,478265,478266,451641,451642,484409,484410,452049,452050,484817,484818,486865,486866,128].map decode
private theorem valid19 : (batch19.all valid)=true := by decide +kernel
private def batch20 : List Rule := [256,384,512,640,768,896,1024,1152,1280,1408,1536,1664,1792,264,392,520,648,776,904,1032,1160,1288,1416,1544].map decode
private theorem valid20 : (batch20.all valid)=true := by decide +kernel
private def batch21 : List Rule := [1672,1800,400,528,656,784,912,1040,1168,1296,1424,1552,1680,1808,536,664,792,920,1048,1176,1304,1432,1560,1688].map decode
private theorem valid21 : (batch21.all valid)=true := by decide +kernel
private def batch22 : List Rule := [1816,672,800,928,1056,1184,1312,1440,1568,1696,1824,808,936,1064,1192,1320,1448,1576,1704,1832,944,1072,1200,1328].map decode
private theorem valid22 : (batch22.all valid)=true := by decide +kernel
private def batch23 : List Rule := [1456,1584,1712,1840,1080,1208,1336,1464,1592,1720,1848,1216,1344,1472,1600,1728,1856,1352,1480,1608,1736,1864,1488,1616].map decode
private theorem valid23 : (batch23.all valid)=true := by decide +kernel
private def batch24 : List Rule := [1744,1872,1624,1752,1880,1760,1888,1896].map decode
private theorem valid24 : (batch24.all valid)=true := by decide +kernel
private theorem join_valid (l r:List Rule) (hl : l.all valid=true) (hr : r.all valid=true) :
    (l++r).all valid=true := by rw [List.all_append,hl,hr];rfl
private def block1_3 : List Rule := batch1++batch2
private theorem p1_3 : block1_3.all valid=true := join_valid batch1 batch2 valid1 valid2
private def block0_3 : List Rule := batch0++block1_3
private theorem p0_3 : block0_3.all valid=true := join_valid batch0 block1_3 valid0 p1_3
private def block4_6 : List Rule := batch4++batch5
private theorem p4_6 : block4_6.all valid=true := join_valid batch4 batch5 valid4 valid5
private def block3_6 : List Rule := batch3++block4_6
private theorem p3_6 : block3_6.all valid=true := join_valid batch3 block4_6 valid3 p4_6
private def block0_6 : List Rule := block0_3++block3_6
private theorem p0_6 : block0_6.all valid=true := join_valid block0_3 block3_6 p0_3 p3_6
private def block7_9 : List Rule := batch7++batch8
private theorem p7_9 : block7_9.all valid=true := join_valid batch7 batch8 valid7 valid8
private def block6_9 : List Rule := batch6++block7_9
private theorem p6_9 : block6_9.all valid=true := join_valid batch6 block7_9 valid6 p7_9
private def block10_12 : List Rule := batch10++batch11
private theorem p10_12 : block10_12.all valid=true := join_valid batch10 batch11 valid10 valid11
private def block9_12 : List Rule := batch9++block10_12
private theorem p9_12 : block9_12.all valid=true := join_valid batch9 block10_12 valid9 p10_12
private def block6_12 : List Rule := block6_9++block9_12
private theorem p6_12 : block6_12.all valid=true := join_valid block6_9 block9_12 p6_9 p9_12
private def block0_12 : List Rule := block0_6++block6_12
private theorem p0_12 : block0_12.all valid=true := join_valid block0_6 block6_12 p0_6 p6_12
private def block13_15 : List Rule := batch13++batch14
private theorem p13_15 : block13_15.all valid=true := join_valid batch13 batch14 valid13 valid14
private def block12_15 : List Rule := batch12++block13_15
private theorem p12_15 : block12_15.all valid=true := join_valid batch12 block13_15 valid12 p13_15
private def block16_18 : List Rule := batch16++batch17
private theorem p16_18 : block16_18.all valid=true := join_valid batch16 batch17 valid16 valid17
private def block15_18 : List Rule := batch15++block16_18
private theorem p15_18 : block15_18.all valid=true := join_valid batch15 block16_18 valid15 p16_18
private def block12_18 : List Rule := block12_15++block15_18
private theorem p12_18 : block12_18.all valid=true := join_valid block12_15 block15_18 p12_15 p15_18
private def block19_21 : List Rule := batch19++batch20
private theorem p19_21 : block19_21.all valid=true := join_valid batch19 batch20 valid19 valid20
private def block18_21 : List Rule := batch18++block19_21
private theorem p18_21 : block18_21.all valid=true := join_valid batch18 block19_21 valid18 p19_21
private def block21_23 : List Rule := batch21++batch22
private theorem p21_23 : block21_23.all valid=true := join_valid batch21 batch22 valid21 valid22
private def block23_25 : List Rule := batch23++batch24
private theorem p23_25 : block23_25.all valid=true := join_valid batch23 batch24 valid23 valid24
private def block21_25 : List Rule := block21_23++block23_25
private theorem p21_25 : block21_25.all valid=true := join_valid block21_23 block23_25 p21_23 p23_25
private def block18_25 : List Rule := block18_21++block21_25
private theorem p18_25 : block18_25.all valid=true := join_valid block18_21 block21_25 p18_21 p21_25
private def block12_25 : List Rule := block12_18++block18_25
private theorem p12_25 : block12_25.all valid=true := join_valid block12_18 block18_25 p12_18 p18_25
private def block0_25 : List Rule := block0_12++block12_25
private theorem p0_25 : block0_25.all valid=true := join_valid block0_12 block12_25 p0_12 p12_25
def rules : List Rule := block0_25
theorem correct : ∀ r∈rules, valid r=true := List.all_eq_true.mp (show rules.all valid=true from p0_25)
#print axioms admissible
#print axioms correct
end NormalizedHalving
