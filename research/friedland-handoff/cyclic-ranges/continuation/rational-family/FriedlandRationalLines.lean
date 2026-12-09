import FriedlandTwoFifthsPropagation

/-! # Cofinite generic tensor ranks along rational-offset lines

For a positive rational offset p/h take h≥3, a=pd and d≥5. Write L=hd-1,
q=h(a-1)-p and c=floor(q(b+a-2)/h). Once b≥L(a+1)+hL(a-2)(a-3):

* If p≥h, the complex generic rank at EVERY middle dimension b is
  (a-1)b-floor(b/L). This equals the parameter count. See
  FriedlandRationalMultiway.all_large_unit_offsets.
* More generally, if h+4≤a, that charge gives a spanning tangent at
  every b. The actual generic rank lies between the ceiling of the
  parameter count and one above it. A strict two-remainder test
  certifies equality; see exact_of_rounding and cofinite_window.

Two aligned donor phases give consecutive period increments. A full
initial interval and the elementary numerical-semigroup argument
propagate to all middle widths past the displayed bound. -/

/- Simultaneous neutral donor blocks for a rational line in Friedland's
generic complex tensor-rank problem. -/

namespace FriedlandRationalMultiway

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap

abbrev W (a h q b : ℕ) := q*(b+a-2)/h
abbrev Z (a L b : ℕ) := (a-1)*b-b/L
abbrev At (a h L q b : ℕ) := Aug a b (W a h q b) (Z a L b) 0 0 0
abbrev Donor (a h L q P i : ℕ) := Aug a (L*i) (W a h q (L*i)) (P*i) 0 0 0

/-- The two multiplication identities express neutrality of each complete
period, independently of how many donor blocks are added at once. -/
structure Shape (a h L q P : ℕ) : Prop where
  side : 3 ≤ a
  denominator : 0 < h
  step : 0 < L
  charge : (a-1)*L=P+1
  neutral : h*P=(L+1)*q
  phase : h ∣ L+1

theorem canonical (p h d : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d) :
    let a:=p*d
    let L:=h*d-1
    let q:=h*(a-1)-p
    Shape a h L q (d*q) := by
  intro a L q
  have aa:=Nat.mul_le_mul_left p hd
  change p*5 ≤ a at aa
  have ha : 5 ≤ a := by omega
  have hs:=Nat.mul_le_mul_left h hd
  have length : L+1=h*d := Nat.sub_add_cancel (by omega)
  have scaled:=Nat.mul_le_mul_right (a-1) (show 1≤h by omega)
  rw [Nat.one_mul] at scaled
  have qq : q+p=h*(a-1) := Nat.sub_add_cancel (by omega)
  have mix := congrArg (·*d) qq
  have first := congrArg ((a-1)*·) length
  have pred : (a-1)+1=a := Nat.sub_add_cancel (by omega)
  refine ⟨by omega,by omega,by omega,?_,?_,⟨d,length⟩⟩
  · nlinarith only [mix,first,pred,show p*d=a by rfl]
  · rw [length];ring

private theorem shift_W {a h L q P : ℕ} (shape : Shape a h L q P) (b k : ℕ) :
    W a h q (b+h*L*k)=W a h q b+q*L*k := by
  have first:=shape.side
  have parts : b+h*L*k+a-2=(b+a-2)+h*L*k := by omega
  unfold W
  rw [parts,show q*((b+a-2)+h*L*k)=h*(q*L*k)+q*(b+a-2) by ring,Nat.mul_add_div shape.denominator,Nat.add_comm]

private theorem normalized {a h L q P : ℕ} (shape : Shape a h L q P) (b : ℕ) :
    Z a L b+b/L=(a-1)*b ∧ P*b ≤ L*Z a L b := by
  have larger:=Nat.mul_le_mul_right b (show 1 ≤ a-1 by have :=shape.side;omega)
  rw [Nat.one_mul] at larger
  have x : Z a L b+b/L=(a-1)*b := Nat.sub_add_cancel ((Nat.div_le_self b L).trans larger)
  have paid:=congrArg (L*·) x
  have quad:=congrArg (·*b) shape.charge
  have remainder:=Nat.mul_div_le b L
  exact ⟨x,by nlinarith only [paid,quad,remainder]⟩

private theorem shift_Z {a h L q P : ℕ} (shape : Shape a h L q P) (b k : ℕ) :
    Z a L (b+h*L*k)=Z a L b+h*P*k := by
  have old:=(normalized shape b).1
  have fresh:=(normalized shape (b+h*L*k)).1
  have div : (b+h*L*k)/L=h*k+b/L := by
    rw [show b+h*L*k=L*(h*k)+b by ring,Nat.mul_add_div shape.step]
  rw [div] at fresh
  nlinarith only [old,fresh,congrArg (·*(h*k)) shape.charge]

/-- An integral-phase donor meets the exact interaction budget for every b. -/
theorem integral_credit {a h L q P : ℕ} (shape : Shape a h L q P) (b i : ℕ)
    (full : h ∣ L*i+(a-2)) :
    (L+1)*W a h q b+L*(P*i) ≤ L*Z a L b+(L+1)*W a h q (L*i) := by
  have aa:=shape.side
  obtain ⟨n,hn⟩:=full
  have ht : L*i+a-2=h*n := by omega
  have perfect : h*W a h q (L*i)=q*(L*i+(a-2)) := by
    unfold W
    rw [ht,hn,show q*(h*n)=(q*n)*h by ring,Nat.mul_div_cancel _ shape.denominator]
    ring
  have bound : h*W a h q b ≤ q*(b+(a-2)) := by
    unfold W
    rw [show b+a-2=b+(a-2) by omega]
    exact Nat.mul_div_le _ _
  have hi : (L+1)*W a h q b ≤ P*(b+(a-2)) := by
    apply Nat.le_of_mul_le_mul_left (c:=h) _ shape.denominator
    calc
      h*((L+1)*W a h q b)=(L+1)*(h*W a h q b) := by ring
      _ ≤ (L+1)*(q*(b+(a-2))) := Nat.mul_le_mul_left _ bound
      _ = h*(P*(b+(a-2))) := by rw [←Nat.mul_assoc,←shape.neutral];ring
  have paid : (L+1)*W a h q (L*i)=P*(L*i+(a-2)) := by
    apply Nat.eq_of_mul_eq_mul_left shape.denominator
    calc
      h*((L+1)*W a h q (L*i))=(L+1)*(h*W a h q (L*i)) := by ring
      _ = h*(P*(L*i+(a-2))) := by rw [perfect,←Nat.mul_assoc,←shape.neutral];ring
  rw [paid]
  nlinarith only [hi,(normalized shape b).2]

private theorem middle {a h L q P : ℕ} (shape : Shape a h L q P) (b k : ℕ) :
    Aug a b (q*L*k) 0 0 (h*P*k) (Z a L b) := by
  by_cases zero : b=0
  · subst b;exact empty_middle _ _ _ _ _ _
  have sq : Aug a b L 0 0 (L+1) (Z a L b) :=
    FriedlandCyclicRectangle.pure_rectangle a b L (b/L) 1 (by have :=shape.side;omega)
      (by omega) shape.step (by have :=shape.side;omega) (Nat.div_le_self b L)
      (by simpa only [Nat.one_mul] using Nat.div_mul_le_self b L)
  let empty := swap_last_two (empty_middle a b 0 0 (Z a L b-0) 0)
  have joined:=repeat_third (L:=Z a L b) (r₀:=0) (m:=0) empty sq (q*k) (by simp)
  simpa only [Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.sub_zero,
    show q*k*L=q*L*k by ring,show q*k*(L+1)=h*P*k by rw [shape.neutral];ring] using joined

private theorem save_one {a h L q P : ℕ} (shape : Shape a h L q P) (u k : ℕ) (fit : u≤L*k) :
    Aug a L u 0 0 (u+k) P := by
  induction k generalizing u with
  | zero =>
    have hu : u=0 := by simpa only [Nat.mul_zero,Nat.le_zero] using fit
    subst u;exact swap_last_two (empty_middle _ _ _ _ _ _)
  | succ k ih =>
    let t:=min u L
    have sized : t≤u := Nat.min_le_left _ _
    have rest : u-t ≤ L*k := by dsimp only [t];rw [Nat.mul_succ] at fit;omega
    have before:=ih (u-t) rest
    let n:=a-2
    have back : n+2=a := Nat.sub_add_cancel (by have :=shape.side;omega)
    have block:=FriedlandCyclicRectangle.rectangle n L t 1 1 shape.step (by have :=shape.side;omega)
      shape.step (by simpa only [Nat.one_mul] using Nat.min_le_right u L)
    rw [back,show n+1=a-1 by omega,shape.charge,show P+1-1=P by omega] at block
    have together:=split_third (γ:=P) (r₁:=0) (r₂:=0) before block
    simpa only [Nat.zero_add,Nat.sub_add_cancel sized,show u-t+k+(t+1)=u+(k+1) by omega] using together

private theorem opposite {a h L q P : ℕ} (shape : Shape a h L q P) (i t r : ℕ)
    (cap : (L+1)*t≤L*r) : Aug a (L*i) t 0 0 r (P*i) := by
  rw [Nat.add_mul,Nat.one_mul] at cap
  have tr : t≤r := by
    by_contra! bad
    have less:=Nat.mul_lt_mul_of_pos_left bad shape.step
    omega
  have gain:=congrArg (L*·) (Nat.sub_add_cancel tr)
  rw [Nat.mul_add] at gain
  have unit:=save_one shape t (r-t) (by omega)
  rw [Nat.add_sub_of_le tr] at unit
  have empty:=empty_middle a t 0 0 (r-0) 0
  have joined:=repeat_middle (L:=r) (r₀:=0) (m:=0) empty unit i (by simp)
  simpa only [Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.sub_zero,Nat.mul_comm i L,Nat.mul_comm i P] using joined

private theorem extend {a b c C r R : ℕ} (cut : c≤C) (old : Aug a b c r 0 0 0)
    (extra : Aug a b (C-c) 0 0 (R-r) r) : Aug a b C r 0 (R-r) 0 := by
  have joined:=split_third (a:=a) (b:=b) (r₁:=r) (r₂:=0) (α₁:=0) (α₂:=0)
    (β₁:=0) (β₂:=R-r) (γ:=0) old (by simpa only [Nat.zero_add] using extra)
  simpa only [Nat.add_sub_of_le cut,Nat.add_zero,Nat.zero_add] using joined

private theorem stack (ds : List ℕ) {a L P C R : ℕ} (bounded : P*ds.sum≤R)
    (each : ∀ i∈ds, Aug a (L*i) C (P*i) 0 (R-P*i) 0) :
    Aug a (L*ds.sum) C (P*ds.sum) 0 (R-P*ds.sum) 0 := by
  induction ds with
  | nil => simpa only [List.sum_nil,Nat.mul_zero,Nat.sub_zero] using empty_middle a C 0 0 R 0
  | cons i ds ih =>
    simp only [List.sum_cons,Nat.mul_add] at bounded ⊢
    have head:=each i (by simp)
    have tail:=ih (by omega) (fun j hj => each j (by simp [hj]))
    let β:=R-(P*i+P*ds.sum)
    have first : β+P*ds.sum=R-P*i := by dsimp only [β];omega
    have second : β+P*i=R-P*ds.sum := by dsimp only [β];omega
    rw [←first] at head
    rw [←second] at tail
    exact split_second (r₁:=P*i) (r₂:=P*ds.sum) (α₁:=0) (α₂:=0) (β:=β) (γ₁:=0) (γ₂:=0) head tail

theorem transfer {a h L q P b k : ℕ} (shape : Shape a h L q P) (ds : List ℕ)
    (scale : ds.sum=h*k) (seed : At a h L q b)
    (donors : ∀ i∈ds, Donor a h L q P i ∧ h∣L*i+(a-2)) :
    At a h L q (b+h*L*k) := by
  let C:=W a h q b+q*L*k
  let R:=Z a L b+h*P*k
  have endC : W a h q (b+h*L*k)=C := shift_W shape b k
  have endR : Z a L (b+h*L*k)=R := shift_Z shape b k
  have residual : Aug a b (C-W a h q b) 0 0 (R-Z a L b) (Z a L b) := by
    simpa only [C,R,Nat.add_sub_cancel_left] using middle shape b k
  have shifted:=extend (show W a h q b ≤ C by dsimp only [C];omega) seed residual
  have tb : L*ds.sum=h*L*k := by rw [scale];ring
  have tr : P*ds.sum=h*P*k := by rw [scale];ring
  have donorsFull : Aug a (L*ds.sum) C (P*ds.sum) 0 (R-P*ds.sum) 0 := by
    apply stack ds (by dsimp only [R];omega)
    intro i member
    obtain ⟨w,full⟩:=donors i member
    have credit:=integral_credit shape b i full
    have dim:=List.le_sum_of_mem member
    have bw:=Nat.mul_le_mul_left L dim
    have cap:=Nat.mul_le_mul_left P dim
    have fits : P*i ≤ R := by dsimp only [R];omega
    have side : W a h q (L*i) ≤ C := by
      rw [←endC]
      unfold W
      exact Nat.div_le_div_right (Nat.mul_le_mul_left q (by omega))
    have enough : (L+1)*(C-W a h q (L*i)) ≤ L*(R-P*i) := by
      have csum:=congrArg ((L+1)*·) (Nat.sub_add_cancel side)
      have rsum:=congrArg (L*·) (Nat.sub_add_cancel fits)
      have transposed : (L+1)*(q*L*k)=L*(h*P*k) := by rw [shape.neutral];ring
      dsimp only [C,R] at csum rsum ⊢
      nlinarith only [csum,rsum,credit,transposed]
    exact extend side w (opposite shape i _ _ enough)
  have fi : R-Z a L b=P*ds.sum := by dsimp only [R];omega
  have re : R-P*ds.sum=Z a L b := by dsimp only [R];omega
  rw [fi] at shifted
  rw [re] at donorsFull
  have all:=split_second (r₁:=Z a L b) (r₂:=P*ds.sum) (α₁:=0) (α₂:=0) (β:=0)
    (γ₁:=0) (γ₂:=0) (by simpa only [Nat.zero_add] using shifted) (by simpa only [Nat.zero_add] using donorsFull)
  unfold At
  rw [endC,endR,←tb]
  simpa only [R,tr,Nat.zero_add,Nat.add_zero] using all

end FriedlandRationalMultiway

/- Two integral phases give consecutive whole-period increments. -/

namespace FriedlandRationalMultiway

private theorem two_phases {a h L q P : ℕ} (shape : Shape a h L q P) :
    let n:=a-2
    (h ∣ L*n+n) ∧ (h ∣ L*(n+h)+n) := by
  intro n
  obtain ⟨g,period⟩:=shape.phase
  constructor
  · exact ⟨g*n,by calc L*n+n=(L+1)*n := by ring
                       _ = h*(g*n) := by rw [period];ring⟩
  · exact ⟨g*n+L,by calc L*(n+h)+n=(L+1)*n+L*h := by ring
                         _ = h*(g*n+L) := by rw [period];ring⟩

theorem consecutive_steps {a h L q P b : ℕ} (shape : Shape a h L q P)
    (lo : Donor a h L q P (a-2)) (hi : Donor a h L q P (a-2+h)) (seed : At a h L q b) :
    let n:=a-2
    At a h L q (b+h*L*n) ∧ At a h L q (b+h*L*(n+1)) := by
  intro n
  have both:=two_phases shape
  change (h ∣ L*n+n) ∧ (h ∣ L*(n+h)+n) at both
  constructor
  · apply transfer shape (List.replicate h n) (by simp [List.sum_replicate]) seed
    intro i member
    obtain rfl:=List.eq_of_mem_replicate member
    exact ⟨lo,both.1⟩
  · let blocks:=(n+h)::List.replicate (h-1) n
    have total : blocks.sum=h*(n+1) := by
      dsimp only [blocks]
      rw [List.sum_cons,List.sum_replicate,nsmul_eq_mul]
      have budget:=congrArg (·*n) (show h-1+1=h by have:=shape.denominator;omega)
      nlinarith only [budget]
    apply transfer shape blocks total seed
    intro i member
    rcases List.mem_cons.mp member with high|low
    · subst i;exact ⟨hi,both.2⟩
    · obtain rfl:=List.eq_of_mem_replicate low
      exact ⟨lo,both.1⟩

private theorem iterate {X : ℕ→Prop} (T step : ℕ) (hop : ∀ b,X b→X (b+T*step))
    (b k : ℕ) (start : X b) : X (b+T*(step*k)) := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have more:=hop _ ih
    simpa only [Nat.mul_succ,Nat.mul_add,Nat.add_assoc] using more

/-- Every period count beyond the Frobenius threshold for n,n+1 is
obtainable from a single seed. Here n=a−2. -/
theorem cofinite_steps {a h L q P b : ℕ} (shape : Shape a h L q P)
    (lo : Donor a h L q P (a-2)) (hi : Donor a h L q P (a-2+h))
    (k : ℕ) (large : (a-2)*((a-2)-1) ≤ k) (seed : At a h L q b) :
    At a h L q (b+h*L*k) := by
  let n:=a-2
  let T:=h*L
  have pos : 0 < n := by dsimp only [n];have:=shape.side;omega
  let u:=k/n
  let v:=k%n
  have minU : n-1≤u := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];exact large)
  have small : v<n := Nat.mod_lt _ pos
  have enough : v ≤ u := by omega
  have rep : n*(u-v)+(n+1)*v=k := by
    have split:=Nat.div_add_mod k n
    change n*u+v=k at split
    have money:=congrArg (n*·) (Nat.sub_add_cancel enough)
    nlinarith only [money,split]
  have first:=iterate (X:=At a h L q) T n
    (fun x hx => (consecutive_steps shape lo hi hx).1) b (u-v) seed
  have next:=iterate (X:=At a h L q) T (n+1)
    (fun x hx => (consecutive_steps shape lo hi hx).2) _ v first
  rwa [Nat.add_assoc,←Nat.mul_add,rep] at next

/-- A half-open interval of hL normalized seeds gives all b beyond the
same explicit threshold. -/
theorem cofinite_from_interval {a h L q P start : ℕ} (shape : Shape a h L q P)
    (lo : Donor a h L q P (a-2)) (hi : Donor a h L q P (a-2+h))
    (seeds : ∀ b,start ≤ b→b < start+h*L→At a h L q b)
    (b : ℕ) (large : start+(h*L)*((a-2)*((a-2)-1)) ≤ b) : At a h L q b := by
  let T:=h*L
  let n:=a-2
  let k:=(b-start)/T
  let base:=start+(b-start)%T
  have tp : 0<T := Nat.mul_pos shape.denominator shape.step
  have offset : (b-start)%T<T := Nat.mod_lt _ tp
  have inside : base<start+h*L := by dsimp only [base,T] at *;omega
  have seed:=seeds base (Nat.le_add_right _ _) inside
  have count : n*(n-1)≤k := (Nat.le_div_iff_mul_le tp).mpr (by
    change start+T*(n*(n-1))≤b at large
    rw [Nat.mul_comm (n*(n-1)) T];omega)
  have raised:=cofinite_steps shape lo hi k count seed
  have eq : base+T*k=b := by
    have cut:=Nat.div_add_mod (b-start) T
    dsimp only [base,k];omega
  change At a h L q (base+T*k) at raised
  rwa [eq] at raised

end FriedlandRationalMultiway

/- Initial width interval and the two aligned donors for rational multiway propagation. -/

namespace FriedlandRationalStarts

open FriedlandPeriodCore.CriticalAugmented

private theorem coefficients (p h d : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d) :
    let a := p*d
    let L := h*d-1
    let q := h*(a-1)-p
    5 ≤ a ∧ 3 ≤ L ∧ L+1 = h*d ∧ (a-1)*L = d*q+1 := by
  intro a L q
  have big : 5*p ≤ a := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left p hd
  have hpos : 0 < h := by omega
  have side := Nat.le_mul_of_pos_left d hpos
  have period : L+1 = h*d := Nat.sub_add_cancel (by omega)
  have slope : q+p = h*(a-1) :=
    Nat.sub_add_cancel ((show p ≤ a-1 by omega).trans (Nat.le_mul_of_pos_left _ hpos))
  have total : (a-1)*L+(a-1) = d*q+a := calc
    _ = (a-1)*(L+1) := by ring
    _ = d*(h*(a-1)) := by rw [period]; ring
    _ = d*q+a := by rw [← slope, Nat.mul_add, Nat.mul_comm d p]
  exact ⟨by omega, by omega, period, by omega⟩

private theorem normal_level (a b L : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) (funded : a-2 ≤ b/L) :
    ((a-1)*b-b/L) + (b/L-(a-2)) = (a-1)*(b-1)+1 := by
  have fee := (Nat.div_le_self b L).trans (Nat.le_mul_of_pos_left b (show 0 < a-1 by omega))
  have marks := Nat.sub_add_cancel fee
  have height := Nat.sub_add_cancel funded
  have corner := congrArg ((a-1)*·) (Nat.sub_add_cancel hb)
  rw [Nat.mul_add, Nat.mul_one] at corner
  omega

private theorem volume (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d) (hb : 1 ≤ b) :
    let a := p*d
    let L := h*d-1
    let q := h*(a-1)-p
    let c := q*(b+a-2)/h
    a*b*c ≤ (a+b+c-2)*((a-1)*b-b/L) := by
  intro a L q c
  have first : 5 ≤ a := (coefficients p h d hp hh hd).1
  have enough := (FriedlandNeighborWidths.rounding p h d b hp hh hd hb).2.1
  change a*b*(q*(a+b-2)/h) ≤ ((a+b-2) + q*(a+b-2)/h)*((a-1)*b-b/L) at enough
  have same : a+b-2 = b+a-2 := by omega
  rw [same] at enough
  rw [Nat.sub_add_comm (n := a+b) (m := c) (by omega : 2 ≤ a+b), same]
  exact enough

/-- At these widths the normalized point count leaves height at least three and at most a−2. -/
theorem starts (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d) (wide : h+4 ≤ p*d)
    (lo : (h*d-1)*(p*d+1) ≤ b) (hi : b < (h*d-1)*(p*d+h+1)) :
    let a := p*d
    let L := h*d-1
    let q := h*(a-1)-p
    Aug a b (q*(b+a-2)/h) ((a-1)*b-b/L) 0 0 0 := by
  intro a L q
  obtain ⟨first, long, _, _⟩ := coefficients p h d hp hh hd
  change 5 ≤ a at first
  change 3 ≤ L at long
  change h + 4 ≤ a at wide
  change L*(a+1) ≤ b at lo
  change b < L*(a+h+1) at hi
  let H := b/L-(a-2)
  have pos : 0 < L := by omega
  have bot : a+1 ≤ b/L := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [Nat.mul_comm L (a+1)] using lo)
  have top : b/L < a+h+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [Nat.mul_comm L (a+h+1)] using hi)
  have lower : 3 ≤ H := by dsimp only [H]; omega
  have upper : H ≤ h+2 := by dsimp only [H]; omega
  have width := Nat.mul_le_mul_right (a+1) long
  rw [Nat.mul_add 3 a 1, Nat.mul_one] at width
  have hb : 1 ≤ b := by omega
  apply FriedlandRationalWidening.wide_volume H a b _ _ lower (by omega) (by omega)
  · exact normal_level a b L (by omega) hb (by omega)
  · exact volume p h d b hp hh hd hb
  · have rem := Nat.mod_lt (a+b-2) (show 0 < H by omega)
    omega
  · omega

private theorem aligned_price {a L P : ℕ} (lp : 0 < L) (unit : (a-1)*L=P+1) (i : ℕ) :
    (a-1)*(L*i)-(L*i)/L = P*i := by
  rw [Nat.mul_div_cancel_left _ lp, ← Nat.mul_assoc, unit, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]

/-- The first donor has zero normal height. Its third width equals its point count. -/
theorem donor_zero (p h d : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d) :
    let a := p*d
    let L := h*d-1
    let q := h*(a-1)-p
    let i := a-2
    Aug a (L*i) (q*(L*i+a-2)/h) ((d*q)*i) 0 0 0 := by
  intro a L q i
  obtain ⟨first, long, period, unit⟩ := coefficients p h d hp hh hd
  change 5 ≤ a at first
  change 3 ≤ L at long
  change L+1=h*d at period
  change (a-1)*L=d*q+1 at unit
  have lp : 0 < L := by omega
  have ip : 0 < i := by dsimp only [i]; omega
  have row : L*i+a-2 = h*(d*i) := calc
    _ = (L+1)*i := by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_assoc (show 2 ≤ a by omega)]
    _ = _ := by rw [period, Nat.mul_assoc]
  have third : q*(L*i+a-2)/h = (d*q)*i := by
    rw [row, show q*(h*(d*i))=h*((d*q)*i) by ring, Nat.mul_div_cancel_left _ (by omega : 0 < h)]
  have level := normal_level a (L*i) L (by omega) (Nat.mul_pos lp ip)
    (by rw [Nat.mul_div_cancel_left _ lp])
  rw [aligned_price lp unit, Nat.mul_div_cancel_left _ lp, show i-(a-2)=0 from Nat.sub_self i,
    Nat.add_zero] at level
  exact FriedlandLowMidpoint.height_zero _ _ _ _ third.le level

/-- At the second donor the normal height is h, which divides the available short-axis dimension. -/
theorem donor_h (p h d : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d) :
    let a := p*d
    let L := h*d-1
    let q := h*(a-1)-p
    let i := a+h-2
    Aug a (L*i) (q*(L*i+a-2)/h) ((d*q)*i) 0 0 0 := by
  intro a L q i
  obtain ⟨first, long, period, unit⟩ := coefficients p h d hp hh hd
  change 5 ≤ a at first
  change 3 ≤ L at long
  change L+1=h*d at period
  change (a-1)*L=d*q+1 at unit
  have lp : 0 < L := by omega
  have hi : i+2=a+h := Nat.sub_add_cancel (by omega)
  have ip : 0 < i := by omega
  have wide := Nat.mul_le_mul_right i long
  have hb := Nat.mul_pos lp ip
  have charge := aligned_price lp unit i
  have level := normal_level a (L*i) L (by omega) hb (by rw [Nat.mul_div_cancel_left _ lp]; omega)
  rw [charge, Nat.mul_div_cancel_left _ lp, show i-(a-2)=h by omega] at level
  have span : L*i+i = h*(d*i) := calc
    _ = (L+1)*i := by ring
    _ = _ := by rw [period, Nat.mul_assoc]
  have restore := congrArg (h*·) (Nat.sub_add_cancel (show 1 ≤ d*i by exact Nat.mul_pos (by omega) ip))
  rw [Nat.mul_add, Nat.mul_one] at restore
  have divisible : a+L*i-2 = h*(d*i-1) := by omega
  apply FriedlandRationalWidening.wide_volume h a (L*i) _ _ hh (by omega) (by omega) level
  · have available := volume p h d (L*i) hp hh hd hb
    change a*(L*i)*(q*(L*i+a-2)/h) ≤ (a+L*i+q*(L*i+a-2)/h-2)*((a-1)*(L*i)-(L*i)/L) at available
    rwa [charge] at available
  · rw [divisible, Nat.mul_mod_right]; omega
  · omega

/-- The rank denominator on this floor line has the single-division expression pLS/h. -/
theorem denominator_identity (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d) :
    let a := p*d
    let L := h*d-1
    let q := h*(a-1)-p
    let S := b+a-2
    S+q*S/h = p*L*S/h := by
  intro a L q S
  obtain ⟨first, _, period, _⟩ := coefficients p h d hp hh hd
  change 5 ≤ a at first
  change L+1=h*d at period
  have big : 5*p ≤ a := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left p hd
  have hpos : 0 < h := by omega
  have slope : q+p = h*(a-1) :=
    Nat.sub_add_cancel ((show p ≤ a-1 by omega).trans (Nat.le_mul_of_pos_left _ hpos))
  have area := congrArg (p*·) period
  have back := congrArg (h*·) (Nat.sub_add_cancel (show 1 ≤ a by omega))
  simp only [Nat.mul_add, Nat.mul_one] at area back
  have cross : p*(h*d)=h*a := by dsimp only [a]; ring
  have mass : p*L=h+q := by omega
  rw [mass, Nat.add_mul, Nat.mul_add_div hpos]

/-- An offset at least one pays for the entire rounding remainder at every middle width. -/
theorem price_of_unit_offset (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (offset : h ≤ p) :
    let a := p*d
    let L := h*d-1
    let q := h*(a-1)-p
    let S := b+a-2
    let c := q*S/h
    a*b*c ⌈/⌉ (a+b+c-2) = (a-1)*b-b/L := by
  by_cases nil : b = 0
  · subst b
    simp
  intro a L q S c
  let D := S+c
  let δ := b%L
  let e := q*S%h
  have hb : 1 ≤ b := Nat.pos_of_ne_zero nil
  have first : 5 ≤ a := (coefficients p h d hp hh hd).1
  have lp : 3 ≤ L := (coefficients p h d hp hh hd).2.1
  have same : a+b-2 = S := by dsimp only [S]; omega
  have den : a+b+c-2 = D := by
    change a+b+c-2=S+c
    rw [Nat.sub_add_comm (n := a+b) (m := c) (by omega : 2 ≤ a+b), same]
  have facts := (FriedlandNeighborWidths.rounding p h d b hp hh hd hb).2.2
  change (a*b*(q*(a+b-2)/h) ⌈/⌉ ((a+b-2)+q*(a+b-2)/h) = (a-1)*b-b/L ↔
    d*b*((q*(a+b-2))%h) < (L-b%L)*((a+b-2)+q*(a+b-2)/h)) ∧ d*((q*(a+b-2))%h)<L at facts
  rw [same] at facts
  change (a*b*c ⌈/⌉ D = (a-1)*b-b/L ↔ d*b*e < (L-δ)*D) ∧ d*e<L at facts
  have hpos : 0 < h := by omega
  have bs : b ≤ S := by dsimp only [S]; omega
  have total : D = p*L*S/h := denominator_identity p h d b hp hh hd
  have budget : L*b ≤ D := by
    rw [total]
    apply (Nat.le_div_iff_mul_le hpos).mpr
    calc
      L*b*h = h*(L*b) := by ring
      _ ≤ p*(L*S) := Nat.mul_le_mul offset (Nat.mul_le_mul_left L bs)
      _ = _ := by ring
  have rem : δ < L := Nat.mod_lt _ (by omega)
  rw [den]
  apply facts.1.mpr
  calc
    d*b*e = (d*e)*b := by ring
    _ < L*b := Nat.mul_lt_mul_of_pos_right facts.2 hb
    _ ≤ D := budget
    _ ≤ (L-δ)*D := Nat.le_mul_of_pos_left D (Nat.sub_pos_of_lt rem)

end FriedlandRationalStarts

/- Cofinite generic complex tensor ranks on rational-offset lines.
At offsets p/h≥1 the parameter count is attained at every sufficiently
large middle dimension without a congruence restriction. -/

namespace FriedlandRationalMultiway

open Arxiv.«0805.3777» FriedlandPeriodCore

abbrev threshold (p h d : ℕ) :=
  let a:=p*d
  let L:=h*d-1
  L*(a+1)+(h*L)*((a-2)*((a-2)-1))

abbrev width (p h d b : ℕ) := W (p*d) h (h*(p*d-1)-p) b
abbrev charge (p h d b : ℕ) := Z (p*d) (h*d-1) b
abbrev predicted (p h d b : ℕ) :=
  let c:=width p h d b
  (p*d)*b*c ⌈/⌉ (p*d+b+c-2)

theorem all_large_tangents (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (side : h+4 ≤ p*d) (large : threshold p h d ≤ b) :
    CriticalAugmented.Aug (p*d) b (width p h d b) (charge p h d b) 0 0 0 := by
  let a:=p*d
  let L:=h*d-1
  let q:=h*(a-1)-p
  have shape : Shape a h L q (d*q) := canonical p h d hp hh hd
  have ha:=shape.side
  apply cofinite_from_interval (start:=L*(a+1)) shape
  · exact FriedlandRationalStarts.donor_zero p h d hp hh hd
  · rw [show a-2+h=a+h-2 by omega]
    exact FriedlandRationalStarts.donor_h p h d hp hh hd
  · intro k lo hi
    have endOfInterval : L*(a+h+1)=L*(a+1)+h*L := by ring
    apply FriedlandRationalStarts.starts p h d k hp hh hd side lo
    change k<L*(a+h+1)
    rwa [endOfInterval]
  · exact large

private theorem ordered (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (large : threshold p h d ≤ b) :
    5 ≤ p*d ∧ p*d ≤ b ∧ b ≤ width p h d b ∧ 0 < predicted p h d b := by
  let a:=p*d
  let L:=h*d-1
  let q:=h*(a-1)-p
  let c:=width p h d b
  have five:=Nat.mul_le_mul_left p hd
  change p*5≤a at five
  have shape : Shape a h L q (d*q) := canonical p h d hp hh hd
  have length:=Nat.mul_le_mul_right (a+1) (show 1≤L from shape.step)
  rw [Nat.one_mul] at length
  change L*(a+1)+(h*L)*((a-2)*((a-2)-1))≤b at large
  have ab : a ≤ b := by omega
  have price:=Nat.mul_le_mul_left h (show p+1≤a-1 by omega)
  rw [Nat.mul_add,Nat.mul_one] at price
  have head:=Nat.mul_le_mul_right p (show 1≤h by omega)
  rw [Nat.one_mul] at head
  have scale : h≤q := by dsimp only [q];omega
  have bc : b≤c := (Nat.le_div_iff_mul_le shape.denominator).mpr
    (by rw [Nat.mul_comm b h];exact Nat.mul_le_mul scale (by omega))
  have den : 0<a+b+c-2 := by omega
  refine ⟨by change 5≤a;omega,ab,bc,?_⟩
  change 0 < a*b*c ⌈/⌉ (a+b+c-2)
  by_contra! zero
  have v:=(ceilDiv_le_iff_le_mul den).mp zero
  rw [Nat.mul_zero] at v
  exact (Nat.not_le_of_gt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))) v

/-- The normalized tangent attains the rank whenever its charge is the ceiling. -/
theorem exact_of_count (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (side : h+4 ≤ p*d) (large : threshold p h d ≤ b)
    (agree : predicted p h d b=charge p h d b) :
    IsGenericRank [p*d,b,width p h d b] (predicted p h d b) := by
  obtain ⟨ha,ab,bc,_⟩:=ordered p h d b hp hh hd large
  have span:=all_large_tangents p h d b hp hh hd side large
  rw [←agree] at span
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) ab bc rfl (CriticalAugmented.zero_iff_spans.mp span)

private theorem prices (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (large : threshold p h d ≤ b) :
    let a:=p*d
    let L:=h*d-1
    let q:=h*(a-1)-p
    let S:=b+a-2
    let c:=width p h d b
    predicted p h d b=if d*b*((q*S)%h)<(L-b%L)*(S+c) then charge p h d b else charge p h d b-1 := by
  intro a L q S c
  obtain ⟨aa,ab,_,_⟩:=ordered p h d b hp hh hd large
  have old:=FriedlandNeighborWidths.count p h d b hp hh hd (by omega)
  change a*b*(q*(a+b-2)/h) ⌈/⌉ (a+b-2+q*(a+b-2)/h)=
    (if d*b*((q*(a+b-2))%h)<(L-b%L)*(a+b-2+q*(a+b-2)/h) then charge p h d b else charge p h d b-1) at old
  rw [show a+b-2=S by dsimp only [S];omega] at old
  change a*b*c ⌈/⌉ (a+b+c-2)=_
  rw [show a+b+c-2=S+c by dsimp only [S];omega]
  exact old

/-- An arithmetic test in the two rounding remainders identifies every
width where the construction reaches the dimension count. -/
theorem exact_of_rounding (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (side : h+4 ≤ p*d) (large : threshold p h d ≤ b)
    (paid : let a:=p*d; let L:=h*d-1; let S:=b+a-2; let q:=h*(a-1)-p
      d*b*((q*S)%h)<(L-b%L)*(S+width p h d b)) :
    IsGenericRank [p*d,b,width p h d b] (predicted p h d b) := by
  apply exact_of_count p h d b hp hh hd side large
  have formula:=prices p h d b hp hh hd large
  dsimp only at formula paid
  rwa [if_pos paid] at formula

/-- At arbitrary positive offsets with h+4≤a, the two integers in this
window contain the actual generic rank at every b beyond the threshold. -/
theorem cofinite_window (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (side : h+4 ≤ p*d) (large : threshold p h d ≤ b) :
    let a:=p*d
    let c:=width p h d b
    let r:=predicted p h d b
    ∃ U : Set (Holor ℂ [a,b,c]), IsOpen U ∧ Dense U ∧
      ∀ T∈U, r ≤ T.cprank ∧ T.cprank ≤ r+1 := by
  intro a c r
  have formula:=prices p h d b hp hh hd large
  obtain ⟨ha,ab,bc,positive⟩:=ordered p h d b hp hh hd large
  dsimp only at formula
  split at formula
  · obtain ⟨U,opn,dense,exactR⟩:=exact_of_count p h d b hp hh hd side large formula
    exact ⟨U,opn,dense,fun T mem => ⟨(exactR T mem).ge,(exactR T mem).le.trans (Nat.le_succ _)⟩⟩
  · have plus : r+1=charge p h d b := by change r=charge p h d b-1 at formula;change 0<r at positive;omega
    have span:=all_large_tangents p h d b hp hh hd side large
    rw [←plus] at span
    exact FriedlandNeighborWindow.one_extra (by change 3≤p*d;omega) positive rfl (CriticalAugmented.zero_iff_spans.mp span)

/-- For every fixed rational offset p/h≥1 and each first dimension a=pd
with d≥5, Friedland's predicted generic rank holds at every sufficiently
large middle dimension. The bound has no congruence requirement on b. -/
theorem all_large_unit_offsets (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (offset : h ≤ p) (large : threshold p h d ≤ b) :
    predicted p h d b=charge p h d b ∧ IsGenericRank [p*d,b,width p h d b] (charge p h d b) := by
  have agree : predicted p h d b=charge p h d b :=
    FriedlandRationalStarts.price_of_unit_offset p h d b hp hh hd offset
  have bound := Nat.mul_le_mul_left p hd
  have side : h+4≤p*d := by omega
  exact ⟨agree,agree ▸ exact_of_count p h d b hp hh hd side large agree⟩

/-- Offset four thirds with a first dimension whose predecessor by two
is not divisible by the denominator. -/
theorem sample_four_thirds : IsGenericRank [24,23988,520216] 550313 :=
  (all_large_unit_offsets 4 3 6 23988 (by decide) (by decide) (by decide) (by decide) (by decide)).2

end FriedlandRationalMultiway

#print axioms FriedlandRationalMultiway.canonical
#print axioms FriedlandRationalMultiway.integral_credit
#print axioms FriedlandRationalMultiway.transfer
#print axioms FriedlandRationalMultiway.consecutive_steps
#print axioms FriedlandRationalMultiway.cofinite_steps
#print axioms FriedlandRationalMultiway.cofinite_from_interval
#print axioms FriedlandRationalStarts.starts
#print axioms FriedlandRationalStarts.donor_zero
#print axioms FriedlandRationalStarts.donor_h
#print axioms FriedlandRationalStarts.denominator_identity
#print axioms FriedlandRationalStarts.price_of_unit_offset
#print axioms FriedlandRationalMultiway.all_large_tangents
#print axioms FriedlandRationalMultiway.exact_of_rounding
#print axioms FriedlandRationalMultiway.cofinite_window
#print axioms FriedlandRationalMultiway.all_large_unit_offsets
#print axioms FriedlandRationalMultiway.sample_four_thirds
