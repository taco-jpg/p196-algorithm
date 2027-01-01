import P196.Foundations.LychrelDigitSums
namespace Fusion196.StrictRayOverlap
open DecimalDigits
set_option autoImplicit false
set_option warningAsError true

def glue (a b : Nat → Nat) (L i : Nat) : Nat :=
  if i < L / 2 then b i else a (L - 1 - i)

def shifted (v : Nat → Nat) (g i : Nat) : Nat :=
  if g = 0 then v i else if i = 0 then 1 else v (i - 1)

structure Ray where
  a : Nat → Nat
  b : Nat → Nat
  l : Nat → Nat
  h : Nat → Nat
  u : Nat → Nat
  v : Nat → Nat
  g : Nat
  aBound : ∀ i, a i ≤ 9
  bBound : ∀ i, b i ≤ 9
  uBound : ∀ i, u i ≤ 9
  vBound : ∀ i, v i ≤ 9
  lBound : ∀ i, l i ≤ 1
  hBound : ∀ i, h i ≤ 1
  lowZero : l 0 = 0
  highGrowth : h 0 = g
  low : ∀ i, u i + 10 * l (i+1) = a i + b i + l i
  high : ∀ i, v i + 10 * h i = a i + b i + h (i+1)
  leading : 0 < a 0

structure Fit (f : Ray) (L K : Nat) : Prop where
  pos : 0 < L
  cap : K ≤ L/2
  align : ∀ i, K≤i → i<L-K → f.a (L-1-i)=f.b i
  anchor : ∃ j, L/2+1 ≤ j ∧ j<L-K ∧ f.a j+f.b j≠9

theorem glue_bound (f : Ray) (L i : Nat) : glue f.a f.b L i≤9 := by
  unfold glue
  split <;> first | exact f.bBound _ | exact f.aBound _

theorem glue_leading (f : Ray) (L : Nat) (hL : 0<L) :
    0<glue f.a f.b L (L-1) := by
  have h : ¬ L-1<L/2 := by omega
  simp [glue,h,f.leading]

theorem right_prefix (f : Ray) (L K i : Nat) (hf : Fit f L K) (hi:i<L-K) :
    glue f.a f.b L i=f.b i := by
  by_cases H:i<L/2
  · simp [glue,H]
  · have ha:=hf.align i (by have :=hf.cap;omega) hi
    simp [glue,H,ha]

theorem left_prefix (f : Ray) (L K i : Nat) (hf : Fit f L K) (hi:i<L-K) :
    glue f.a f.b L (L-1-i)=f.a i := by
  have e:L-1-(L-1-i)=i:=by omega
  by_cases H:L-1-i<L/2
  · have ha:=hf.align (L-1-i) (by omega) (by have :=hf.cap;omega)
    rw[e] at ha
    simpa [glue,H] using ha.symm
  · simp [glue,H,e]

theorem ray_column (f : Ray) (L K i : Nat) (hf : Fit f L K) (hi:i<L-K) :
    columnSum (glue f.a f.b L) L i=f.a i+f.b i := by
  unfold columnSum reflected
  rw[right_prefix f L K i hf hi,left_prefix f L K i hf hi]
  omega

theorem low_carry (f : Ray) (L K : Nat) (hf : Fit f L K) :
    ∀ i,i≤L-K→carry (columnSum (glue f.a f.b L) L) i=f.l i := by
  intro i
  induction i with
  | zero=>intro _;simp [carry,f.lowZero]
  | succ i ih=>
    intro hi
    have h0:=ray_column f L K i hf (by omega)
    have h1:=f.low i
    have h2:=f.uBound i
    simp only [carry]
    rw[h0,ih (by omega)]
    omega

theorem low_output (f : Ray) (L K i : Nat) (hf : Fit f L K) (hi:i<L-K) :
    output (columnSum (glue f.a f.b L) L) i=f.u i := by
  have e:=column_equation (columnSum (glue f.a f.b L) L) i
  rw[ray_column f L K i hf hi,low_carry f L K hf i (by omega),
    low_carry f L K hf (i+1) (by omega)] at e
  have h:=f.low i
  omega

theorem high_carry (f : Ray) (L K j : Nat) (hf : Fit f L K)
    (hj:j<L-K) (hs:f.a j+f.b j≠9) :
    ∀ i,i≤j→carry (columnSum (glue f.a f.b L) L) (L-i)=f.h i := by
  let q:=columnSum (glue f.a f.b L) L
  have hb:=carry_bounded q L (columnSum_bounded _ _ (fun i _=>glue_bound f L i))
  have hcol (i : Nat) (hi:i<L-K) : q (L-1-i)=f.a i+f.b i := by
    dsimp[q]
    rw[←columnSum_symmetric _ _ _ (by omega),ray_column f L K i hf hi]
  have hrec (i : Nat) (hi:i<L-K):
      carry q (L-i)=(f.a i+f.b i+carry q (L-(i+1)))/10 := by
    have e:L-i=L-(i+1)+1:=by omega
    rw[e,carry]
    have e1:L-(i+1)=L-1-i:=by omega
    rw[e1,hcol i hi]
  have hbase:carry q (L-j)=f.h j := by
    rw[hrec j hj]
    have h0:=f.high j
    have h1:=f.vBound j
    have h2:=f.hBound (j+1)
    have h3:=hb (L-(j+1)) (by omega)
    have h4:=f.aBound j
    have h5:=f.bBound j
    omega
  have hdown (i : Nat) (hi:i<j) (h:carry q (L-(i+1))=f.h (i+1)):
      carry q (L-i)=f.h i := by
    rw[hrec i (by omega),h]
    have h0:=f.high i
    have h1:=f.vBound i
    omega
  have hdist:∀ d,d≤j→carry q (L-(j-d))=f.h (j-d) := by
    intro d
    induction d with
    | zero=>intro _;simpa using hbase
    | succ d ih=>
      intro hd
      apply hdown (j-(d+1)) (by omega)
      have e:j-(d+1)+1=j-d:=by omega
      rw[e]
      exact ih (by omega)
  intro i hi
  have h:=hdist (j-i) (by omega)
  have e:j-(j-i)=i:=by omega
  rwa[e] at h

theorem high_output (f : Ray) (L K j i : Nat) (hf : Fit f L K)
    (hj:j<L-K) (hs:f.a j+f.b j≠9) (hi:i<j) :
    output (columnSum (glue f.a f.b L) L) (L-1-i)=f.v i := by
  let q:=columnSum (glue f.a f.b L) L
  have hc:=high_carry f L K j hf hj hs
  have e:=column_equation q (L-1-i)
  have e1:L-1-i=L-(i+1):=by omega
  have e2:L-1-i+1=L-i:=by omega
  have hq:q (L-1-i)=f.a i+f.b i:=by
    dsimp[q]
    rw[←columnSum_symmetric _ _ _ (by omega),ray_column f L K i hf (by omega)]
  rw[hq,e2,e1,hc i (by omega),hc (i+1) (by omega)] at e
  have h:=f.high i
  exact Nat.add_right_cancel (show output q (L-1-i)+10*f.h i=f.v i+10*f.h i by
    rw[e1];omega)

theorem glued_step (f : Ray) (L K : Nat) (hf : Fit f L K) :
    Lychrel196.step (value (glue f.a f.b L) L)=
      value (glue (shifted f.v f.g) f.u (L+f.g)) (L+f.g) := by
  obtain ⟨j,hj0,hj,hs⟩:=hf.anchor
  have hg:f.g≤1:=by rw[←f.highGrowth];exact f.hBound 0
  have hc:=high_carry f L K j hf hj hs 0 (by omega)
  simp only [Nat.sub_zero] at hc
  rw[f.highGrowth] at hc
  rw[step_value _ _ (fun i _=>glue_bound f L i)
    (Or.inr (glue_leading f L hf.pos)),hc]
  have he:value (output (columnSum (glue f.a f.b L) L)) L =
      value (glue (shifted f.v f.g) f.u (L+f.g)) L := by
    apply value_congr
    intro i hi
    by_cases H:i<(L+f.g)/2
    · rw[low_output f L K i hf (by have :=hf.cap;omega)]
      simp [glue,H]
    · have hj':L-1-i<j:=by omega
      have hh:=high_output f L K j (L-1-i) hf hj hs hj'
      have e:L-1-(L-1-i)=i:=by omega
      rw[e] at hh
      rw[hh]
      have hcase:f.g=0∨f.g=1:=by omega
      rcases hcase with h0|h1
      · have H0 : ¬ i<L/2 := by omega
        simp [glue,H0,h0,shifted]
      · have e1:L+1-1-i=L-i:=by omega
        have e2:L-i-1=L-1-i:=by omega
        have e3:L-i≠0:=by omega
        have H1 : ¬ i<(L+1)/2 := by omega
        simp [glue,H1,h1,shifted,e1,e2,e3]
  rw[he]
  have hcase:f.g=0∨f.g=1:=by omega
  rcases hcase with h0|h1
  · simp [h0]
  · have htop:glue (shifted f.v f.g) f.u (L+f.g) L=1:=by
      have h:¬ L<(L+1)/2:=by have :=hf.pos;omega
      simp [glue,h,h1,shifted]
    rw[h1] at htop
    simp only [h1,Nat.one_mul]
    change value _ L+10^L=value _ L+glue (shifted f.v 1) f.u (L+1) L*10^L
    rw[htop,Nat.one_mul]

theorem glued_not_pal (f : Ray) (L K : Nat) (hf : Fit f L K)
    (hne : ∃ i,i<L-K ∧ f.a i≠f.b i):
    ¬ Lychrel196.Palindrome (value (glue f.a f.b L) L) := by
  intro H
  obtain ⟨i,hi,hne⟩:=hne
  have e:glue f.a f.b L i=glue f.a f.b L (L-1-i):=
    (palindrome_value_iff _ _ (fun i _=>glue_bound f L i)
      (Or.inr (glue_leading f L hf.pos))).mp H i (by omega)
  rw[right_prefix f L K i hf hi,left_prefix f L K i hf hi] at e
  exact hne e.symm

theorem trace_exists (f : Nat→Ray) (L K : Nat→Nat)
    (hFit : ∀t,Fit (f t) (L t) (K t))
    (hL : ∀t,L (t+1)=L t+(f t).g)
    (ha : ∀t,(f (t+1)).a=shifted (f t).v (f t).g)
    (hb : ∀t,(f (t+1)).b=(f t).u)
    (hne : ∀t,∃i,i<L t-K t ∧ (f t).a i≠(f t).b i):
    Lychrel196.DecimalLychrelExistence := by
  let N:=value (glue (f 0).a (f 0).b (L 0)) (L 0)
  have hOrbit : ∀t,Lychrel196.orbit N t=value (glue (f t).a (f t).b (L t)) (L t) := by
    intro t
    induction t with
    | zero=>rfl
    | succ t ih=>
      rw[Lychrel196.orbit,ih,glued_step (f t) (L t) (K t) (hFit t),hL t,ha t,hb t]
  exact ⟨N,fun t=>by rw[hOrbit t];exact glued_not_pal (f t) (L t) (K t) (hFit t) (hne t)⟩

#print axioms glued_step
#print axioms glued_not_pal
#print axioms trace_exists
end Fusion196.StrictRayOverlap
