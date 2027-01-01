import P196.Foundations.LychrelDigitSums
namespace Fusion196.ScalarRayVirtual
open DecimalDigits

def mix (a b : Nat → Nat) (r L i : Nat) : Nat :=
  b i + a (L-1-i) - r

def mixCarry (l h : Nat → Nat) (e L i : Nat) : Nat :=
  l i + h (L-i) - e

def shiftedHigh (v : Nat → Nat) (g a0 i : Nat) : Nat :=
  if g=0 then v i else if i=0 then a0 else v (i-1)

def appendedLow (u : Nat → Nat) (g bend L i : Nat) : Nat :=
  if g=1 ∧ i=L then bend else u i

structure RayStep where
  a : Nat → Nat
  b : Nat → Nat
  l : Nat → Nat
  h : Nat → Nat
  u : Nat → Nat
  v : Nat → Nat
  r : Nat
  e : Nat
  r' : Nat
  g : Nat
  he : r'+9*e=2*r
  hg : g≤1
  a0 : Nat
  bend : Nat
  lower : ∀i,u i+10*l (i+1)=a i+b i+l i
  upper : ∀i,v i+10*h i=a i+b i+h (i+1)

def Physical (f : RayStep) (L : Nat) : Prop :=
  0<L ∧
  (∀i,i<L→f.r≤f.b i+f.a (L-1-i) ∧ f.b i+f.a (L-1-i)≤f.r+9) ∧
  0<mix f.a f.b f.r L (L-1) ∧
  f.l 0+f.h L=f.e ∧ f.l L+f.h 0=f.e+f.g ∧
  (∀i,i≤L→f.e≤f.l i+f.h (L-i) ∧ f.l i+f.h (L-i)≤f.e+1) ∧
  (∀i,i<L→f.r'≤f.u i+f.v (L-1-i) ∧ f.u i+f.v (L-1-i)≤f.r'+9) ∧
  (f.g=1→f.a0+f.bend=f.r'+1)

theorem mixed_digit_bound (f : RayStep) (L : Nat) (hf:Physical f L) (i:Nat) (hi:i<L) :
    mix f.a f.b f.r L i≤9 := by
  have h:=hf.2.1 i hi
  unfold mix
  omega

theorem mixed_output_bound (f : RayStep) (L : Nat) (hf:Physical f L) (i:Nat) (hi:i<L) :
    mix f.v f.u f.r' L i≤9 := by
  have h:=hf.2.2.2.2.2.2.1 i hi
  unfold mix
  omega

theorem mixed_column (f : RayStep) (L : Nat) (hf:Physical f L) (i:Nat) (hi:i<L) :
    mix f.v f.u f.r' L i + 10*mixCarry f.l f.h f.e L (i+1) =
      columnSum (mix f.a f.b f.r L) L i + mixCarry f.l f.h f.e L i := by
  let j:=L-1-i
  have hj:j<L:=by dsimp[j];omega
  have e0:L-1-j=i:=by dsimp[j];omega
  have e1:j+1=L-i:=by dsimp[j];omega
  have e2:L-(i+1)=j:=by dsimp[j];omega
  have hd0:= (hf.2.1 i hi).1
  have hd1:= (hf.2.1 j hj).1
  have hc0:= (hf.2.2.2.2.2.1 i (by omega)).1
  have hc1:= (hf.2.2.2.2.2.1 (i+1) (by omega)).1
  have hs:= (hf.2.2.2.2.2.2.1 i hi).1
  have hlow:=f.lower i
  have hhigh:=f.upper j
  have hr:=f.he
  change f.r≤f.b i+f.a j at hd0
  rw[e0] at hd1
  rw[e2] at hc1
  change f.r'≤f.u i+f.v j at hs
  rw[e1] at hhigh
  unfold columnSum reflected
  change (f.u i+f.v j-f.r')+10*(f.l (i+1)+f.h (L-(i+1))-f.e)=
      (f.b i+f.a j-f.r)+(f.b j+f.a (L-1-j)-f.r)+(f.l i+f.h (L-i)-f.e)
  rw[e2,e0]
  omega

theorem actual_mixed_carry (f : RayStep) (L : Nat) (hf:Physical f L) :
    ∀i,i≤L→carry (columnSum (mix f.a f.b f.r L) L) i=mixCarry f.l f.h f.e L i := by
  intro i
  induction i with
  | zero =>
    intro _
    have h:=hf.2.2.2.1
    simp only [carry,mixCarry,Nat.sub_zero]
    omega
  | succ i ih =>
    intro hi
    have hi':i<L:=by omega
    have h:=mixed_column f L hf i hi'
    have ho:=mixed_output_bound f L hf i hi'
    have e:=ih (by omega)
    change (columnSum (mix f.a f.b f.r L) L i+carry (columnSum (mix f.a f.b f.r L) L) i)/10 = mixCarry f.l f.h f.e L (i+1)
    rw[e]
    omega

theorem actual_mixed_output (f : RayStep) (L : Nat) (hf:Physical f L) (i : Nat) (hi:i<L) :
    output (columnSum (mix f.a f.b f.r L) L) i=mix f.v f.u f.r' L i := by
  have h:=mixed_column f L hf i hi
  have hc:=actual_mixed_carry f L hf
  have e:=column_equation (columnSum (mix f.a f.b f.r L) L) i
  rw[hc i (by omega),hc (i+1) (by omega)] at e
  omega

theorem mixed_growth (f : RayStep) (L : Nat) (hf:Physical f L) :
    carry (columnSum (mix f.a f.b f.r L) L) L=f.g := by
  rw[actual_mixed_carry f L hf L (Nat.le_refl L)]
  have h:=hf.2.2.2.2.1
  simp only [mixCarry,Nat.sub_self]
  omega

theorem mixed_shift (f : RayStep) (L i : Nat) (hi:i<L) :
    mix (shiftedHigh f.v f.g f.a0) (appendedLow f.u f.g f.bend L) f.r' (L+f.g) i=mix f.v f.u f.r' L i := by
  have hcase:f.g=0∨f.g=1:=by have h:=f.hg;omega
  rcases hcase with hg|hg
  · simp [mix,shiftedHigh,appendedLow,hg]
  · have e0:L+1-1-i=L-i:=by omega
    have e1:L-i≠0:=by omega
    have e2:L-i-1=L-1-i:=by omega
    have hne:i≠L:=by omega
    simp [mix,shiftedHigh,appendedLow,hg,e0,e1,e2,hne]

theorem mixed_true_step (f : RayStep) (L : Nat) (hf:Physical f L) :
    Lychrel196.step (value (mix f.a f.b f.r L) L)=
      value (mix (shiftedHigh f.v f.g f.a0) (appendedLow f.u f.g f.bend L) f.r' (L+f.g)) (L+f.g) := by
  rw[step_value _ _ (mixed_digit_bound f L hf) (Or.inr hf.2.2.1),mixed_growth f L hf]
  have he:value (output (columnSum (mix f.a f.b f.r L) L)) L =
      value (mix (shiftedHigh f.v f.g f.a0) (appendedLow f.u f.g f.bend L) f.r' (L+f.g)) L := by
    apply value_congr
    intro i hi
    exact (actual_mixed_output f L hf i hi).trans (mixed_shift f L i hi).symm
  rw[he]
  have hcase:f.g=0∨f.g=1:=by have h:=f.hg;omega
  rcases hcase with hg|hg
  · simp [hg]
  · have htop : mix (shiftedHigh f.v f.g f.a0) (appendedLow f.u f.g f.bend L) f.r' (L+f.g) L=1 := by
      have h:=hf.2.2.2.2.2.2.2 hg
      simp [mix,shiftedHigh,appendedLow,hg] <;> omega
    rw[hg] at htop
    simp only [hg,Nat.one_mul]
    change value _ L+10^L=value _ L + mix (shiftedHigh f.v 1 f.a0) (appendedLow f.u 1 f.bend L) f.r' (L+1) L*10^L
    rw[htop,Nat.one_mul]

theorem mixed_not_pal (f : RayStep) (L : Nat) (hf:Physical f L)
    (h:∃i,i<L∧mix f.a f.b f.r L i≠mix f.a f.b f.r L (L-1-i)) :
    ¬ Lychrel196.Palindrome (value (mix f.a f.b f.r L) L) := by
  intro hp
  obtain ⟨i,hi,hn⟩:=h
  exact hn ((palindrome_value_iff _ _ (mixed_digit_bound f L hf) (Or.inr hf.2.2.1)).mp hp i hi)

end Fusion196.ScalarRayVirtual
