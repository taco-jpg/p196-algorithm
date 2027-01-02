import DerivativeUpperContact

namespace Fusion196.GeneralizedQNumeric
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter
open Fusion196.DerivativeUpperContact
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)
private theorem p110 : Phi 3 100=10:=by decide +kernel
private theorem r100 : paddedReverse 3 100=1:=by decide +kernel

/-- The actual long-run N2 contact, expressed with a nonnegative
balanced identity; the inner product has true leading digit 2. -/
theorem second_contact (a j h g : Nat) (rs : List Run)
    (ha:2≤a) (hj:2≤j) (hr:Good (a+1) ((h,g)::rs))
    (hZ:bits9 j h g rs<10^(rank j h g rs-1))
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs)
    (hPhi:Phi (a+1) (2*10^a+9)=2*10^a-2)
    (hlo:2*10^(a+length ((h,g)::rs)-1)≤(2*10^a+9)*bits9 j h g rs)
    (hhi:(2*10^a+9)*bits9 j h g rs<3*10^(a+length ((h,g)::rs)-1)) :
    let H:=11*(10^j-1)*10^(a+length ((h,g)::rs)-1)
    step (H+(2*10^a+9)*bits9 j h g rs)+99=
      H+11*(2*10^a-1)*bits9 j h g rs := by
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  let k:=a+length ((h,g)::rs)-1
  let F:=2*10^a+9
  let H:=11*(10^j-1)*10^k
  change H+F*Z+reverse10 (H+F*Z)+99=H+11*(2*10^a-1)*Z
  have hP:100≤10^a:=Nat.pow_le_pow_right (by decide :0<10) ha
  have hF:0<F:=by unfold F; omega
  have hFc:F<10^(a+1):=by rw [Nat.pow_succ]; unfold F; omega
  have hlen:k+j+2=M+(a+1):=by unfold k M rank; omega
  have hR:=upper_contact j k (F*Z) hj hlo hhi
  rw [hlen,inner_padded_reversal (a+1) F j h g hF hFc rs hr hZ hpal] at hR
  change reverse10 (H+F*Z)+99=10*Phi (a+1) F*Z at hR
  rw [hPhi] at hR
  have hcoef:F+10*(2*10^a-2)=11*(2*10^a-1):=by unfold F;omega
  calc
    _ = H+F*Z+(reverse10 (H+F*Z)+99) := by ac_rfl
    _ = H+F*Z+10*(2*10^a-2)*Z := by rw [hR]
    _ = H+(F+10*(2*10^a-2))*Z := by unfold F; simp only [Nat.add_mul]; ac_rfl
    _ = _ := by rw [hcoef]

/-- The shifted mask reflection law is derived from the old padded
palindrome, including a=2, where no high zeros are added. -/
theorem shifted_mask_reflect (a M Z : Nat) (ha:2≤a) (hM:0<M)
    (hZ:Z<10^(M-1)) (hpal:paddedReverse (M-1) Z=Z) :
    1000*paddedReverse (M+(a-2)) (10*Z)=10^(a+1)*Z := by
  let b:=M-1
  let c:=a-2
  have hwidth:M+(a-2)=1+(b+c):=by unfold b c; omega
  have hZ':Z<10^(b+c):=Nat.lt_of_lt_of_le hZ
    (Nat.pow_le_pow_right (by decide :0<10) (by omega))
  have hr:=reverse_low_zeros 1 (b+c) Z hZ'
  rw [show (10:Nat)^1=10 by decide,←hwidth] at hr
  have hh:=reverse_high_zeros b c Z hZ
  change paddedReverse (b+c) Z=10^c*paddedReverse b Z at hh
  rw [hh,hpal] at hr
  rw [hr,show (1000:Nat)=10^3 by decide,←Nat.mul_assoc,←Nat.pow_add]
  have hp : 3+c=a+1 := by unfold c; omega
  rw [hp]

/-- Q uses the same true mask with an extra low zero and
a changed final outer gap.  The two run lists are otherwise
free; the exact width and scaled palindrome equations specify
their numerical relationship. -/
theorem Q_step (a C j h g j' h' g' : Nat) (rs rs' : List Run)
    (ha:2≤a) (hj:2≤j) (hpos':0<h') (hj':j'=j+1)
    (hc:0<C) (hC:C<10^(a+1)) (hcU:C%10≠0)
    (hr':Good (a+1) ((h',g')::rs'))
    (hRank:rank j' h' g' rs'=rank j h g rs+(a-2))
    (hMask:bits9 j' h' g' rs'=10*bits9 j h g rs)
    (hZ:bits9 j h g rs<10^(rank j h g rs-1))
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs)
    (hCoef:10*C+Phi (a+1) C=11*(2*10^a-1)) :
    let H:=11*(10^j-1)*10^(a+length ((h,g)::rs)-1)
    step (N 3 100 100 C j' h' g' rs')+99=
      H+11*(2*10^a-1)*bits9 j h g rs := by
  let M:=rank j h g rs
  let M':=rank j' h' g' rs'
  let Z:=bits9 j h g rs
  let k:=a+length ((h,g)::rs)-1
  let H:=11*(10^j-1)*10^k
  have hMpos:0<M:=by unfold M rank; omega
  have hW:=shifted_mask_reflect a M Z ha hMpos hZ hpal
  change 1000*paddedReverse (rank j h g rs+(a-2)) (10*bits9 j h g rs)=
    10^(a+1)*bits9 j h g rs at hW
  rw [←hRank,←hMask] at hW
  have he:=step_balanced 3 100 3 100 (a+1) C j' h' g' Z
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) hc hC hcU hpos' rs' hr' (by simpa [Z] using hW)
  rw [p110,r100,hMask] at he
  have hlen:length ((h',g')::rs')+3-1=k:=by
    dsimp [k,rank] at hRank ⊢
    omega
  have hM:3+length ((h',g')::rs')-1=k:=by omega
  rw [hM] at he
  have hmul:C*(10*bits9 j h g rs)+Phi (a+1) C*Z=
      11*(2*10^a-1)*Z:=by
    rw [show C*(10*bits9 j h g rs)=(10*C)*Z by unfold Z; ac_rfl,←Nat.add_mul,hCoef]
  have he':step (N 3 100 100 C j' h' g' rs')+100+11*10^k=
      110*10^M'+1+11*(2*10^a-1)*Z:=by
    change step (N 3 100 100 C j' h' g' rs')+100+11*10^k=
      110*10^M'+1+11*(2*10^a-1)*Z
    change step (N 3 100 100 C j' h' g' rs')+100+11*10^k=
      (100+1*10)*10^M'+1+C*(10*bits9 j h g rs)+Phi (a+1) C*Z at he
    rw [show (100:Nat)+1*10=110 by decide] at he
    omega
  have hp:10^M'*10=10^j*10^k:=by
    rw [←Nat.pow_succ,←Nat.pow_add]
    congr 1
    dsimp [M',k,rank] at hRank ⊢
    omega
  have hq:110*10^M'=11*(10^j*10^k):=by
    rw [←hp,show (110:Nat)=11*10 by decide]
    ac_rfl
  rw [hq] at he'
  have hH:H+11*10^k=11*(10^j*10^k):=by
    unfold H
    have hm:=congrArg (fun z=>11*z*10^k)
      (Nat.sub_add_cancel (show 1≤10^j from pow_pos _))
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at hm
    rw [←Nat.mul_assoc]
    omega
  change step (N 3 100 100 C j' h' g' rs')+99=
    H+11*(2*10^a-1)*Z
  omega

/-- Genuine unequal-time numeric coalescence when the first N step
has the proven upper-contact form and Q has the corresponding mask.
The two inputs and actual intermediate must be safe to take the
undirected component edge. -/
theorem Q_component (n q h z : Nat)
    (hn:step n=h) (hq:step q=z) (hh:step h=z)
    (sn:¬Palindrome n) (sh:¬Palindrome h) (sq:¬Palindrome q) :
    SafeComponent.Connected step Palindrome n q := by
  apply SafeComponent.Connected.backward
  · rw [hq,←hh,←hn]
    exact SafeComponent.Connected.forward
      (SafeComponent.Connected.forward SafeComponent.Connected.refl sn) (by simpa [hn] using sh)
  · exact sq

#print axioms second_contact
#print axioms shifted_mask_reflect
#print axioms Q_step
#print axioms Q_component
end Fusion196.GeneralizedQNumeric
