import IndependentGapRankRelay

namespace CorrelatedRankRepair
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity
open Fusion196.CompressedRankBridge
open Fusion196.IndependentGapRankRelay (reverse_factor)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem reverse_small_add (n x e : Nat) (hx : x<10^(n+2))
    (he : x%100+e<100) :
    paddedReverse (n+2) (x+e)+10^n*paddedReverse 2 (x%100)=
      paddedReverse (n+2) x+10^n*paddedReverse 2 (x%100+e) := by
  have hq:=quotient_block_lt 2 n x (by simpa [Nat.add_comm] using hx)
  change x/100<10^n at hq
  have hnum:=Nat.mod_add_div x 100
  have h0:paddedReverse (n+2) x =
      paddedReverse n (x/100)+10^n*paddedReverse 2 (x%100):=by
    calc
      paddedReverse (n+2) x = paddedReverse (2+n) (x%100+100*(x/100)) := by rw [hnum,show 2+n=n+2 by omega]
      _ = _ := reverse_blocks 2 n (x%100) (x/100) (Nat.mod_lt _ (by decide)) hq
  have hsum:x+e=x%100+e+100*(x/100):=by omega
  have h1:paddedReverse (n+2) (x+e)=
      paddedReverse n (x/100)+10^n*paddedReverse 2 (x%100+e):=by
    rw [←show 2+n=n+2 by omega,hsum]
    exact reverse_blocks 2 n (x%100+e) (x/100) he hq
  rw [h0,h1]
  omega

theorem reverse_add_eight (n x : Nat) (hx : x<10^(n+2)) (he:x%100=37) :
    paddedReverse (n+2) (x+8)+19*10^n=paddedReverse (n+2) x := by
  have h:=reverse_small_add n x 8 hx (by omega)
  rw [he] at h
  have h1:paddedReverse 2 37=73:=by decide
  have h2:paddedReverse 2 (37+8)=54:=by decide
  rw [h1,h2] at h
  omega

theorem reverse_add_one (n x : Nat) (_hx : x<10^(n+2)) (he:x%10=6) :
    paddedReverse (n+2) (x+1)=paddedReverse (n+2) x+10^(n+1):=by
  have h:=reverse_predecessor_unit (n+1) (x+1) (by omega)
  rw [show x+1-1=x by omega,show n+1+1=n+2 by omega] at h
  exact h.symm

/-- Exact three-block overlap at two seams. Each original block has
one more digit than the spacing. All high digits are eight and the
middle/top units blocks are 37, so the two genuine carries create
the reflected correction. -/
theorem overlap_eight (u w A C : Nat) (hu:2≤u) (hw:2≤w)
    (hAl:8*10^u≤A) (hAh:A<9*10^u)
    (hCl:8*10^w≤C) (hCh:C<9*10^w)
    (hAu:A%100=37) (hCu:C%100=37) :
    reverse10 (A*(1+10^(u+w))+C*10^u)+99*(10^(u-1)+10^(u+w-1))=
      reverse10 A*(1+10^(u+w))+reverse10 C*10^u := by
  let P:=10^u
  let Q:=10^w
  let AL:=A-8*P
  let CL:=C-8*Q
  have hp:P≥100:=by exact Nat.pow_le_pow_right (by decide : 0<10) hu
  have hq:Q≥100:=by exact Nat.pow_le_pow_right (by decide : 0<10) hw
  have hA:AL+8*P=A:=Nat.sub_add_cancel hAl
  have hC:CL+8*Q=C:=Nat.sub_add_cancel hCl
  have hAL:AL<P:=by omega
  have hCL:CL<Q:=by omega
  have hPmod:P%100=0:=by
    have h: P=100*10^(u-2):=by
      change 10^u=100*10^(u-2)
      rw [←show 10^2=100 from rfl,←Nat.pow_add]
      congr 1;omega
    simp [h,Nat.mul_mod]
  have hQmod:Q%100=0:=by
    have h: Q=100*10^(w-2):=by
      change 10^w=100*10^(w-2)
      rw [←show 10^2=100 from rfl,←Nat.pow_add]
      congr 1;omega
    simp [h,Nat.mul_mod]
  have hALu:AL%100=37:=by
    have he:=congrArg (fun x:Nat=>x%100) hA
    change (AL+8*P)%100=A%100 at he
    rw [Nat.add_mod,Nat.mul_mod,hPmod,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,hAu] at he
    exact he
  have hCLu:CL%100=37:=by
    have he:=congrArg (fun x:Nat=>x%100) hC
    change (CL+8*Q)%100=C%100 at he
    rw [Nat.add_mod,Nat.mul_mod,hQmod,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,hCu] at he
    exact he
  have hCL8:CL+8<Q:=by omega
  have hA8:A+8<10*P:=by omega
  have hAe:A<10^(u+1):=by rw [Nat.pow_succ];change A<P*10;omega
  have hCe:C<10^(w+1):=by rw [Nat.pow_succ];change C<Q*10;omega
  have hrA:=reverse_canonical (u+1) A (by omega) (by simpa [P] using (show P≤A by omega)) hAe
  have hrC:=reverse_canonical (w+1) C (by omega) (by simpa [Q] using (show Q≤C by omega)) hCe
  have hpadA:=reverse_blocks u 1 AL 8 hAL (by decide)
  change paddedReverse (u+1) (AL+P*8)=_ at hpadA
  rw [Nat.mul_comm P 8,hA] at hpadA
  rw [reverse_one] at hpadA
  have hpadC:=reverse_blocks w 1 CL 8 hCL (by decide)
  change paddedReverse (w+1) (CL+Q*8)=_ at hpadC
  rw [Nat.mul_comm Q 8,hC] at hpadC
  rw [reverse_one] at hpadC
  change paddedReverse (u+1) A=8+10*paddedReverse u AL at hpadA
  change paddedReverse (w+1) C=8+10*paddedReverse w CL at hpadC
  have hrA8:=reverse_add_eight (u-1) A
    (by rw [show u-1+2=u+1 by omega];exact hAe) hAu
  rw [show u-1+2=u+1 by omega] at hrA8
  have hrCL8:=reverse_add_eight (w-2) CL
    (by rw [show w-2+2=w by omega];exact hCL) hCLu
  rw [show w-2+2=w by omega] at hrCL8
  have heN:A*(1+10^(u+w))+C*10^u=AL+P*((CL+8)+Q*(A+8)):=by
    rw [Nat.pow_add]
    change A*(1+P*Q)+C*P=AL+P*((CL+8)+Q*(A+8))
    have hcP:=congrArg (fun x:Nat=>P*x) hC
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_one] at hcP ⊢
    omega
  rw [heN]
  have hrev:=ordinary_reverse_three_blocks u w (u+1) AL (CL+8) (A+8) hAL hCL8
    (by rw [Nat.pow_succ];change A+8<P*10;omega)
    (by omega) (by simpa [P] using (show P≤A+8 by omega))
  rw [Nat.pow_succ,Nat.mul_comm (10^u) 10] at hrev
  change reverse10 (AL+P*((CL+8)+Q*(A+8)))=
    paddedReverse (u+1) (A+8)+(10*P)*(paddedReverse w (CL+8)+Q*paddedReverse u AL) at hrev
  rw [hrev,hrA,hrC,hpadA,hpadC,Nat.pow_add]
  change paddedReverse (u+1) (A+8)+10*P*(paddedReverse w (CL+8)+Q*paddedReverse u AL)+
    99*(10^(u-1)+10^(u+w-1))=
      (8+10*paddedReverse u AL)*(1+P*Q)+(8+10*paddedReverse w CL)*P
  have hp1:P=10*10^(u-1):=by
    change 10^u=10*10^(u-1)
    rw [Nat.mul_comm,←Nat.pow_succ,show (u-1).succ=u by omega]
  have hq1:Q=100*10^(w-2):=by
    change 10^w=100*10^(w-2)
    rw [←show 10^2=100 from rfl,←Nat.pow_add,show 2+(w-2)=w by omega]
  have hpq:10^(u+w-1)=P*(10*10^(w-2)):=by
    change 10^(u+w-1)=10^u*(10*10^(w-2))
    rw [Nat.mul_comm 10,←Nat.pow_succ,←Nat.pow_add]
    congr 1;omega
  have hmul:=congrArg (fun x:Nat=>(10*P)*x) hrCL8
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hmul
  have hPQ:=congrArg (fun x:Nat=>P*x) hq1
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hPQ
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_one]
  rw [hpq]
  let Z:=P*10^(w-2)
  have hmul' : 10*(P*paddedReverse w (CL+8))+190*Z=10*(P*paddedReverse w CL):=by
    have he:10*(P*(10^(w-2)*19))=190*Z:=by
      calc
        _=(10*19)*(P*10^(w-2)):=by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _=190*Z:=rfl
    rw [he] at hmul
    exact hmul
  have hPQ' : P*Q=100*Z:=by
    simpa [Z,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hPQ
  have hZ: P*(10*10^(w-2))*99=990*Z:=by
    calc
      _=(10*99)*(P*10^(w-2)):=by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _=990*Z:=rfl
  rw [hPQ',hZ]
  simp only [Nat.one_mul]
  omega

def X (k : Nat) := 10^(k+3)
def H (k : Nat) := 10^(k+5)
def r (k : Nat) := k+5
def L (k m : Nat) := m*r k
def A (k : Nat) := 836*X k+363
def C (k : Nat) := 8360*X k+363
def A' (k : Nat) := 1573*X k-275
def C' (k : Nat) := 15730*X k-275
def M (j : Nat) := 10^j-1

theorem X_ge (k : Nat) : 1000≤X k:=by
  unfold X
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 3≤k+3 by omega)
theorem X_split (k : Nat) : X k=1000*10^k:=by simp [X,Nat.pow_add,Nat.mul_comm]
theorem H_split (k : Nat) : H k=100*X k:=by
  unfold H X
  rw [show k+5=k+3+2 by omega,Nat.pow_add,Nat.mul_comm]
theorem H_r (k : Nat) : H k=10^r k:=rfl

theorem rev_tail_362 (k : Nat) : paddedReverse (k+3) 362=263*10^k := by
  have h:=reverse_high_zeros 3 k 362 (by decide)
  have he:paddedReverse 3 362=263:=by decide
  rw [he] at h
  simpa [Nat.add_comm,Nat.mul_comm] using h

theorem rev_tail_354 (k : Nat) : paddedReverse (k+3) 354=453*10^k := by
  have h:=reverse_high_zeros 3 k 354 (by decide)
  have he:paddedReverse 3 354=453:=by decide
  rw [he] at h
  simpa [Nat.add_comm,Nat.mul_comm] using h

theorem rev_A_pred (k : Nat) : paddedReverse (r k+1) (A k-1)=263*X k+638 := by
  have hx:=X_ge k
  have h:=reverse_blocks (k+3) 3 362 836 (by change 362<X k;omega) (by decide)
  rw [rev_tail_362] at h
  have he:paddedReverse 3 836=638:=by decide
  rw [he] at h
  change paddedReverse (k+3+3) (362+X k*836)=638+1000*(263*10^k) at h
  rw [show 362+X k*836=A k-1 by unfold A;rw [Nat.mul_comm (X k) 836];omega] at h
  change paddedReverse (r k+1) (A k-1)=_ at h
  rw [X_split]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm] using h

theorem rev_C_pred (k : Nat) : paddedReverse (r k+2) (C k-1)=2630*X k+638 := by
  have hx:=X_ge k
  have h:=reverse_blocks (k+3) 4 362 8360 (by change 362<X k;omega) (by decide)
  rw [rev_tail_362] at h
  have he:paddedReverse 4 8360=638:=by decide
  rw [he] at h
  change paddedReverse (k+3+4) (362+X k*8360)=638+10000*(263*10^k) at h
  rw [show 362+X k*8360=C k-1 by unfold C;rw [Nat.mul_comm (X k) 8360];omega] at h
  change paddedReverse (r k+2) (C k-1)=_ at h
  rw [X_split]
  have hh:10000*(263*10^k)=2630*(1000*10^k):=by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
  rw [hh] at h
  simpa only [Nat.add_comm] using h

theorem rev_E_pred (k : Nat) : paddedReverse (r k) (36*X k+362)=263*10^(k+2)+63 := by
  have hx:=X_ge k
  have h:=reverse_blocks (k+3) 2 362 36 (by change 362<X k;omega) (by decide)
  rw [rev_tail_362] at h
  have he:paddedReverse 2 36=63:=by decide
  rw [he] at h
  change paddedReverse (r k) (362+X k*36)=63+100*(263*10^k) at h
  rw [Nat.mul_comm (X k) 36,Nat.add_comm 362] at h
  simpa only [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm] using h

theorem rev_E_mid (k : Nat) : paddedReverse (r k) (36*X k+354)=453*10^(k+2)+63 := by
  have hx:=X_ge k
  have h:=reverse_blocks (k+3) 2 354 36 (by change 354<X k;omega) (by decide)
  rw [rev_tail_354] at h
  have he:paddedReverse 2 36=63:=by decide
  rw [he] at h
  change paddedReverse (r k) (354+X k*36)=63+100*(453*10^k) at h
  rw [Nat.mul_comm (X k) 36,Nat.add_comm 354] at h
  simpa only [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm] using h

theorem local_C_step (k m : Nat) (hm:2≤m) :
    step (C k*M (L k m))=C' k*M (L k m) := by
  have hx:=X_ge k
  have hH:=H_split k
  have hL:r k+2≤L k m:=by
    have h:=Nat.mul_le_mul_right (r k) hm
    change 2*r k≤L k m at h
    have hr:r k≥5:=by unfold r;omega
    omega
  let e:=L k m-(r k+2)
  have he:r k+2+e=L k m:=by dsimp [e];omega
  have hPow:10^(r k+2)=10000*X k:=by
    unfold r X
    rw [show k+5+2=k+3+4 by omega,Nat.pow_add,Nat.mul_comm]
  have hPow1:10^(r k+2-1)=1000*X k:=by
    unfold r X
    rw [show k+5+2-1=k+3+3 by omega,Nat.pow_add,Nat.mul_comm]
  have hc0:0<C k:=by unfold C;omega
  have hct:C k<10^(r k+2):=by rw [hPow];unfold C;omega
  have hctL:C k<10^L k m:=by
    have h:=Nat.pow_le_pow_right (by decide : 0<10) hL
    omega
  have hcl:10^(r k+2-1)≤C k-1:=by rw [hPow1];unfold C;omega
  have h:=reverse_factor (r k+2) e (C k) (by unfold r;omega) hc0
    (by rwa [he]) hcl (by omega)
  rw [he,rev_C_pred,hPow] at h
  unfold step
  rw [Nat.mul_comm (C k) (M (L k m))]
  change M (L k m)*C k+reverse10 ((10^L k m-1)*C k)=_
  rw [h]
  change M (L k m)*C k + M (L k m)*(10000*X k-(2630*X k+638))=_
  rw [←Nat.mul_add,Nat.mul_comm]
  congr 1
  unfold C C'
  omega

theorem local_A_step (k : Nat) :
    step (A k*M (r k))=A' k*M (r k)+990*X k := by
  let H0:=H k
  let E:=36*X k+363
  let P:=M (r k)
  let R0:=paddedReverse (r k) (E-1)
  let R1:=paddedReverse (r k) (E-9)
  let Rl:=paddedReverse (r k) (H0-E)
  have hx:=X_ge k
  have hH:H0=100*X k:=H_split k
  have hHp:0<H0:=by omega
  have hA:A k=8*H0+E:=by unfold A E;rw [hH];omega
  have he:E<H0:=by dsimp [E];omega
  have he9:9≤E:=by dsimp [E];omega
  have hP:P+1=H0:=by unfold P M H0;rw [←H_r];omega
  have hAM:=congrArg (fun x:Nat=>A k*x) hP
  simp only [Nat.mul_add,Nat.mul_one] at hAM
  have hA'M:=congrArg (fun x:Nat=>A' k*x) hP
  simp only [Nat.mul_add,Nat.mul_one] at hA'M
  have hAh:A k*H0=8*(H0*H0)+H0*E:=by
    rw [hA,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm E H0]
  have hmid:=congrArg (fun x:Nat=>H0*x) (Nat.sub_add_cancel he9)
  simp only [Nat.mul_add] at hmid
  have hform:A k*P=H0-E+H0*(E-9+H0*8):=by
    rw [hAh] at hAM
    rw [Nat.mul_add]
    have heq:H0*(H0*8)=8*(H0*H0):=by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [heq]
    rw [Nat.mul_comm H0 9] at hmid
    omega
  have hrev:=ordinary_reverse_three_blocks (r k) (r k) 1 (H0-E) (E-9) 8
    (by rw [←H_r];change H0-E<H0;omega)
    (by rw [←H_r];change E-9<H0;omega)
    (by decide) (by decide) (by decide)
  change reverse10 (H0-E+H0*(E-9+H0*8))=
    paddedReverse 1 8+10*(R1+H0*Rl) at hrev
  rw [←hform,reverse_one] at hrev
  change reverse10 (A k*P)=8+10*(R1+H0*Rl) at hrev
  have hcomp:=reverse_complement (r k) (E-1) (by rw [←H_r];change E-1<H0;omega)
  change paddedReverse (r k) (H0-1-(E-1)) + R0+1=H0 at hcomp
  rw [show H0-1-(E-1)=H0-E by omega] at hcomp
  change Rl+R0+1=H0 at hcomp
  have hR0:R0=263*10^(k+2)+63:=by unfold R0 E;rw [show 36*X k+363-1=36*X k+362 by omega];exact rev_E_pred k
  have hR1:R1=453*10^(k+2)+63:=by unfold R1 E;rw [show 36*X k+363-9=36*X k+354 by omega];exact rev_E_mid k
  have hX:X k=10*10^(k+2):=by unfold X;rw [show k+3=k+2+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have hAp:A' k+10*R0+8=A k+10*H0:=by
    rw [hR0]
    unfold A A'
    omega
  have hAph:=congrArg (fun x:Nat=>H0*x) hAp
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hAph
  have hCompH:=congrArg (fun x:Nat=>10*H0*x) hcomp
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_one] at hCompH
  have hcorr:8*H0+10*R1=10*R0+990*X k:=by rw [hR0,hR1];omega
  unfold step
  change A k*P+reverse10 (A k*P)=A' k*P+990*X k
  rw [hrev]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hAM hA'M ⊢
  omega

theorem product_eight_bounds (p j c : Nat) (hp:2≤p) (hpj:p≤j)
    (hc1:8*10^p+9≤c) (hc2:c<9*10^p) (hcu:c%100=63) :
    8*10^(p+j)≤c*M j ∧ c*M j<9*10^(p+j) ∧ (c*M j)%100=37 := by
  let P:=10^p
  let Q:=10^j
  have hPQ:P≤Q:=Nat.pow_le_pow_right (by decide) hpj
  have hQ:0<Q:=Nat.pow_pos (by decide)
  have hc1':8*P+9≤c:=hc1
  have hc2':c<9*P:=hc2
  have hmul:=congrArg (fun x:Nat=>c*x) (Nat.sub_add_cancel (show 1≤Q by omega))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  change c*M j+c=c*Q at hmul
  have h1:=Nat.mul_le_mul_right Q hc1'
  simp only [Nat.add_mul,Nat.mul_assoc] at h1
  have h2:=Nat.mul_lt_mul_of_pos_right hc2' hQ
  simp only [Nat.mul_assoc] at h2
  have hQmod:Q%100=0:=by
    have he:Q=100*10^(j-2):=by
      dsimp [Q];rw [←show 10^2=100 from rfl,←Nat.pow_add,show 2+(j-2)=j by omega]
    simp [he,Nat.mul_mod]
  have hmod:=congrArg (fun x:Nat=>x%100) hmul
  change (c*M j+c)%100=(c*Q)%100 at hmod
  have hR:(c*Q)%100=0:=by rw [Nat.mul_mod,hQmod,Nat.mul_zero,Nat.zero_mod]
  rw [Nat.add_mod (c*M j) c 100,hcu,hR] at hmod
  rw [Nat.pow_add]
  change 8*(P*Q)≤c*M j ∧ c*M j<9*(P*Q) ∧ (c*M j)%100=37
  omega

theorem A_eight_bounds (k : Nat) :
    8*10^(2*r k)≤A k*M (r k) ∧ A k*M (r k)<9*10^(2*r k) ∧
      (A k*M (r k))%100=37 := by
  have hx:=X_ge k
  have hH:=H_split k
  have hAmod:A k%100=63:=by
    unfold A
    rw [X_split]
    simp [Nat.add_mod,Nat.mul_mod]
  have h:=product_eight_bounds (r k) (r k) (A k) (by unfold r;omega) (by omega)
    (by rw [←H_r,hH];unfold A;omega)
    (by rw [←H_r,hH];unfold A;omega) hAmod
  simpa [show 2*r k=r k+r k by omega] using h

theorem C_eight_bounds (k m : Nat) (hm:2≤m) :
    8*10^(L k m+r k+1)≤C k*M (L k m) ∧ C k*M (L k m)<9*10^(L k m+r k+1) ∧
      (C k*M (L k m))%100=37 := by
  have hx:=X_ge k
  have hH:=H_split k
  have hr:r k≥5:=by unfold r;omega
  have hL:r k+1≤L k m:=by
    have h:=Nat.mul_le_mul_right (r k) hm
    change 2*r k≤L k m at h
    omega
  have hp:10^(r k+1)=1000*X k:=by rw [Nat.pow_succ,←H_r,hH];omega
  have hCmod:C k%100=63:=by
    unfold C
    rw [X_split]
    simp [Nat.add_mod,Nat.mul_mod]
  have h:=product_eight_bounds (r k+1) (L k m) (C k) (by omega) hL
    (by rw [hp];unfold C;omega)
    (by rw [hp];unfold C;omega) hCmod
  simpa [show r k+1+L k m=L k m+r k+1 by omega] using h

def Geom (H : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => 1+H*Geom H m

theorem geom_factor (H m : Nat) (hH:0<H) : (H-1)*Geom H m=H^m-1:=by
  induction m with
  | zero => simp [Geom]
  | succ m ih =>
    simp only [Geom,Nat.mul_add,Nat.mul_one]
    rw [←Nat.mul_assoc,Nat.mul_comm (H-1) H,Nat.mul_assoc,ih]
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.pow_succ,Nat.mul_comm H (H^m)]
    have hp:1≤H^m:=Nat.pow_pos hH
    have hm:=Nat.mul_le_mul_left H hp
    simp only [Nat.mul_one] at hm
    rw [Nat.mul_comm H (H^m)] at hm
    omega

def u (k : Nat) := 2*r k
def w (k m : Nat) := L k m+r k+1
def T (k : Nat) := 10^u k
def U (k m : Nat) := 10^(u k+w k m)
def J (k : Nat) := 10^(u k-1)
def V (k m : Nat) := 10^(u k+w k m-1)
def n7 (k m : Nat) := A k*M (r k)*(1+U k m)+C k*M (L k m)*T k
def n8 (k m : Nat) := M (r k)*((583*X k-275)+C' k*T k*Geom (H k) m+
   (15730*X k-2651)*V k m)

theorem T_split (k : Nat) : T k=10*J k:=by
  unfold T J
  have h:u k≥1:=by unfold u r;omega
  rw [Nat.mul_comm,←Nat.pow_succ,show (u k-1).succ=u k by omega]

theorem U_split (k m : Nat) : U k m=10*V k m:=by
  unfold U V
  have h:u k+w k m≥1:=by unfold u r w;omega
  rw [Nat.mul_comm,←Nat.pow_succ,show (u k+w k m-1).succ=u k+w k m by omega]

theorem J_split (k : Nat) : J k=10*X k*H k := by
  unfold J u X H r
  rw [←Nat.pow_add (a:=10) 1 (k+3)]
  change 10^(2*(k+5)-1)=10^(1+(k+3))*10^(k+5)
  rw [←Nat.pow_add]
  congr 1;omega

theorem V_split (k m : Nat) : V k m=(H k)^(m+3):=by
  unfold V u w L H r
  rw [←Nat.pow_mul]
  congr 1
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm]
  omega

theorem ML_geom (k m : Nat) : M (r k)*Geom (H k) m=M (L k m):=by
  change (H k-1)*Geom (H k) m=10^L k m-1
  rw [geom_factor (H k) m (show 0<H k from Nat.pow_pos (by decide))]
  unfold L
  rw [H_r,←Nat.pow_mul,Nat.mul_comm]

theorem contact_edge_balance (k m : Nat) (hm:2≤m) :
    step (n7 k m)+99*(J k+V k m)=
      (A' k*M (r k)+990*X k)*(1+U k m)+C' k*M (L k m)*T k := by
  have hu:u k≥2:=by unfold u r;omega
  have hw:w k m≥2:=by unfold w r;omega
  have ha:=A_eight_bounds k
  have hc:=C_eight_bounds k m hm
  have hrev:=overlap_eight (u k) (w k m) (A k*M (r k)) (C k*M (L k m))
    hu hw ha.1 ha.2.1 hc.1 hc.2.1 ha.2.2 hc.2.2
  change reverse10 (n7 k m)+99*(J k+V k m)=
    reverse10 (A k*M (r k))*(1+U k m)+reverse10 (C k*M (L k m))*T k at hrev
  have hA:=local_A_step k
  have hC:=local_C_step k m hm
  unfold step at hA hC ⊢
  have haU:=congrArg (fun x:Nat=>x*(1+U k m)) hA
  have hcT:=congrArg (fun x:Nat=>x*T k) hC
  simp only [Nat.add_mul] at haU hcT
  calc
    _=n7 k m+(reverse10 (n7 k m)+99*(J k+V k m)):=by omega
    _=n7 k m+(reverse10 (A k*M (r k))*(1+U k m)+reverse10 (C k*M (L k m))*T k):=by rw [hrev]
    _= _ := by
      unfold n7
      rw [Nat.add_mul (A' k*M (r k)) (990*X k)]
      omega

theorem contact_factor_balance (k m : Nat) :
    n8 k m+99*(J k+V k m)=
      (A' k*M (r k)+990*X k)*(1+U k m)+C' k*M (L k m)*T k := by
  have hx:=X_ge k
  have hH:=H_split k
  have hJ:=J_split k
  have hU:=U_split k m
  let P:=M (r k)
  let B:=583*X k-275
  let D:=15730*X k-2651
  have hP:P+1=H k:=by unfold P M;rw [←H_r];omega
  have hA:B+990*X k=A' k:=by unfold B A';omega
  have hD:D=10*A' k+99:=by unfold D A';omega
  have h1:=congrArg (fun x:Nat=>990*X k*x) hP
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:=congrArg (fun x:Nat=>P*x) hA
  simp only [Nat.mul_add] at h2
  have h1':99*J k=990*X k*H k:=by
    rw [hJ]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have hlo:P*B+99*J k=A' k*P+990*X k:=by
    rw [h1']
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h1 h2 ⊢
    omega
  have htop:P*D+99=10*(A' k*P+990*X k):=by
    rw [hD,Nat.mul_add,Nat.mul_add]
    have h3:=congrArg (fun x:Nat=>x*99) hP
    simp only [Nat.add_mul,Nat.one_mul] at h3
    have h4:H k*99=10*(990*X k):=by rw [hH];simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [h4] at h3
    rw [Nat.mul_comm P (10*A' k),←Nat.mul_assoc 10 (A' k) P]
    omega
  have htopV:=congrArg (fun x:Nat=>x*V k m) htop
  simp only [Nat.add_mul] at htopV
  rw [Nat.mul_comm 10 (A' k*P+990*X k),Nat.mul_assoc (A' k*P+990*X k) 10 (V k m),←hU] at htopV
  have hg:=ML_geom k m
  have hmid:P*(C' k*T k*Geom (H k) m)=C' k*M (L k m)*T k:=by
    change P*Geom (H k) m=M (L k m) at hg
    rw [show P*(C' k*T k*Geom (H k) m)=(C' k*T k)*(P*Geom (H k) m) by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm],hg]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  unfold n8
  change P*(B+C' k*T k*Geom (H k) m+D*V k m)+99*(J k+V k m)=
    (A' k*P+990*X k)*(1+U k m)+C' k*M (L k m)*T k
  rw [Nat.mul_add,Nat.mul_add,hmid,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have hPc:P*A' k=A' k*P:=Nat.mul_comm _ _
  rw [←Nat.mul_assoc P D (V k m)]
  omega

theorem actual_contact (k m : Nat) (hm:2≤m) : step (n7 k m)=n8 k m := by
  have h1:=contact_edge_balance k m hm
  have h2:=contact_factor_balance k m
  omega

theorem retained_rank_actual (k m : Nat) (hm:2≤m) : M (r k) ∣ step (n7 k m) := by
  rw [actual_contact k m hm]
  exact Nat.dvd_mul_right _ _

theorem n7_bounds (k m : Nat) (hm:2≤m) :
    8*10^(u k+w k m+u k)≤n7 k m ∧ n7 k m<9*10^(u k+w k m+u k) ∧
      n7 k m%10=7 := by
  let a0:=A k*M (r k)
  let c0:=C k*M (L k m)
  let P:=T k
  let Q:=10^(w k m)
  let al:=a0-8*P
  let cl:=c0-8*Q
  have hu:u k≥2:=by unfold u r;omega
  have hw:w k m≥2:=by unfold w r;omega
  have ha:=A_eight_bounds k
  have hc:=C_eight_bounds k m hm
  change 8*P≤a0 ∧ a0<9*P ∧ a0%100=37 at ha
  change 8*Q≤c0 ∧ c0<9*Q ∧ c0%100=37 at hc
  have haeq:al+8*P=a0:=Nat.sub_add_cancel ha.1
  have hceq:cl+8*Q=c0:=Nat.sub_add_cancel hc.1
  have hal:al<P:=by omega
  have hcl:cl<Q:=by omega
  have hp100:P%100=0:=by
    have he:P=100*10^(u k-2):=by unfold P T;rw [←show 10^2=100 from rfl,←Nat.pow_add,show 2+(u k-2)=u k by omega]
    simp [he,Nat.mul_mod]
  have hq100:Q%100=0:=by
    have he:Q=100*10^(w k m-2):=by unfold Q;rw [←show 10^2=100 from rfl,←Nat.pow_add,show 2+(w k m-2)=w k m by omega]
    simp [he,Nat.mul_mod]
  have hclu:cl%100=37:=by
    have h:=congrArg (fun x:Nat=>x%100) hceq
    change (cl+8*Q)%100=c0%100 at h
    rw [Nat.add_mod,Nat.mul_mod,hq100,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,hc.2.2] at h
    exact h
  have hcl8:cl+8<Q:=by omega
  have ha8:a0+8<9*P:=by omega
  have hU:U k m=P*Q:=by unfold U P T Q;rw [Nat.pow_add]
  have heN:n7 k m=al+P*((cl+8)+Q*(a0+8)):=by
    unfold n7
    change a0*(1+U k m)+c0*P=_
    rw [hU]
    have h:=congrArg (fun x:Nat=>P*x) hceq
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_one] at h ⊢
    omega
  have ht1:=Nat.mul_le_mul_left P (show cl+8+1≤Q by omega)
  rw [Nat.mul_add,Nat.mul_one] at ht1
  have htail:al+P*(cl+8)<P*Q:=by omega
  have h1:=Nat.mul_le_mul_left (P*Q) (show 8*P≤a0+8 by omega)
  have h2:=Nat.mul_le_mul_left (P*Q) (show a0+8+1≤9*P by omega)
  rw [Nat.mul_add,Nat.mul_one] at h2
  have hN:n7 k m=(al+P*(cl+8))+(P*Q)*(a0+8):=by rw [heN,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]
  have hpow:10^(u k+w k m+u k)=P*Q*P:=by simp [P,T,Q,Nat.pow_add]
  rw [hpow]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h1 h2 hN ⊢
  refine ⟨by omega,by omega,?_⟩
  unfold n7
  change (a0*(1+U k m)+c0*P)%10=7
  have hPmod:P%10=0:=by omega
  have hQmod:Q%10=0:=by omega
  have hUmod:U k m%10=0:=by rw [hU,Nat.mul_mod,hPmod,Nat.zero_mul,Nat.zero_mod]
  have ha0mod:a0%10=7:=by omega
  have hfirst:(a0*(1+U k m))%10=7:=by
    rw [Nat.mul_mod,ha0mod,Nat.add_mod,hUmod]
  have hsecond:(c0*P)%10=0:=by rw [Nat.mul_mod,hPmod,Nat.mul_zero,Nat.zero_mod]
  rw [Nat.add_mod,hfirst,hsecond]

theorem genuine_safe_contact (k m : Nat) (hm:2≤m) :
    ¬Palindrome (n7 k m) ∧ ¬Palindrome (n8 k m) ∧
    10^(u k+w k m+u k+1)≤n8 k m ∧ n8 k m<10^(u k+w k m+u k+2) := by
  let j:=u k+w k m+u k
  let n:=n7 k m
  obtain ⟨hl,hh,hu⟩:=n7_bounds k m hm
  change 8*10^j≤n at hl
  change n<9*10^j at hh
  change n%10=7 at hu
  have hn:0<n:=by have hp:0<10^j:=Nat.pow_pos (by decide);omega
  have hLo:10^j≤n:=by omega
  have hHi:n<10^(j+1):=by rw [Nat.pow_succ];omega
  obtain ⟨d,hcan⟩:=ModularAutonomy.canonical_of_pow_bounds n (j+1) (by omega)
    (by simpa using hLo) hHi
  have hlead:=ModularAutonomy.canonical_lead_of_interval n j 8 d hcan hl hh
  have hrevU:=AstraModular.reverse10_mod10 n d (j+1) hcan
  rw [show j+1-1=j by omega,hlead] at hrevU
  have hrev:=reverse10_value d (j+1) hcan.2.1 (Or.inr hcan.2.2.1)
  rw [hcan.2.2.2] at hrev
  have hd0:=hcan.2.1 0 (by omega)
  have hunit:d 0=7:=by
    rw [←hcan.2.2.2,value_shift] at hu
    omega
  have hrevLo:7*10^j≤reverse10 n:=by
    rw [hrev]
    simp [value,reflected,hunit]
  have hrevHi:reverse10 n<10^(j+1):=by
    rw [hrev]
    apply ModularAutonomy.value_lt_pow
    intro i hi
    exact hcan.2.1 (j+1-1-i) (by omega)
  have hg:=actual_contact k m hm
  change step n=n8 k m at hg
  have hlo8:10^(j+1)≤n8 k m:=by rw [←hg,step,Nat.pow_succ];omega
  have hhi8:n8 k m<2*10^(j+1):=by rw [←hg,step];omega
  have hhi8full:n8 k m<10^(j+2):=by
    rw [show j+2=j+1+1 by omega,Nat.pow_succ];omega
  have hu8:n8 k m%10=5:=by rw [←hg,step,Nat.add_mod,hu,hrevU]
  obtain ⟨e,hce⟩:=ModularAutonomy.canonical_of_pow_bounds (n8 k m) (j+2) (by omega)
    (by simpa only [Nat.add_sub_cancel] using hlo8) hhi8full
  have hl8:=ModularAutonomy.canonical_lead_of_interval (n8 k m) (j+1) 1 e hce
    (by simpa using hlo8) (by simpa using hhi8)
  have hr8:=AstraModular.reverse10_mod10 (n8 k m) e (j+2) hce
  rw [show j+2-1=j+1 by omega,hl8] at hr8
  refine ⟨?_,?_,hlo8,hhi8full⟩
  · intro hp
    change reverse10 n=n at hp
    omega
  · intro hp
    unfold Palindrome at hp
    omega

theorem separated_three (a c g A0 C0 : Nat) (ha:0<a) (hc:0<c)
    (hal:10^(a-1)≤A0) (hah:A0<10^a) (hcl:10^(c-1)≤C0) (hch:C0<10^c) :
    reverse10 (A0*(1+10^(a+g+(c+g)))+C0*10^(a+g))=
      reverse10 A0*(1+10^(a+g+(c+g)))+reverse10 C0*10^(a+g) := by
  let u:=a+g
  let w:=c+g
  have hAu:A0<10^u:=by
    have h:=Nat.pow_le_pow_right (by decide : 0<10) (show a≤u by dsimp [u];omega)
    omega
  have hCw:C0<10^w:=by
    have h:=Nat.pow_le_pow_right (by decide : 0<10) (show c≤w by dsimp [w];omega)
    omega
  have hr:=ordinary_reverse_three_blocks u w a A0 C0 A0 hAu hCw hah ha hal
  have hRA:=reverse_canonical a A0 ha hal hah
  have hRC:=reverse_canonical c C0 hc hcl hch
  have hPA:=reverse_high_zeros a g A0 hah
  have hPC:=reverse_high_zeros c g C0 hch
  change paddedReverse u A0=10^g*paddedReverse a A0 at hPA
  change paddedReverse w C0=10^g*paddedReverse c C0 at hPC
  rw [←hRA] at hPA
  rw [←hRC] at hPC
  change reverse10 (A0+10^u*(C0+10^w*A0))=
    paddedReverse a A0+10^a*(paddedReverse w C0+10^w*paddedReverse u A0) at hr
  rw [←hRA,hPC,hPA] at hr
  have he:A0+10^u*(C0+10^w*A0)=A0*(1+10^(u+w))+C0*10^u:=by
    rw [Nat.pow_add 10 u w]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    omega
  rw [he] at hr
  change reverse10 (A0*(1+10^(u+w))+C0*10^u)=reverse10 A0*(1+10^(u+w))+reverse10 C0*10^u
  have huP:10^u=10^a*10^g:=Nat.pow_add 10 a g
  have h1:10^a*(10^g*reverse10 C0)=10^u*reverse10 C0:=by rw [←Nat.mul_assoc,←huP]
  have h2:10^a*(10^w*(10^g*reverse10 A0))=(10^u*10^w)*reverse10 A0:=by
    rw [huP];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [hr,Nat.mul_add,h1,h2,Nat.pow_add 10 u w,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_comm (10^u) (reverse10 C0),Nat.mul_comm (10^u*10^w) (reverse10 A0)]
  omega

theorem shifted_middle_three (a c A0 C0 : Nat) (ha:0<a) (hc:0<c)
    (hal:10^(a-1)≤A0) (hah:A0<10^a) (hcl:10^(c-1)≤C0) (hch:C0<10^c) :
    reverse10 (A0*(1+10^(a+(c+1)))+10*C0*10^a)=
      reverse10 A0*(1+10^(a+(c+1)))+reverse10 C0*10^a := by
  have hC:10*C0<10^(c+1):=by
    rw [Nat.pow_succ,Nat.mul_comm (10^c) 10]
    exact Nat.mul_lt_mul_of_pos_left hch (by decide)
  have hr:=ordinary_reverse_three_blocks a (c+1) a A0 (10*C0) A0 hah hC hah ha hal
  have hRA:=reverse_canonical a A0 ha hal hah
  have hRC:=reverse_canonical c C0 hc hcl hch
  have hPC:=reverse_low_zeros 1 c C0 hch
  change paddedReverse (1+c) (10*C0)=paddedReverse c C0 at hPC
  rw [Nat.add_comm 1 c,←hRC] at hPC
  rw [←hRA,hPC] at hr
  have he:A0+10^a*(10*C0+10^(c+1)*A0)=A0*(1+10^(a+(c+1)))+10*C0*10^a:=by
    rw [Nat.pow_add 10 a (c+1)]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    omega
  rw [he] at hr
  rw [hr,Nat.pow_add 10 a (c+1),Nat.mul_add,Nat.mul_add,Nat.mul_one]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  omega

theorem rep_product_bounds (p j c : Nat) (hp:0<p) (hpj:p≤j)
    (hc1:10^(p-1)≤c-1) (hc2:c<10^p) :
    10^(j+p-1)≤c*M j ∧ c*M j<10^(j+p) := by
  have hP:0<10^p:=Nat.pow_pos (by decide)
  have hQ:0<10^j:=Nat.pow_pos (by decide)
  have hPQ:=Nat.pow_le_pow_right (by decide : 0<10) hpj
  have h1:=congrArg (fun x:Nat=>c*x) (Nat.sub_add_cancel (show 1≤10^j by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  change c*M j+c=c*10^j at h1
  have h2:=congrArg (fun x:Nat=>x*10^j) (Nat.sub_add_cancel (show 1≤c by have h:=Nat.pow_pos (by decide:0<10) (n:=p-1);omega))
  simp only [Nat.add_mul,Nat.one_mul] at h2
  have h3:=Nat.mul_le_mul_right (10^j) hc1
  have h4:=Nat.mul_lt_mul_of_pos_right hc2 hQ
  rw [show j+p-1=j+(p-1) by omega,Nat.pow_add,Nat.pow_add]
  rw [Nat.mul_comm (10^j) (10^(p-1)),Nat.mul_comm (10^j) (10^p)]
  omega

def Rep (j : Nat) := value (fun _ => 1) j

theorem rep_balance (j : Nat) : 9*Rep j+1=10^j:=by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Rep,value,Nat.one_mul,Nat.pow_succ,Nat.mul_add] at ih ⊢
    omega

theorem rep_eq (j : Nat) : M j=9*Rep j:=by unfold M;have h:=rep_balance j;omega

theorem rep_pred_bounds (j : Nat) (hj:2≤j) :
    10^(j-1)≤Rep j-1 ∧ Rep j<10^j := by
  obtain ⟨q,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have h:=rep_balance q
  change 9*value (fun _=>1) q+1=10^q at h
  have hq:0<q:=by omega
  have hp:10≤10^q:=by simpa using Nat.pow_le_pow_right (by decide:0<10) (show 1≤q by omega)
  unfold Rep
  simp only [value,Nat.one_mul,Nat.add_sub_cancel,Nat.succ_sub_one,Nat.pow_succ]
  omega

theorem rep_step (p j : Nat) (hp:2≤p) (hpj:p≤j) :
    step (Rep p*M j)=11*10^(p-1)*M j := by
  obtain ⟨hlo,hhi⟩:=rep_pred_bounds p hp
  have hpos:0<Rep p:=by have h:0<10^(p-1):=Nat.pow_pos (by decide);omega
  have hr:=reverse_factor p (j-p) (Rep p) (by omega) hpos
    (by rw [show p+(j-p)=j by omega];have h:=Nat.pow_le_pow_right (by decide:0<10) hpj;omega)
    hlo (by omega)
  rw [show p+(j-p)=j by omega] at hr
  have hrp:paddedReverse p (Rep p)=Rep p:=by
    unfold Rep
    rw [reverse_value (fun _=>1) p (by intro i hi;simp)]
    rfl
  have hu:Rep p%10=1:=by
    obtain ⟨q,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    unfold Rep;rw [value_shift];omega
  have hpred:=reverse_predecessor_unit (p-1) (Rep p) (by omega)
  rw [show p-1+1=p by omega,hrp] at hpred
  unfold step
  rw [Nat.mul_comm (Rep p) (M j)]
  change M j*Rep p+reverse10 ((10^j-1)*Rep p)=_
  rw [hr]
  change M j*Rep p+M j*(10^p-paddedReverse p (Rep p-1))=_
  rw [←Nat.mul_add,Nat.mul_comm]
  congr 1
  have hp10:10^p=10*10^(p-1):=by rw [Nat.mul_comm,←Nat.pow_succ,show (p-1).succ=p by omega]
  omega

theorem overlap_one (u w A C : Nat) (hu:2≤u) (hw:2≤w)
    (hAl:10^u≤A) (hAh:A<2*10^u)
    (hCl:10^w≤C) (hCh:C<2*10^w)
    (hAu:A%10=6) (hCu:C%10=6) :
    reverse10 (A*(1+10^(u+w))+C*10^u)=
      reverse10 A*(1+10^(u+w))+reverse10 C*10^u := by
  let P:=10^u
  let Q:=10^w
  let AL:=A-P
  let CL:=C-Q
  have hA:AL+P=A:=Nat.sub_add_cancel hAl
  have hC:CL+Q=C:=Nat.sub_add_cancel hCl
  have hAL:AL<P:=by omega
  have hCL:CL<Q:=by omega
  have hPmod:P%10=0:=by
    have he:P=10^(u-1)*10:=by unfold P;rw [←Nat.pow_succ,show (u-1).succ=u by omega]
    simp [he,Nat.mul_mod]
  have hQmod:Q%10=0:=by
    have he:Q=10^(w-1)*10:=by unfold Q;rw [←Nat.pow_succ,show (w-1).succ=w by omega]
    simp [he,Nat.mul_mod]
  have hCLu:CL%10=6:=by
    have he:=congrArg (fun x:Nat=>x%10) hC
    change (CL+Q)%10=C%10 at he
    rw [Nat.add_mod,hQmod,Nat.add_zero,Nat.mod_mod,hCu] at he
    exact he
  have hCL1:CL+1<Q:=by omega
  have hp:100≤P:=Nat.pow_le_pow_right (by decide : 0<10) hu
  have hA1:A+1<10*P:=by omega
  have hAe:A<10^(u+1):=by rw [Nat.pow_succ];change A<P*10;omega
  have hCe:C<10^(w+1):=by rw [Nat.pow_succ];change C<Q*10;omega
  have hrA:=reverse_canonical (u+1) A (by omega) (by simpa [P] using hAl) hAe
  have hrC:=reverse_canonical (w+1) C (by omega) (by simpa [Q] using hCl) hCe
  have hpadA:=reverse_blocks u 1 AL 1 hAL (by decide)
  change paddedReverse (u+1) (AL+P*1)=_ at hpadA
  rw [Nat.mul_one,hA,reverse_one] at hpadA
  have hpadC:=reverse_blocks w 1 CL 1 hCL (by decide)
  change paddedReverse (w+1) (CL+Q*1)=_ at hpadC
  rw [Nat.mul_one,hC,reverse_one] at hpadC
  change paddedReverse (u+1) A=1+10*paddedReverse u AL at hpadA
  change paddedReverse (w+1) C=1+10*paddedReverse w CL at hpadC
  have hrA1:=reverse_add_one (u-1) A
    (by rw [show u-1+2=u+1 by omega];exact hAe) hAu
  rw [show u-1+2=u+1 by omega,show u-1+1=u by omega] at hrA1
  have hrCL1:=reverse_add_one (w-2) CL
    (by rw [show w-2+2=w by omega];exact hCL) hCLu
  rw [show w-2+2=w by omega,show w-2+1=w-1 by omega] at hrCL1
  have heN:A*(1+10^(u+w))+C*10^u=AL+P*((CL+1)+Q*(A+1)):=by
    rw [Nat.pow_add]
    change A*(1+P*Q)+C*P=AL+P*((CL+1)+Q*(A+1))
    have hcP:=congrArg (fun x:Nat=>P*x) hC
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_one] at hcP ⊢
    omega
  rw [heN]
  have hrev:=ordinary_reverse_three_blocks u w (u+1) AL (CL+1) (A+1) hAL hCL1
    (by rw [Nat.pow_succ];change A+1<P*10;omega)
    (by omega) (by simpa [P] using (show P≤A+1 by omega))
  rw [Nat.pow_succ,Nat.mul_comm (10^u) 10] at hrev
  change reverse10 (AL+P*((CL+1)+Q*(A+1)))=
    paddedReverse (u+1) (A+1)+(10*P)*(paddedReverse w (CL+1)+Q*paddedReverse u AL) at hrev
  rw [hrev,hrA,hrC,hpadA,hpadC,Nat.pow_add]
  change paddedReverse (u+1) (A+1)+10*P*(paddedReverse w (CL+1)+Q*paddedReverse u AL)=
      (1+10*paddedReverse u AL)*(1+P*Q)+(1+10*paddedReverse w CL)*P
  have hQ:Q=10*10^(w-1):=by
    unfold Q;rw [Nat.mul_comm,←Nat.pow_succ,show (w-1).succ=w by omega]
  rw [hrA1,hrCL1,hpadA]
  change 1+10*paddedReverse u AL+P+10*P*(paddedReverse w CL+10^(w-1)+Q*paddedReverse u AL)=_
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
  have heq:10*(P*10^(w-1))=P*Q:=by rw [hQ];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  omega

theorem short_overlap_no_borrow (r E : Nat) (hr:0<r) (he2:2≤E)
    (he:E<10^r) (hu:(E-1)%10≠0) :
    reverse10 ((10^r+E)*M r)=
      (10^(r+1)-paddedReverse (r+1) (10^r+E-1))*M r := by
  let H:=10^r
  let B:=H+E
  let P:=M r
  let R:=paddedReverse r (E-1)
  let Rm:=paddedReverse r (E-2)
  let Rl:=paddedReverse r (H-E)
  have hH:0<H:=Nat.pow_pos (by decide)
  have hP:P+1=H:=by unfold P M H;omega
  have hrev:=ordinary_reverse_three_blocks r r 1 (H-E) (E-2) 1
    (by change H-E<H;omega) (by change E-2<H;omega)
    (by decide) (by decide) (by decide)
  have hBM:=congrArg (fun x:Nat=>B*x) hP
  simp only [Nat.mul_add,Nat.mul_one] at hBM
  have hform:B*P=(H-E)+H*((E-2)+H):=by
    have hE:=congrArg (fun x:Nat=>H*x) (Nat.sub_add_cancel he2)
    simp only [Nat.mul_add] at hE
    change H*(E-2)+H*2=H*E at hE
    have hBH:B*H=H*H+H*E:=by unfold B;rw [Nat.add_mul,Nat.mul_comm E H]
    rw [hBH] at hBM
    rw [Nat.mul_add]
    rw [Nat.mul_comm H 2] at hE
    have hBE:B=H+E:=rfl
    omega
  change reverse10 (H-E+H*(E-2+H*1))=1+10*(Rm+H*Rl) at hrev
  rw [Nat.mul_one,←hform] at hrev
  have hcomp:=reverse_complement r (E-1) (by change E-1<H;omega)
  change paddedReverse r (H-1-(E-1))+R+1=H at hcomp
  rw [show H-1-(E-1)=H-E by omega] at hcomp
  change Rl+R+1=H at hcomp
  have hpred:=reverse_predecessor_unit (r-1) (E-1) hu
  rw [show r-1+1=r by omega,show E-1-1=E-2 by omega] at hpred
  change Rm+10^(r-1)=R at hpred
  have hHr:H=10*10^(r-1):=by unfold H;rw [Nat.mul_comm,←Nat.pow_succ,show (r-1).succ=r by omega]
  have hBrev:=reverse_blocks r 1 (E-1) 1 (by change E-1<H;omega) (by decide)
  rw [reverse_one] at hBrev
  change paddedReverse (r+1) (E-1+H*1)=1+10*R at hBrev
  rw [Nat.mul_one,show E-1+H=B-1 by unfold B;omega] at hBrev
  have hRbound:R<H:=paddedReverse_lt r (E-1)
  have hphi:0≤10*H-(1+10*R):=Nat.zero_le _
  have hphiE:10*H-(1+10*R)+(1+10*R)=10*H:=Nat.sub_add_cancel (by omega)
  have hcompH:=congrArg (fun x:Nat=>10*H*x) hcomp
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hcompH
  have hphiH:=congrArg (fun x:Nat=>x*H) hphiE
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hphiH
  have hphiP:=congrArg (fun x:Nat=>(10*H-(1+10*R))*x) hP
  simp only [Nat.mul_add,Nat.mul_one] at hphiP
  change reverse10 (B*P)=_
  rw [hrev,Nat.pow_succ,show 10^r=H from rfl, Nat.mul_comm H 10,show 10^r+E-1=B-1 from rfl,hBrev]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hrev ⊢
  change 1+(10*Rm+10*(H*Rl))=P*(10*H-(1+10*R))
  rw [Nat.mul_comm P]
  rw [Nat.mul_comm H (10*H-(1+10*R))] at hphiH
  simp only [Nat.one_mul] at hcompH
  omega

def Aa6 (k : Nat) := 176*X k-66
def Cc6 (k : Nat) := 1760*X k-66

theorem rev_tail_67 (k : Nat) : paddedReverse (k+3) (X k-67)=34*10^(k+1)-1 := by
  have hx:=X_ge k
  have h:=reverse_complement (k+3) 66 (by change 66<X k;omega)
  rw [show 10^(k+3)-1-66=X k-67 by rfl] at h
  have h2:=reverse_high_zeros 2 (k+1) 66 (by decide)
  have he:paddedReverse 2 66=66:=by decide
  rw [he] at h2
  rw [show 2+(k+1)=k+3 by omega] at h2
  rw [h2] at h
  have hX:X k=100*10^(k+1):=by unfold X;rw [show k+3=2+(k+1) by omega,Nat.pow_add]
  change paddedReverse (k+3) (X k-67)+10^(k+1)*66+1=X k at h
  omega

theorem rev_A6_pred (k : Nat) : paddedReverse (r k+1) (Aa6 k-1)=340*X k-429 := by
  have hx:=X_ge k
  have h:=reverse_blocks (k+3) 3 (X k-67) 175 (by change X k-67<X k;omega) (by decide)
  rw [rev_tail_67] at h
  have he:paddedReverse 3 175=571:=by decide
  rw [he] at h
  change paddedReverse (r k+1) (X k-67+X k*175)=571+1000*(34*10^(k+1)-1) at h
  rw [show X k-67+X k*175=Aa6 k-1 by unfold Aa6;rw [Nat.mul_comm (X k) 175];omega] at h
  have hX:X k=100*10^(k+1):=by unfold X;rw [show k+3=2+(k+1) by omega,Nat.pow_add]
  have hbal:=congrArg (fun n:Nat=>1000*n) (Nat.sub_add_cancel (show 1≤34*10^(k+1) by have h:0<10^(k+1):=Nat.pow_pos (by decide);omega))
  simp only [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at hbal
  omega

theorem rev_C6_pred (k : Nat) : paddedReverse (r k+2) (Cc6 k-1)=3400*X k-429 := by
  have hx:=X_ge k
  have h:=reverse_blocks (k+3) 4 (X k-67) 1759 (by change X k-67<X k;omega) (by decide)
  rw [rev_tail_67] at h
  have he:paddedReverse 4 1759=9571:=by decide
  rw [he] at h
  change paddedReverse (r k+2) (X k-67+X k*1759)=9571+10000*(34*10^(k+1)-1) at h
  rw [show X k-67+X k*1759=Cc6 k-1 by unfold Cc6;rw [Nat.mul_comm (X k) 1759];omega] at h
  have hX:X k=100*10^(k+1):=by unfold X;rw [show k+3=2+(k+1) by omega,Nat.pow_add]
  have hbal:=congrArg (fun n:Nat=>10000*n) (Nat.sub_add_cancel (show 1≤34*10^(k+1) by have h:0<10^(k+1):=Nat.pow_pos (by decide);omega))
  simp only [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at hbal
  omega

theorem step_A6 (k : Nat) : step (Aa6 k*M (r k))=A k*M (r k) := by
  have hx:=X_ge k
  have hH:=H_split k
  let E:=76*X k-66
  have hE2:2≤E:=by unfold E;omega
  have hE:H k+E=Aa6 k:=by unfold E Aa6;omega
  have hXmod:X k%10=0:=by rw [X_split];simp [Nat.mul_mod]
  have hEu:(E-1)%10≠0:=by
    have he:E-1+67=76*X k:=by unfold E;omega
    have hm:=congrArg (fun x:Nat=>x%10) he
    change ((E-1)+67)%10=(76*X k)%10 at hm
    rw [Nat.add_mod,Nat.mul_mod,hXmod,Nat.mul_zero,Nat.zero_mod] at hm
    omega
  have h:=short_overlap_no_borrow (r k) E (by unfold r;omega) hE2
    (by rw [←H_r];unfold E;omega) hEu
  rw [←H_r,hE,rev_A6_pred,Nat.pow_succ,←H_r,hH] at h
  unfold step
  rw [h,←Nat.add_mul]
  congr 1
  unfold Aa6 A
  omega

theorem step_C6 (k m : Nat) (hm:2≤m) :
    step (Cc6 k*M (L k m))=C k*M (L k m) := by
  have hx:=X_ge k
  have hL:r k+2≤L k m:=by
    have hh:=Nat.mul_le_mul_right (r k) hm
    change 2*r k≤L k m at hh
    have h:r k≥5:=by unfold r;omega
    omega
  have hPow:10^(r k+2)=10000*X k:=by unfold r X;rw [show k+5+2=k+3+4 by omega,Nat.pow_add,Nat.mul_comm]
  have hPow1:10^(r k+2-1)=1000*X k:=by unfold r X;rw [show k+5+2-1=k+3+3 by omega,Nat.pow_add,Nat.mul_comm]
  let e:=L k m-(r k+2)
  have he:r k+2+e=L k m:=by dsimp [e];omega
  have hc0:0<Cc6 k:=by unfold Cc6;omega
  have hct:Cc6 k<10^(r k+2):=by rw [hPow];unfold Cc6;omega
  have hctL:Cc6 k<10^L k m:=by have h:=Nat.pow_le_pow_right (by decide : 0<10) hL;omega
  have hcl:10^(r k+2-1)≤Cc6 k-1:=by rw [hPow1];unfold Cc6;omega
  have h:=reverse_factor (r k+2) e (Cc6 k) (by omega) hc0 (by rwa [he]) hcl (by omega)
  rw [he,rev_C6_pred,hPow] at h
  unfold step
  rw [Nat.mul_comm (Cc6 k) (M (L k m))]
  change M (L k m)*Cc6 k+reverse10 ((10^L k m-1)*Cc6 k)=_
  rw [h]
  change M (L k m)*Cc6 k+M (L k m)*(10000*X k-(3400*X k-429))=_
  rw [←Nat.mul_add,Nat.mul_comm]
  congr 1
  unfold Cc6 C
  omega

theorem product_one_bounds (p j c : Nat) (hp:2≤p) (hpj:p≤j)
    (hc1:10^p+2≤c) (hc2:c<2*10^p) (hcu:c%10=4) :
    10^(p+j)≤c*M j ∧ c*M j<2*10^(p+j) ∧ (c*M j)%10=6 := by
  let P:=10^p
  let Q:=10^j
  have hPQ:P≤Q:=Nat.pow_le_pow_right (by decide) hpj
  have hQ:0<Q:=Nat.pow_pos (by decide)
  have hc1':P+2≤c:=hc1
  have hc2':c<2*P:=hc2
  have hmul:=congrArg (fun x:Nat=>c*x) (Nat.sub_add_cancel (show 1≤Q by omega))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  change c*M j+c=c*Q at hmul
  have h1:=Nat.mul_le_mul_right Q hc1'
  simp only [Nat.add_mul,Nat.mul_assoc] at h1
  have h2:=Nat.mul_lt_mul_of_pos_right hc2' hQ
  simp only [Nat.mul_assoc] at h2
  have hQmod:Q%10=0:=by
    have hj:0<j:=by omega
    have he:Q=10^(j-1)*10:=by unfold Q;rw [←Nat.pow_succ,show (j-1).succ=j by omega]
    simp [he,Nat.mul_mod]
  have hmod:=congrArg (fun x:Nat=>x%10) hmul
  change (c*M j+c)%10=(c*Q)%10 at hmod
  have hR:(c*Q)%10=0:=by rw [Nat.mul_mod,hQmod,Nat.mul_zero,Nat.zero_mod]
  rw [Nat.add_mod (c*M j) c 10,hcu,hR] at hmod
  rw [Nat.pow_add]
  change P*Q≤c*M j ∧ c*M j<2*(P*Q) ∧ (c*M j)%10=6
  omega

def n6 (k m : Nat) := Aa6 k*M (r k)*(1+U k m)+Cc6 k*M (L k m)*T k

theorem step_n6 (k m : Nat) (hm:2≤m) : step (n6 k m)=n7 k m := by
  have hx:=X_ge k
  have hH:=H_split k
  have hXmod:X k%10=0:=by rw [X_split];simp [Nat.mul_mod]
  have hAu:Aa6 k%10=4:=by
    have he:Aa6 k+66=176*X k:=by unfold Aa6;omega
    have hh:=congrArg (fun x:Nat=>x%10) he
    change (Aa6 k+66)%10=(176*X k)%10 at hh
    rw [Nat.add_mod,Nat.mul_mod,hXmod,Nat.mul_zero,Nat.zero_mod] at hh
    omega
  have hCu:Cc6 k%10=4:=by
    have he:Cc6 k+66=1760*X k:=by unfold Cc6;omega
    have hh:=congrArg (fun x:Nat=>x%10) he
    change (Cc6 k+66)%10=(1760*X k)%10 at hh
    rw [Nat.add_mod,Nat.mul_mod,hXmod,Nat.mul_zero,Nat.zero_mod] at hh
    omega
  have hA:=product_one_bounds (r k) (r k) (Aa6 k) (by unfold r;omega) (by omega)
    (by rw [←H_r,hH];unfold Aa6;omega) (by rw [←H_r,hH];unfold Aa6;omega) hAu
  have hp:10^(r k+1)=1000*X k:=by rw [Nat.pow_succ,←H_r,hH];omega
  have hL:r k+1≤L k m:=by
    have h:=Nat.mul_le_mul_right (r k) hm
    change 2*r k≤L k m at h
    have hr:r k≥5:=by unfold r;omega
    omega
  have hC:=product_one_bounds (r k+1) (L k m) (Cc6 k) (by unfold r;omega) hL
    (by rw [hp];unfold Cc6;omega) (by rw [hp];unfold Cc6;omega) hCu
  rw [show r k+r k=u k by unfold u;omega] at hA
  rw [show r k+1+L k m=w k m by unfold w;omega] at hC
  have hr:=overlap_one (u k) (w k m) (Aa6 k*M (r k)) (Cc6 k*M (L k m))
    (by unfold u r;omega) (by unfold w r;omega) hA.1 hA.2.1 hC.1 hC.2.1 hA.2.2 hC.2.2
  change reverse10 (n6 k m)=reverse10 (Aa6 k*M (r k))*(1+U k m)+reverse10 (Cc6 k*M (L k m))*T k at hr
  have ha:=step_A6 k
  have hc:=step_C6 k m hm
  unfold step at ha hc ⊢
  rw [hr];unfold n6 n7
  have hh:=congrArg (fun x:Nat=>x*(1+U k m)) ha
  have hg:=congrArg (fun x:Nat=>x*T k) hc
  simp only [Nat.add_mul] at hh hg
  omega

def Small (j : Nat) : Prop := j=11 ∨ j=22 ∨ j=44 ∨ j=88
def pairA (k j : Nat) := j*X k+110-j
def pairC (k j : Nat) := 10*j*X k+110-j
def pairN (k m j : Nat) := pairA k j*M (r k)*(1+U k m)+pairC k j*M (L k m)*T k

theorem small_bounds {j : Nat} (hj:Small j) : 11≤j ∧ j≤88:=by
  unfold Small at hj;rcases hj with h|h|h|h <;> omega

theorem small_revs {j : Nat} (hj:Small j) :
    paddedReverse 2 (109-j)=100-j ∧ paddedReverse 2 j=j ∧ paddedReverse 3 (10*j)=j := by
  unfold Small at hj;rcases hj with h|h|h|h <;> subst j <;> decide

theorem pair_pred (k j : Nat) (hj:Small j) :
    paddedReverse (r k) (pairA k j-1)=(100-j)*X k+j ∧
    paddedReverse (r k+1) (pairC k j-1)=(1000-10*j)*X k+j := by
  have hx:=X_ge k
  have hb:=small_bounds hj
  obtain ⟨h1,h2,h3⟩:=small_revs hj
  have htail:=reverse_high_zeros 2 (k+1) (109-j) (by omega)
  rw [show 2+(k+1)=k+3 by omega,h1] at htail
  have hra:=reverse_blocks (k+3) 2 (109-j) j (by change 109-j<X k;omega) (by omega)
  rw [htail,h2] at hra
  have hrc:=reverse_blocks (k+3) 3 (109-j) (10*j) (by change 109-j<X k;omega) (by change 10*j<1000;omega)
  rw [htail,h3] at hrc
  have haeq:109-j+X k*j=pairA k j-1:=by unfold pairA;rw [Nat.mul_comm (X k) j];omega
  have hceq:109-j+X k*(10*j)=pairC k j-1:=by unfold pairC;rw [Nat.mul_comm (X k) (10*j)];omega
  change paddedReverse (r k) (109-j+X k*j)=j+100*(10^(k+1)*(100-j)) at hra
  change paddedReverse (r k+1) (109-j+X k*(10*j))=j+1000*(10^(k+1)*(100-j)) at hrc
  rw [haeq] at hra
  rw [hceq] at hrc
  have hX:X k=100*10^(k+1):=by unfold X;rw [show k+3=2+(k+1) by omega,Nat.pow_add]
  refine ⟨?_,?_⟩
  · simpa only [hX,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm] using hra
  · have he:1000*(10^(k+1)*(100-j))=(1000-10*j)*X k:=by
      have hsub:1000-10*j=10*(100-j):=by omega
      rw [hsub,hX]
      calc
        _=(10*100)*(10^(k+1)*(100-j)):=rfl
        _=_:=by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [he] at hrc
    simpa only [Nat.add_comm] using hrc

theorem pair_cap_bounds (k j : Nat) (hj:Small j) :
    10^(r k-1)≤pairA k j-1 ∧ pairA k j<10^r k ∧
    10^r k≤pairC k j-1 ∧ pairC k j<10^(r k+1) := by
  have hb:=small_bounds hj
  have hx:=X_ge k
  have hP1:10^(r k-1)=10*X k:=by unfold r X;rw [show k+5-1=k+3+1 by omega,Nat.pow_add,Nat.mul_comm]
  have hP2:10^(r k+1)=1000*X k:=by rw [Nat.pow_succ,←H_r,H_split];omega
  rw [←H_r,H_split,hP1,hP2]
  have h11:=Nat.mul_le_mul_right (X k) hb.1
  have h88:=Nat.mul_le_mul_right (X k) hb.2
  unfold pairA pairC
  rw [Nat.mul_assoc]
  omega

theorem pair_local_steps (k m j : Nat) (hm:2≤m) (hj:Small j) :
    step (pairA k j*M (r k))=pairA k (2*j)*M (r k) ∧
    step (pairC k j*M (L k m))=pairC k (2*j)*M (L k m) := by
  have hx:=X_ge k
  have hb:=small_bounds hj
  have hL:r k+1≤L k m:=by
    have h:=Nat.mul_le_mul_right (r k) hm
    change 2*r k≤L k m at h
    have hr:r k≥5:=by unfold r;omega
    omega
  obtain ⟨hal,hah,hcl,hch⟩:=pair_cap_bounds k j hj
  obtain ⟨hpa,hpc⟩:=pair_pred k j hj
  have ha0:0<pairA k j:=by have h:0<10^(r k-1):=Nat.pow_pos (by decide);omega
  have hc0:0<pairC k j:=by have h:0<10^r k:=Nat.pow_pos (by decide);omega
  have hra:=reverse_factor (r k) 0 (pairA k j) (by unfold r;omega) ha0
    (by simpa using hah) hal (by omega)
  rw [Nat.add_zero,hpa,←H_r,H_split] at hra
  have hAphi:pairA k j+(100*X k-((100-j)*X k+j))=pairA k (2*j):=by
    have hh:=congrArg (fun n:Nat=>n*X k) (Nat.sub_add_cancel (show j≤100 by omega))
    simp only [Nat.add_mul] at hh
    unfold pairA
    have he:2*j*X k=j*X k+j*X k:=by rw [Nat.mul_assoc];omega
    rw [he]
    have hjx:=Nat.mul_le_mul_left j (show 1≤X k by omega)
    simp only [Nat.mul_one] at hjx
    omega
  let e:=L k m-(r k+1)
  have he:r k+1+e=L k m:=by unfold e;omega
  have hCpow:10^(r k+1)=1000*X k:=by rw [Nat.pow_succ,←H_r,H_split];omega
  have hcL:pairC k j<10^L k m:=by have h:=Nat.pow_le_pow_right (by decide : 0<10) hL;omega
  have hrc:=reverse_factor (r k+1) e (pairC k j) (by omega) hc0
    (by rwa [he]) (by simpa using hcl) (by omega)
  rw [he,hpc,hCpow] at hrc
  have hCphi:pairC k j+(1000*X k-((1000-10*j)*X k+j))=pairC k (2*j):=by
    have hh:=congrArg (fun n:Nat=>n*X k) (Nat.sub_add_cancel (show 10*j≤1000 by omega))
    simp only [Nat.add_mul] at hh
    unfold pairC
    -- constant subtraction is ordinary Nat arithmetic
    have hmul:(10*(2*j))*X k=(10*j)*X k+(10*j)*X k:=by
      rw [show 10*(2*j)=10*j+10*j by omega]
      rw [Nat.add_mul]
    rw [hmul]
    have hjx:=Nat.mul_le_mul_left (10*j) (show 1≤X k by omega)
    simp only [Nat.mul_one] at hjx
    omega
  constructor
  · unfold step
    rw [Nat.mul_comm (pairA k j) (M (r k))]
    change (10^r k-1)*pairA k j+reverse10 ((10^r k-1)*pairA k j)=_
    -- rewrite the literal multiplication through the named M.
    rw [←H_r]
    change (H k-1)*pairA k j+reverse10 ((H k-1)*pairA k j)=_
    rw [H_split,hra,←Nat.mul_add,hAphi,Nat.mul_comm]
    rw [show M (r k)=100*X k-1 by unfold M;rw [←H_r,H_split]]
  · unfold step
    rw [Nat.mul_comm (pairC k j) (M (L k m))]
    change (10^L k m-1)*pairC k j+reverse10 ((10^L k m-1)*pairC k j)=_
    rw [hrc,←Nat.mul_add,hCphi,Nat.mul_comm]
    rfl

theorem pair_step (k m j : Nat) (hm:2≤m) (hj:Small j) :
    step (pairN k m j)=pairN k m (2*j) := by
  obtain ⟨hal,hah,hcl,hch⟩:=pair_cap_bounds k j hj
  have hL:r k+1≤L k m:=by
    have h:=Nat.mul_le_mul_right (r k) hm
    change 2*r k≤L k m at h
    have hr:r k≥5:=by unfold r;omega
    omega
  have hA:=rep_product_bounds (r k) (r k) (pairA k j) (by unfold r;omega) (by omega) hal hah
  have hC:=rep_product_bounds (r k+1) (L k m) (pairC k j) (by unfold r;omega) hL (by simpa using hcl) hch
  rw [show r k+r k=u k by unfold u;omega] at hA
  rw [show L k m+(r k+1)=w k m by unfold w;omega] at hC
  have hr:=separated_three (u k) (w k m) 0 (pairA k j*M (r k)) (pairC k j*M (L k m))
    (by unfold u r;omega) (by unfold w r;omega) hA.1 hA.2 hC.1 hC.2
  simp only [Nat.add_zero] at hr
  change reverse10 (pairN k m j)=reverse10 (pairA k j*M (r k))*(1+U k m)+reverse10 (pairC k j*M (L k m))*T k at hr
  obtain ⟨ha,hc⟩:=pair_local_steps k m j hm hj
  unfold step at ha hc ⊢
  rw [hr];unfold pairN
  have hh:=congrArg (fun x:Nat=>x*(1+U k m)) ha
  have hg:=congrArg (fun x:Nat=>x*T k) hc
  simp only [Nat.add_mul] at hh hg
  omega

def b (k : Nat) := r k-1
def n0 (k m : Nat) := Rep (r k)*(M (b k)*(1+U k m)+M (L k m)*T k)
def n1 (k m : Nat) := 11*X k*(M (r k)*(1+U k m)+10*M (L k m)*T k)

theorem step_n0 (k m : Nat) (hm:2≤m) : step (n0 k m)=n1 k m := by
  have hrb:r k=b k+1:=by unfold b r;omega
  have hb2:2≤b k:=by unfold b r;omega
  have hr2:2≤r k:=by unfold r;omega
  have hL:r k≤L k m:=by
    have h:=Nat.mul_le_mul_right (r k) hm
    change 2*r k≤L k m at h
    omega
  let A0:=Rep (b k)*M (r k)
  let C0:=Rep (r k)*M (L k m)
  have hswap:Rep (r k)*M (b k)=A0:=by
    unfold A0
    rw [rep_eq,rep_eq]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  obtain ⟨ha1,ha2⟩:=rep_pred_bounds (b k) hb2
  obtain ⟨hc1,hc2⟩:=rep_pred_bounds (r k) hr2
  have hA:=rep_product_bounds (b k) (r k) (Rep (b k)) (by omega) (by omega) ha1 ha2
  have hC:=rep_product_bounds (r k) (L k m) (Rep (r k)) (by omega) hL hc1 hc2
  have hu:r k+b k+1=u k:=by unfold u;omega
  have hw:L k m+r k+1=w k m:=rfl
  have hrev:=separated_three (r k+b k) (L k m+r k) 1 A0 C0 (by omega) (by omega) hA.1 hA.2 hC.1 hC.2
  rw [hu,hw] at hrev
  have hn:n0 k m=A0*(1+U k m)+C0*T k:=by
    unfold n0
    rw [Nat.mul_add,←Nat.mul_assoc,hswap,←Nat.mul_assoc]
  change reverse10 (A0*(1+U k m)+C0*T k)=reverse10 A0*(1+U k m)+reverse10 C0*T k at hrev
  rw [hn]
  unfold step
  rw [hrev]
  have hsa:step A0=11*X k*M (r k):=by
    unfold A0
    rw [rep_step (b k) (r k) hb2 (by omega)]
    congr 2
  have hsc:step C0=110*X k*M (L k m):=by
    unfold C0
    rw [rep_step (r k) (L k m) hr2 hL]
    have hpow:10^(r k-1)=10*X k:=by unfold r X;rw [show k+5-1=k+3+1 by omega,Nat.pow_add,Nat.mul_comm]
    rw [hpow,←Nat.mul_assoc]
  have h1:=congrArg (fun x:Nat=>x*(1+U k m)) hsa
  have h2:=congrArg (fun x:Nat=>x*T k) hsc
  simp only [step,Nat.add_mul] at h1 h2
  have htarget:n1 k m=11*X k*M (r k)*(1+U k m)+110*X k*M (L k m)*T k:=by
    unfold n1
    rw [Nat.mul_add]
    have hh:11*X k*10=110*X k:=by rw [Nat.mul_comm (11*X k) 10,←Nat.mul_assoc]
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,hh]
  rw [htarget]
  omega

theorem cap0_pred (k : Nat) : paddedReverse (r k) (11*X k-1)=100*X k-99 := by
  have hx:=X_ge k
  have hp:0<X k:=by omega
  have h:=reverse_blocks (k+3) 2 (X k-1) 10 (by change X k-1<X k;omega) (by decide)
  have h1:paddedReverse (k+3) (X k-1)=X k-1:=reverse_nines (k+3)
  have h2:paddedReverse 2 10=1:=by decide
  rw [h1,h2] at h
  change paddedReverse (r k) (X k-1+X k*10)=1+100*(X k-1) at h
  rw [show X k-1+X k*10=11*X k-1 by rw [Nat.mul_comm (X k) 10];omega] at h
  have hb:=congrArg (fun n:Nat=>100*n) (Nat.sub_add_cancel (show 1≤X k by omega))
  simp only [Nat.mul_add,Nat.mul_one] at hb
  omega

theorem cap0_step (k j : Nat) (hj:r k≤j) : step (11*X k*M j)=(11*X k+99)*M j := by
  have hx:=X_ge k
  have hp:10^(r k-1)=10*X k:=by unfold r X;rw [show k+5-1=k+3+1 by omega,Nat.pow_add,Nat.mul_comm]
  have hH:=H_split k
  have hhi:11*X k<10^r k:=by rw [←H_r,hH];omega
  let e:=j-r k
  have he:r k+e=j:=by unfold e;omega
  have h:=reverse_factor (r k) e (11*X k) (by unfold r;omega) (by omega)
    (by rw [he];have h:=Nat.pow_le_pow_right (by decide : 0<10) hj;omega)
    (by rw [hp];omega) (by omega)
  rw [he,cap0_pred,←H_r,hH,show 100*X k-(100*X k-99)=99 by omega] at h
  unfold step
  rw [Nat.mul_comm (11*X k) (M j)]
  change M j*(11*X k)+reverse10 ((10^j-1)*(11*X k))=_
  rw [h]
  change M j*(11*X k)+M j*99=_
  rw [←Nat.mul_add,Nat.mul_comm]

theorem step_n1 (k m : Nat) (hm:2≤m) : step (n1 k m)=pairN k m 11 := by
  let A0:=11*X k*M (r k)
  let C0:=11*X k*M (L k m)
  have hx:=X_ge k
  have hL:r k≤L k m:=by
    have hh:=Nat.mul_le_mul_right (r k) hm
    change 2*r k≤L k m at hh
    omega
  have hp:10^(r k-1)=10*X k:=by unfold r X;rw [show k+5-1=k+3+1 by omega,Nat.pow_add,Nat.mul_comm]
  have hH:=H_split k
  have hlo:10^(r k-1)≤11*X k-1:=by rw [hp];omega
  have hhi:11*X k<10^r k:=by rw [←H_r,hH];omega
  have hA:=rep_product_bounds (r k) (r k) (11*X k) (by unfold r;omega) (by omega) hlo hhi
  have hC:=rep_product_bounds (r k) (L k m) (11*X k) (by unfold r;omega) hL hlo hhi
  rw [show r k+r k=u k by unfold u;omega] at hA
  have hrev:=shifted_middle_three (u k) (L k m+r k) A0 C0
    (by unfold u r;omega) (by unfold r;omega) hA.1 hA.2 hC.1 hC.2
  change reverse10 (A0*(1+U k m)+10*C0*T k)=
    reverse10 A0*(1+U k m)+reverse10 C0*T k at hrev
  have hn:n1 k m=A0*(1+U k m)+10*C0*T k:=by
    unfold n1 A0 C0
    rw [Nat.mul_add]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have hsa:=cap0_step k (r k) (by omega)
  have hsc:=cap0_step k (L k m) hL
  change step A0=(11*X k+99)*M (r k) at hsa
  change step C0=(11*X k+99)*M (L k m) at hsc
  unfold step
  rw [hn,hrev]
  unfold step at hsa hsc
  have ha:=congrArg (fun x:Nat=>x*(1+U k m)) hsa
  have hc:=congrArg (fun x:Nat=>x*T k) hsc
  simp only [Nat.add_mul] at ha hc
  unfold pairN pairA pairC
  change _=(11*X k+99)*M (r k)*(1+U k m)+(110*X k+99)*M (L k m)*T k
  have he:10*C0*T k+C0*T k*0=110*X k*M (L k m)*T k:=by unfold C0;simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have he2:10*C0*T k=110*X k*M (L k m)*T k:=by unfold C0;rw [←Nat.mul_assoc 10 (11*X k),←Nat.mul_assoc]
  -- split the unshifted coefficient from the extra factor ten.
  have haux:(110*X k+99)*M (L k m)*T k =
    10*C0*T k+99*M (L k m)*T k:=by rw [Nat.add_mul,Nat.add_mul,←he2]
  rw [haux]
  have houter:A0*(1+U k m)+reverse10 A0*(1+U k m)=(11*X k+99)*M (r k)*(1+U k m):=by rw [←hsa,Nat.add_mul]
  have hrC:reverse10 C0=99*M (L k m):=by
    have hh:C0+reverse10 C0=C0+99*M (L k m):=by rw [hsc,Nat.add_mul]
    omega
  rw [hrC]
  omega

def Whole (k m a c : Nat) := a*M (r k)*(1+U k m)+c*M (L k m)*T k

theorem whole_double (k m a c : Nat) :
    Whole k m (2*a) (2*c)=Whole k m a c+Whole k m a c := by
  unfold Whole
  rw [Nat.mul_assoc 2 a, Nat.mul_assoc 2 (a*M (r k)), Nat.mul_assoc 2 c, Nat.mul_assoc 2 (c*M (L k m))]
  omega

theorem whole_lt (k m a c a' c' : Nat) (_hm:2≤m) (ha:a<a') (hc:c≤c') :
    Whole k m a c<Whole k m a' c' := by
  have hM:0<M (r k):=by
    unfold M
    have h:10≤10^r k:=by simpa using Nat.pow_le_pow_right (by decide : 0<10) (show 1≤r k by unfold r;omega)
    omega
  have hA:=Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ha hM) (show 0<1+U k m by omega)
  have hC:=Nat.mul_le_mul_right (T k) (Nat.mul_le_mul_right (M (L k m)) hc)
  unfold Whole
  omega

theorem safe_of_step_ne (n : Nat) (h:step n≠n+n) : ¬Palindrome n := by
  intro hp
  apply h
  unfold step
  rw [hp]

theorem n0_whole (k m : Nat) : n0 k m=Whole k m (Rep (b k)) (Rep (r k)) := by
  have hs:Rep (r k)*M (b k)=Rep (b k)*M (r k):=by
    rw [rep_eq,rep_eq]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  unfold n0 Whole
  rw [Nat.mul_add,←Nat.mul_assoc,hs,←Nat.mul_assoc]

theorem n1_whole (k m : Nat) : n1 k m=Whole k m (11*X k) (110*X k) := by
  unfold n1 Whole
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc]
  have hh:11*X k*10=110*X k:=by rw [Nat.mul_comm (11*X k) 10,←Nat.mul_assoc]
  rw [hh]

theorem n0_safe (k m : Nat) (hm:2≤m) : ¬Palindrome (n0 k m) := by
  apply safe_of_step_ne
  rw [step_n0 k m hm,n0_whole,n1_whole,←whole_double]
  have h1:=rep_balance (b k)
  have h2:=rep_balance (r k)
  have hpow:10^(b k)=10*X k:=by unfold b r X;rw [show k+5-1=k+3+1 by omega,Nat.pow_add,Nat.mul_comm]
  rw [hpow] at h1
  rw [←H_r,H_split] at h2
  have hx:=X_ge k
  have h:=whole_lt k m (2*Rep (b k)) (2*Rep (r k)) (11*X k) (110*X k) hm (by omega) (by omega)
  omega

theorem n1_safe (k m : Nat) (hm:2≤m) : ¬Palindrome (n1 k m) := by
  apply safe_of_step_ne
  rw [step_n1 k m hm,n1_whole,←whole_double]
  change Whole k m (11*X k+99) (110*X k+99)≠Whole k m (2*(11*X k)) (2*(110*X k))
  have hx:=X_ge k
  exact Nat.ne_of_lt (whole_lt k m _ _ _ _ hm (by omega) (by omega))

theorem pair_safe (k m j : Nat) (hm:2≤m) (hj:Small j) :
    ¬Palindrome (pairN k m j) := by
  apply safe_of_step_ne
  rw [pair_step k m j hm hj]
  change Whole k m (pairA k (2*j)) (pairC k (2*j))≠
    Whole k m (pairA k j) (pairC k j)+Whole k m (pairA k j) (pairC k j)
  rw [←whole_double]
  have hb:=small_bounds hj
  have hx:=X_ge k
  have hmul:=Nat.mul_le_mul_left j (show 1≤X k by omega)
  simp only [Nat.mul_one] at hmul
  have hm2:=Nat.mul_le_mul_left (10*j) (show 1≤X k by omega)
  simp only [Nat.mul_one] at hm2
  have hA:pairA k (2*j)<2*pairA k j:=by
    unfold pairA
    rw [Nat.mul_assoc 2 j (X k)]
    omega
  have hC:pairC k (2*j)≤2*pairC k j:=by
    unfold pairC
    have he:10*(2*j)*X k=2*(10*j*X k):=by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [he]
    omega
  exact Nat.ne_of_lt (whole_lt k m _ _ _ _ hm hA hC)

theorem n6_safe (k m : Nat) (hm:2≤m) : ¬Palindrome (n6 k m) := by
  apply safe_of_step_ne
  rw [step_n6 k m hm]
  change Whole k m (A k) (C k)≠Whole k m (Aa6 k) (Cc6 k)+Whole k m (Aa6 k) (Cc6 k)
  rw [←whole_double]
  have hx:=X_ge k
  have hA:2*Aa6 k<A k:=by unfold Aa6 A;omega
  have hC:2*Cc6 k≤C k:=by unfold Cc6 C;omega
  exact Nat.ne_of_gt (whole_lt k m _ _ _ _ hm hA hC)

theorem pair176_n6 (k m : Nat) : pairN k m 176=n6 k m := by
  unfold pairN n6 pairA pairC Aa6 Cc6
  have hx:=X_ge k
  have hA:176*X k+110-176=176*X k-66:=by omega
  have hC:10*176*X k+110-176=1760*X k-66:=by omega
  rw [hA,hC]

theorem orbit_table (k m : Nat) (hm:2≤m) :
    orbit (n0 k m) 1=n1 k m ∧ orbit (n0 k m) 2=pairN k m 11 ∧
    orbit (n0 k m) 3=pairN k m 22 ∧ orbit (n0 k m) 4=pairN k m 44 ∧
    orbit (n0 k m) 5=pairN k m 88 ∧ orbit (n0 k m) 6=n6 k m ∧
    orbit (n0 k m) 7=n7 k m ∧ orbit (n0 k m) 8=n8 k m := by
  have h1:orbit (n0 k m) 1=n1 k m:=step_n0 k m hm
  have h2:orbit (n0 k m) 2=pairN k m 11:=by
    change step (orbit (n0 k m) 1)=_
    rw [h1,step_n1 k m hm]
  have h3:orbit (n0 k m) 3=pairN k m 22:=by
    change step (orbit (n0 k m) 2)=_
    rw [h2,pair_step k m 11 hm (Or.inl rfl)]
  have h4:orbit (n0 k m) 4=pairN k m 44:=by
    change step (orbit (n0 k m) 3)=_
    rw [h3,pair_step k m 22 hm (Or.inr (Or.inl rfl))]
  have h5:orbit (n0 k m) 5=pairN k m 88:=by
    change step (orbit (n0 k m) 4)=_
    rw [h4,pair_step k m 44 hm (Or.inr (Or.inr (Or.inl rfl)))]
  have h6:orbit (n0 k m) 6=n6 k m:=by
    change step (orbit (n0 k m) 5)=_
    rw [h5,pair_step k m 88 hm (Or.inr (Or.inr (Or.inr rfl)))]
    exact pair176_n6 k m
  have h7:orbit (n0 k m) 7=n7 k m:=by
    change step (orbit (n0 k m) 6)=_
    rw [h6,step_n6 k m hm]
  have h8:orbit (n0 k m) 8=n8 k m:=by
    change step (orbit (n0 k m) 7)=_
    rw [h7,actual_contact k m hm]
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩

theorem full_eight_safe_and_rank (k m : Nat) (hm:2≤m) :
    (∀ i, i≤8 → ¬Palindrome (orbit (n0 k m) i)) ∧
    orbit (n0 k m) 8=n8 k m ∧ M (r k) ∣ orbit (n0 k m) 8 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩:=orbit_table k m hm
  have hc:=genuine_safe_contact k m hm
  refine ⟨?_,h8,?_⟩
  · intro i hi
    have he:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8:=by omega
    rcases he with h|h|h|h|h|h|h|h|h <;> subst i
    · exact n0_safe k m hm
    · rw [h1];exact n1_safe k m hm
    · rw [h2];exact pair_safe k m 11 hm (Or.inl rfl)
    · rw [h3];exact pair_safe k m 22 hm (Or.inr (Or.inl rfl))
    · rw [h4];exact pair_safe k m 44 hm (Or.inr (Or.inr (Or.inl rfl)))
    · rw [h5];exact pair_safe k m 88 hm (Or.inr (Or.inr (Or.inr rfl)))
    · rw [h6];exact n6_safe k m hm
    · rw [h7];exact hc.1
    · rw [h8];exact hc.2.1
  · rw [h8]
    exact Nat.dvd_mul_right _ _

#print axioms overlap_eight
#print axioms local_A_step
#print axioms actual_contact
#print axioms retained_rank_actual
#print axioms genuine_safe_contact
#print axioms orbit_table
#print axioms full_eight_safe_and_rank

end CorrelatedRankRepair


