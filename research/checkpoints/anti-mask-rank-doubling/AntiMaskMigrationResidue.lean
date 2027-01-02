import AntiMaskMarkerSmoothing
import MixedTimerCRT

namespace Fusion196.AntiMaskMigrationResidue
open Lychrel196 DecimalDigits
open Fusion196.AntiMaskAdjacentRank Fusion196.AntiMaskMarkerSmoothing
open Fusion196.SignedBlockOracle (v vr tail vr_reflected)
open AntiMaskRankGain (numA v_add v_mul)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def Cong (M:Nat)(x y:Int):Prop := (M:Int)∣x-y

theorem cong_refl (M:Nat)(x:Int):Cong M x x:=by unfold Cong;simp
theorem cong_symm {M:Nat}{x y:Int}(h:Cong M x y):Cong M y x:=by
  unfold Cong at *
  rw [show y-x=-(x-y) by omega,Int.dvd_neg];exact h
theorem cong_trans {M:Nat}{x y z:Int}(h:Cong M x y)(g:Cong M y z):Cong M x z:=by
  unfold Cong at *
  rw [show x-z=x-y+(y-z) by omega]
  exact Int.dvd_add h g
theorem cong_add {M:Nat}{a b c d:Int}(h:Cong M a b)(g:Cong M c d):Cong M (a+c) (b+d):=by
  unfold Cong at *
  rw [show a+c-(b+d)=a-b+(c-d) by omega]
  exact Int.dvd_add h g
theorem cong_sub {M:Nat}{a b c d:Int}(h:Cong M a b)(g:Cong M c d):Cong M (a-c) (b-d):=by
  unfold Cong at *
  rw [show a-c-(b-d)=a-b-(c-d) by omega]
  exact Int.dvd_sub h g
theorem cong_mul_const {M:Nat}{a b:Int}(h:Cong M a b)(c:Int):Cong M (c*a) (c*b):=by
  obtain ⟨k,hk⟩:=h
  unfold Cong
  refine ⟨c*k,?_⟩
  rw [←Int.mul_sub,hk]
  ac_rfl
theorem cong_mul {M:Nat}{a b c d:Int}(h:Cong M a b)(g:Cong M c d):Cong M (a*c) (b*d):=by
  have h1:=cong_mul_const h c
  rw [Int.mul_comm c a,Int.mul_comm c b] at h1
  exact cong_trans h1 (cong_mul_const g b)
theorem cong_pow {M:Nat}{a b:Int}(h:Cong M a b)(n:Nat):Cong M (a^n) (b^n):=by
  induction n with
  | zero => simp only [Int.pow_zero];exact cong_refl _ _
  | succ n ih => simp only [Int.pow_succ]; exact cong_mul ih h

theorem radix_cong (s:Nat):Cong (10^(s+1)-1) (10*(10^s:Int)) 1:=by
  unfold Cong
  refine ⟨1,?_⟩
  rw [Int.mul_one,Int.ofNat_sub (show 1≤(10:Nat)^(s+1) by exact Nat.pow_pos (by decide)),Int.natCast_pow,Int.pow_succ]
  change 10*(10^s:Int)-1=10^s*10-1
  rw [Int.mul_comm 10 ((10:Int)^s)]

theorem reverse_cong (s d:Nat)(b:Nat→Nat):
    Cong (10^(s+1)-1) ((10^d:Int)*(v (10^s) b d:Int)) (vr 10 b d:Int):=by
  induction d generalizing b with
  | zero =>
    simp [v,vr]
    exact cong_refl _ _
  | succ d ih =>
    simp only [v,vr,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.pow_succ]
    rw [Int.mul_add]
    have h0:Cong (10^(s+1)-1) ((10^d:Int)*10*(b 0:Int)) ((b 0:Int)*((10:Int)^d*10)):=by rw [show (10^d:Int)*10*(b 0:Int)=(b 0:Int)*(10^d*10) by ac_rfl];exact cong_refl _ _
    have h1:Cong (10^(s+1)-1) ((10^d:Int)*10*((10^s:Int)*(v (10^s) (tail b) d:Int))) ((10^d:Int)*(v (10^s) (tail b) d:Int)):=by
      have h:=cong_mul_const (radix_cong s) ((10^d:Int)*(v (10^s) (tail b) d:Int))
      rw [Int.mul_one] at h
      simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h
    exact cong_add h0 (cong_trans h1 (ih (tail b)))

private theorem const_rep_balance (P d:Nat)(hP:0<P):
    (P-1)*v P (fun _=>1) d+1=P^(d+1):=by
  induction d with
  | zero => simp [v];omega
  | succ d ih =>
    change (P-1)*(1+P*v P (fun _=>1) d)+1=P^(d+1+1)
    have he:=congrArg (fun n=>P*n) ih
    simp only [Nat.mul_add,Nat.mul_one] at he
    rw [Nat.mul_add,Nat.mul_one,Nat.pow_succ,
      show (P-1)*(P*v P (fun _=>1) d)=P*((P-1)*v P (fun _=>1) d) by ac_rfl,
      Nat.mul_comm (P^(d+1)) P]
    omega

theorem anti_reverse (d:Nat)(b:Nat→Nat)(h:Word d b):
    (9:Int)*(v 10 b d:Int)+9*(vr 10 b d:Int)+1=10^(d+1):=by
  have he:=Fusion196.SignedBlockOracle.v_congr 10 (fun i=>b i+b (d-i)) (fun _=>1) d
    (fun i hi=>h.anti i hi)
  rw [v_add,←vr_reflected] at he
  have hR:=const_rep_balance 10 d (by decide)
  have heI:=congrArg (fun n:Nat=>(n:Int)) he
  have hRI:=congrArg (fun n:Nat=>(n:Int)) hR
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at heI hRI
  change 9*(v 10 (fun _=>1) d:Int)+1=10^(d+1) at hRI
  omega

theorem rank_migrates (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b)
    (hres:Cong (10^(s+1)-1) (99*(v 10 b d:Int)) (15*(10^(d+1):Int)+84)):
    11*(10^(s+1)-1)∣99*value (f s d b) (len s d):=by
  let M:=10^(s+1)-1
  let S:=10^s
  let E:=value (f s d b) (len s d)
  let B:=v S b d
  let T:=v 10 b d
  let W:=vr 10 b d
  let J: Int:=10^(d+1)
  have hz:=radix_cong s
  have hcast:(S:Int)=(10:Int)^s:=by unfold S;exact Int.natCast_pow 10 s
  rw [←hcast] at hz
  change Cong M (10*(S:Int)) 1 at hz
  have hP:=cong_pow hz (d+1)
  have hQ:=cong_pow hz d
  have mulpow (a c:Int)(n:Nat):(a*c)^n=a^n*c^n:=by
    induction n with
    | zero => simp
    | succ n ih => simp only [Int.pow_succ,ih];ac_rfl
  have onepow (n:Nat):(1:Int)^n=1:=by
    induction n with
    | zero=>rfl
    | succ n ih => rw [Int.pow_succ,ih,Int.mul_one]
  rw [mulpow,onepow] at hP hQ
  change Cong M (J*(S:Int)^(d+1)) 1 at hP
  have hB:=reverse_cong s d b
  change Cong M (10^d*(B:Int)) (W:Int) at hB
  have hB1:=cong_mul_const hB 10
  have hB2:Cong M (J*(B:Int)) (10*(W:Int)):=by
    unfold J
    rw [Int.pow_succ]
    simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using hB1
  have hB3:Cong M (J*(S:Int)*(B:Int)) (W:Int):=by
    have he:=cong_mul hz hB
    rw [Int.one_mul] at he
    unfold J
    rw [Int.pow_succ]
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using he
  have hS:=cong_mul_const hQ 100
  have hS2:Cong M (10*J*(S:Int)^d) 100:=by
    rw [Int.mul_one] at hS
    unfold J
    rw [Int.pow_succ]
    rw [show (10:Int)*(10^d*10)*(S:Int)^d=100*(10^d*(S:Int)^d) by rw [show (100:Int)=10*10 by decide];ac_rfl]
    exact hS
  have hE:=residue_balance s d b hs h
  change 9*E+11*B+10*S^d+4=5*S^(d+1)+11*S*B at hE
  have he:=congrArg (fun n:Nat=>(n:Int)*J) hE
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.add_mul] at he
  change 9*(E:Int)*J+11*(B:Int)*J+10*(S:Int)^d*J+4*J=
    5*(S:Int)^(d+1)*J+11*(S:Int)*(B:Int)*J at he
  have hl:Cong M (9*(E:Int)*J+11*(B:Int)*J+10*(S:Int)^d*J+4*J)
      (9*(E:Int)*J+110*(W:Int)+100+4*J):=by
    have h1:=cong_mul_const hB2 11
    have h2:Cong M (11*(B:Int)*J) (110*(W:Int)):=by
      rw [show (110:Int)=11*10 by decide]
      simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h1
    have h3:Cong M (10*(S:Int)^d*J) 100:=by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using hS2
    exact cong_add (cong_add (cong_add (cong_refl _ _) h2) h3) (cong_refl _ _)
  have hr:Cong M (5*(S:Int)^(d+1)*J+11*(S:Int)*(B:Int)*J) (5+11*(W:Int)):=by
    have h1:=cong_mul_const hP 5
    have h2:=cong_mul_const hB3 11
    rw [Int.mul_one] at h1
    have h3:Cong M (5*(S:Int)^(d+1)*J) 5:=by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h1
    have h4:Cong M (11*(S:Int)*(B:Int)*J) (11*(W:Int)):=by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h2
    exact cong_add h3 h4
  rw [he] at hl
  have hfin:=cong_trans (cong_symm hl) hr
  have hAnti:=anti_reverse d b h
  change 9*(T:Int)+9*(W:Int)+1=J at hAnti
  have hzero:Cong M (9*(E:Int)*J) 0:=by
    unfold Cong at hfin hres ⊢
    change (M:Int)∣99*(T:Int)-(15*J+84) at hres
    have hd:=Int.dvd_add hfin hres
    have heq:(9*(E:Int)*J+110*(W:Int)+100+4*J-(5+11*(W:Int)))+
        (99*(T:Int)-(15*J+84))=9*(E:Int)*J:=by omega
    rw [heq] at hd
    simpa using hd
  have h1:=cong_mul_const hzero ((S:Int)^(d+1))
  have h2:=cong_mul_const hP (9*(E:Int))
  rw [Int.mul_zero] at h1
  rw [Int.mul_one] at h2
  have h3:Cong M (9*(E:Int)*(J*(S:Int)^(d+1))) 0:=by
    simpa only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using h1
  have hf:=cong_trans (cong_symm h2) h3
  unfold Cong at hf
  have hh:(M:Int)∣(9*E:Nat):=by simpa [Int.natCast_mul] using hf
  have hd:M∣9*E:=Int.ofNat_dvd.mp hh
  obtain ⟨k,hk⟩:=hd
  refine ⟨k,?_⟩
  change 99*E=11*M*k
  calc
    _=11*(9*E):=by rw [show 99=11*9 by decide,Nat.mul_assoc]
    _=_:=by rw [hk,Nat.mul_assoc]

#print axioms rank_migrates
end Fusion196.AntiMaskMigrationResidue