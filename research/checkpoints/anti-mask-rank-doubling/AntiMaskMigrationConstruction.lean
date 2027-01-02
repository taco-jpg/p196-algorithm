import AntiMaskLaneCounts
import P196.Foundations.SafeComponent

namespace Fusion196.AntiMaskMigrationConstruction
open Lychrel196 DecimalDigits
open Fusion196.AntiMaskAdjacentRank Fusion196.AntiMaskMarkerSmoothing
open Fusion196.AntiMaskMigrationResidue Fusion196.AntiMaskLaneCounts
open Fusion196.SignedBlockOracle (v)
open AntiMaskRankGain (numA)
open Fusion196.MixedTimerCRT (arbitrarily_late_contact)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def rep100 : Nat→Nat
  | 0=>0
  | n+1=>1+100*rep100 n

theorem rep100_balance (n:Nat):99*rep100 n+1=100^n:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    rw [rep100,Nat.pow_succ,←ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

theorem rep100_pos (n:Nat)(hn:0<n):0<rep100 n:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  simp [rep100]
  omega

theorem rep100_mod3 (n:Nat):rep100 n%3=n%3:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [rep100]
    omega

theorem rep100_mod5 (n:Nat)(hn:0<n):rep100 n%5=1:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  rw [rep100]
  omega

private theorem five_pow_mod3 (n:Nat):(5^n:Nat)%3≠0:=by
  induction n with
  | zero=>decide
  | succ n ih=>rw [Nat.pow_succ];omega

private theorem gcd_pow_of_base (a x n:Nat)(h:Nat.gcd a x=1):Nat.gcd (a^n) x=1:=by
  apply Nat.gcd_eq_one_iff.mpr
  intro c hc hcx
  induction n generalizing c with
  | zero =>
    simp only [Nat.pow_zero] at hc
    exact Nat.dvd_one.mp hc
  | succ n ih =>
    rw [Nat.pow_succ] at hc
    obtain ⟨c1,c2,h1,h2,he⟩:=Nat.dvd_mul.mp hc
    have hcx1:c1∣x:=Nat.dvd_trans (by rw [←he];exact Nat.dvd_mul_right _ _) hcx
    have hcx2:c2∣x:=Nat.dvd_trans (by rw [←he];exact Nat.dvd_mul_left _ _) hcx
    have he1:c1=1:=ih c1 h1 hcx1
    have he2:c2=1:=(Nat.gcd_eq_one_iff.mp h) _ h2 hcx2
    rw [he1,he2] at he
    exact he.symm

private theorem gcd_rep_nine (L:Nat)(h:L%3≠0):Nat.gcd L 9=1:=by
  rw [Nat.gcd_comm,Nat.gcd_rec]
  have hh:L%9<9:=Nat.mod_lt _ (by decide)
  have he:L%9%3=L%3:=Nat.mod_mod_of_dvd _ (by decide)
  have cases9:L%9=1∨L%9=2∨L%9=4∨L%9=5∨L%9=7∨L%9=8:=by omega
  rcases cases9 with hc|hc|hc|hc|hc|hc <;> rw [hc] <;> decide

private theorem gcd_five_rep (L:Nat)(h:L%5=1):Nat.gcd 5 (2*L)=1:=by
  rw [Nat.gcd_rec,show (2*L)%5=2 by omega]
  decide

/-- Infinite explicit parameter set, with no search and no prime theorem.
For p=5^(n+1) the radix r=2p supports the two congruences. -/
theorem choose_counts (n:Nat):
    let p:=5^(n+1)
    let r:=2*p
    ∃ A C k:Nat, 0<A ∧ k<C ∧ p*A+2*k=p*C+5 ∧
      Cong (10^r-1) (891*(k:Int)) 990 := by
  let p:=5^(n+1)
  let r:=2*p
  let L:=rep100 p
  have hp:5≤p:=by
    unfold p
    rw [Nat.pow_succ]
    have h:1≤(5:Nat)^n:=Nat.pow_pos (by decide)
    omega
  have hL:0<L:=rep100_pos p (by omega)
  have hM:99*L=10^r-1:=by
    have he:=rep100_balance p
    change 99*L+1=100^p at he
    have hh:100^p=10^r:=by unfold r;rw [Nat.pow_mul,show (10:Nat)^2=100 by decide]
    rw [hh] at he
    omega
  have hL3:L%3≠0:=by
    unfold L
    rw [rep100_mod3]
    exact five_pow_mod3 _
  have hL5:L%5=1:=rep100_mod5 p (by omega)
  have hg1:Nat.gcd L 9=1:=gcd_rep_nine _ hL3
  have hg2:Nat.gcd p (2*L)=1:=gcd_pow_of_base 5 (2*L) (n+1) (gcd_five_rep _ hL5)
  obtain ⟨k0,j0,hk0,hj0,hEq⟩:=arbitrarily_late_contact L 9 hL (by decide) 10 (by rw [hg1];exact ⟨10,by decide⟩) 5
  obtain ⟨u,z,hu,hz,hEq2⟩:=arbitrarily_late_contact p (2*L) (by omega) (by omega)
    (5-2*(k0:Int)) (by rw [hg2];exact ⟨5-2*(k0:Int),by simp⟩) 0
  let k:=k0+L*u
  let A:=k+2
  let C:=A+z
  have hkEq:2*k=p*z+5:=by
    unfold k
    have he:((2*L:Nat):Int)=2*(L:Int):=by simp
    rw [he,Int.mul_assoc] at hEq2
    simp only [Nat.mul_add]
    have hh:((L*u:Nat):Int)=(L:Int)*(u:Int):=Int.natCast_mul _ _
    rw [←hh] at hEq2
    have hh2:((p*z:Nat):Int)=(p:Int)*(z:Int):=Int.natCast_mul _ _
    rw [←hh2] at hEq2
    omega
  refine ⟨A,C,k,by unfold A;omega,by unfold C A;omega,?_,?_⟩
  · change p*A+2*k=p*C+5
    rw [show p*C=p*A+p*z by unfold C;rw [Nat.mul_add]]
    omega
  · have hh:(9:Int)*(k:Int)-(L:Int)*(j0+9*u:Int)=10:=by
      push_cast
      unfold k
      simp only [Int.natCast_add,Int.natCast_mul,Int.mul_add]
      rw [show (9:Int)*((L:Int)*(u:Int))=(L:Int)*(9*(u:Int)) by ac_rfl]
      omega
    unfold Cong
    have hMI:((10^r-1:Nat):Int)=99*(L:Int):=by rw [←hM,Int.natCast_mul];rfl
    rw [hMI]
    refine ⟨(j0+9*u:Int),?_⟩
    have he:=congrArg (fun w:Int=>99*w) hh
    simp only [Int.mul_sub,Int.mul_assoc] at he
    rw [←Int.mul_assoc 99 9 (k:Int)] at he
    change 891*(k:Int)-99*((L:Int)*(j0+9*u:Int))=990 at he
    rw [←Int.mul_assoc 99 (L:Int) (j0+9*u:Int)] at he
    omega


private theorem const_one_even (p:Nat):ipoly (-1) (fun _=>1) (2*p)=0:=by
  have he:ipoly (-1) (fun _=>1) (2*p)=ipoly (-1) (altCount 1 1) (2*p):=by
    apply ipoly_congr
    intro i _
    simp [altCount]
  rw [he,alt_negative]
  simp

private theorem neg_pow_odd (p:Nat)(hp:0<p):(-1:Int)^(2*p-1)=-1:=by
  have hEven:∀ n:Nat,(-1:Int)^(2*n)=1:=by
    intro n
    induction n with
    | zero=>rfl
    | succ n ih =>
      rw [show 2*(n+1)=2*n+2 by omega,Int.pow_succ,Int.pow_succ,ih]
      decide
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:p≠0)
  rw [show 2*(j+1)-1=2*j+1 by omega,Int.pow_succ,hEven]
  decide

theorem old_rank (s d p:Nat)(b:Nat→Nat)(h:Word d b)(hp:0<p)(hm:d+1=2*p)
    (hAlt:Cong (10^s+1) (ipoly (10^s:Int) b (d+1)) 5):
    10^(2*s)-1∣numA s (resultTape d b) d:=by
  let S:=10^s
  let M:=S+1
  have hS:0<S:=Nat.pow_pos (by decide)
  have hP:Cong M (S:Int) (-1):=by
    unfold Cong M
    refine ⟨1,?_⟩
    simp [Int.natCast_add,Int.sub_neg]
  have h1:=base_cong M (S:Int) (-1) (fun _=>1) (d+1) hP
  rw [hm,const_one_even] at h1
  have h2:=cong_pow hP d
  have hodd:d=2*p-1:=by omega
  rw [hodd,neg_pow_odd p hp,←hodd] at h2
  have he:ipoly (S:Int) (resultTape d b) (d+1)=
      4*ipoly (S:Int) (fun _=>1) (d+1)+2*ipoly (S:Int) b (d+1)+10*(S:Int)^d:=by
    have he':ipoly (S:Int) (resultTape d b) (d+1)=ipoly (S:Int) (fun i=>4*1+2*b i+pulse d 10 i) (d+1):=by
      apply ipoly_congr
      intro i hi
      have hb:=h.bit i
      unfold resultTape aff pulse
      rw [if_pos (by omega)]
      by_cases hb0:b i=0
      · simp [hb0]
      · have hb1:b i=1:=by omega
        simp [hb1]
    rw [he',ipoly_add,ipoly_add,ipoly_mul,ipoly_mul,ipoly_pulse,if_pos (by omega)]
    rfl
  have hAlt':Cong M (ipoly (S:Int) b (2*p)) 5:=by
    have hcast:(S:Int)=(10:Int)^s:=by unfold S;exact Int.natCast_pow 10 s
    rw [←hcast] at hAlt
    change Cong M (ipoly (S:Int) b (d+1)) 5 at hAlt
    rw [hm] at hAlt
    exact hAlt
  have heC:Cong M (ipoly (S:Int) (resultTape d b) (d+1)) 0:=by
    rw [he,hm]
    have hh:=cong_add (cong_add (cong_mul_const h1 4) (cong_mul_const hAlt' 2)) (cong_mul_const h2 10)
    simpa using hh
  have heV:ipoly (S:Int) (resultTape d b) (d+1)=(v S (resultTape d b) d:Int):=
    ipoly_v S d _
  rw [heV] at heC
  unfold Cong at heC
  rw [Int.sub_zero] at heC
  obtain ⟨k,hk⟩:=Int.ofNat_dvd.mp heC
  have hfac:(S-1)*M=10^(2*s)-1:=by
    unfold M
    rw [show 2*s=s+s by omega,Nat.pow_add]
    change (S-1)*(S+1)=S*S-1
    rw [Nat.mul_sub_right_distrib,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  refine ⟨11*k,?_⟩
  unfold numA
  change 11*(S-1)*v S (resultTape d b) d=(10^(2*s)-1)*(11*k)
  rw [hk,←hfac]
  ac_rfl

structure ActualMigration (s d:Nat)(b:Nat→Nat) : Prop where
  guard : Word d b
  source_safe : ¬Palindrome (numA s (aff d b 0 1) d)
  before_migration_safe : ¬Palindrome (numA s (resultTape d b) d)
  migrated_safe : ¬Palindrome (99*value (f s d b) (len s d))
  finite_path : orbit (numA s (aff d b 0 1) d) 5=numA s (resultTape d b) d
  same_next : step (numA s (resultTape d b) d)=step (99*value (f s d b) (len s d))
  old_rank : 10^(2*s)-1∣numA s (resultTape d b) d
  new_rank : 11*(10^(s+1)-1)∣99*value (f s d b) (len s d)
  connected : SafeComponent.Connected step Palindrome (numA s (aff d b 0 1) d) (99*value (f s d b) (len s d))
  width_source : 10^((d+1)*s+1)≤numA s (aff d b 0 1) d ∧ numA s (aff d b 0 1) d<10^((d+1)*s+2)
  width_migrated : 10^((d+1)*s+2)≤99*value (f s d b) (len s d) ∧ 99*value (f s d b) (len s d)<10^((d+1)*s+3)

theorem actual_migration_of_word (s d p:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b)(hp:0<p)(hm:d+1=2*p)
    (hRes:Cong (10^(s+1)-1) (99*(v 10 b d:Int)) (15*(10^(d+1):Int)+84))
    (hAlt:Cong (10^s+1) (ipoly (10^s:Int) b (d+1)) 5):
    ActualMigration s d b := by
  obtain ⟨e0,e1,e2,e3,e4,h0,h1,h2,h3,h4,h5⟩:=arbitrary_macro s d b hs h
  let n0:=numA s (aff d b 0 1) d
  let n1:=numA s (aff d b 9 1) d
  let n2:=numA s (aff d b 8 2) d
  let n3:=numA s (aff d b 6 4) d
  let n4:=numA s (aff d b 2 8) d
  let n5:=numA s (resultTape d b) d
  let n6:=99*value (f s d b) (len s d)
  have hsmooth:step n5=step n6:=by
    unfold n5 n6
    rw [←e_original s d b hs h]
    exact smooth_same_next s d b hs h
  have h6:¬Palindrome n6:=smooth_safe s d b hs h
  have corbit:orbit n0 5=n5:=by
    change step (step (step (step (step n0))))=n5
    unfold n0 n5
    rw [e0,e1,e2,e3,e4]
  have c0:SafeComponent.Connected step Palindrome n0 n1:=by
    change step n0=n1 at e0
    rw [←e0];exact SafeComponent.Connected.forward .refl h0
  have c1:SafeComponent.Connected step Palindrome n0 n2:=by
    change step n1=n2 at e1
    rw [←e1];exact SafeComponent.Connected.forward c0 h1
  have c2:SafeComponent.Connected step Palindrome n0 n3:=by
    change step n2=n3 at e2
    rw [←e2];exact SafeComponent.Connected.forward c1 h2
  have c3:SafeComponent.Connected step Palindrome n0 n4:=by
    change step n3=n4 at e3
    rw [←e3];exact SafeComponent.Connected.forward c2 h3
  have c4:SafeComponent.Connected step Palindrome n0 n5:=by
    change step n4=n5 at e4
    rw [←e4];exact SafeComponent.Connected.forward c3 h4
  have c5:SafeComponent.Connected step Palindrome n0 (step n6):=by
    rw [←hsmooth];exact SafeComponent.Connected.forward c4 h5
  exact ⟨h,h0,h5,h6,corbit,hsmooth,old_rank s d p b h hp hm hAlt,
    rank_migrates s d b hs h hRes,SafeComponent.Connected.backward c5 h6,
    small_width s d b 0 1 hs h (by decide) (by decide) (by decide),
    by simpa [len] using smooth_width s d b hs h⟩

/-- Unrestricted finite symbolic word count at every parameter p=5^(n+1).
The old factor 10^(2*s)-1 is acquired by the actual five-clock output;
the migrated same-next source has literal factor 11*(10^(s+1)-1).
This is NOT a recurrence, nor an unbounded component of a single root. -/
theorem exists_actual_adjacent_migration (n:Nat):
    let s:=2*5^(n+1)-1
    ∃ d b, ActualMigration s d b := by
  let p:=5^(n+1)
  let s:=2*p-1
  have hp:5≤p:=by
    unfold p
    rw [Nat.pow_succ]
    have h:1≤(5:Nat)^n:=Nat.pow_pos (by decide)
    omega
  have hs:3≤s:=by unfold s;omega
  have hr:s+1=2*p:=by unfold s;omega
  obtain ⟨A,C,k,hA,hC,hAC,hK⟩:=choose_counts n
  change 0<A at hA
  change p*A+2*k=p*C+5 at hAC
  change Cong (10^(2*p)-1) (891*(k:Int)) 990 at hK
  let q:=A+C
  let d:=q*(2*p)-1
  let b:=word p q A C k
  have hq:0<q:=by unfold q;omega
  have hm:d+1=q*(2*p):=by
    have h:=Nat.mul_pos hq (show 0<2*p by omega)
    unfold d;omega
  have hW:Word d b:=make_word p q A C k (by omega) rfl hA hC
  have hR:=word_residue p q A C k (by omega) rfl hA hC hK
  change Cong (10^(2*p)-1) (99*(v 10 b d:Int)) (15*(10^(q*(2*p)):Int)+84) at hR
  rw [←hm,←hr] at hR
  have hAlt:=word_alt_cong s p q A C k (by omega) rfl hA hC hAC
  change Cong (10^s+1) (ipoly (10^s:Int) b (q*(2*p))) 5 at hAlt
  rw [←hm] at hAlt
  change ∃ d b,ActualMigration s d b
  refine ⟨d,b,actual_migration_of_word s d (q*p) b hs hW (Nat.mul_pos hq (by omega)) ?_ hR hAlt⟩
  rw [hm]
  ac_rfl

#print axioms choose_counts
#print axioms old_rank
#print axioms actual_migration_of_word
#print axioms exists_actual_adjacent_migration
end Fusion196.AntiMaskMigrationConstruction