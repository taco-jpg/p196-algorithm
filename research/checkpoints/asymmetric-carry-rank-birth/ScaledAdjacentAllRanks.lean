import IndependentGapRankRelay
import MixedPulseCapLaws
import ScaledAdjacentDiagonal

namespace Fusion196.ScaledAdjacentAllRanks
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge Fusion196.MixedPulseReversal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

def P (r:Nat):=10^(r+2)
def H (r g:Nat):=10^(r+4+g)
def M (r g:Nat):=H r g-1

theorem Pge (r:Nat):100≤P r:=
 Nat.pow_le_pow_right (by decide : 0<(10:Nat)) (show 2≤r+2 by omega)
theorem Hge (r g:Nat):100*P r≤H r g:=by
 have h:10^(r+4)≤10^(r+4+g):=Nat.pow_le_pow_right (by decide :0<(10:Nat)) (by omega)
 unfold H P
 rw [show r+4=(r+2)+2 by omega,Nat.pow_add,Nat.mul_comm] at h
 exact h
theorem Mpos (r g:Nat):0<M r g:=by have hp:=Pge r;have hh:=Hge r g;unfold M;omega

theorem phi0 (r:Nat):phi (r+3) (9*P r-9)=9*P r+2:=by
 have hp:=phi_neg 1 2 r 9 9 (by decide) (by decide) (by decide) (by decide)
 rw [show paddedReverse 2 9=90 by decide,show paddedReverse 1 (9-1)=8 by decide] at hp
 change phi (1+(2+r)) (9*10^(2+r)-9)=10^(1+r)*90+2 at hp
 have hpw:10^(2+r)=P r:=by unfold P;rw [Nat.add_comm]
 have hQ:10^(1+r)*90=9*P r:=by
  unfold P
  rw [Nat.pow_add,Nat.pow_add]
  simp only [Nat.reducePow]
  omega
 rw [hpw,hQ,show 1+(2+r)=r+3 by omega] at hp
 exact hp

theorem phi1 (r:Nat):phi (r+4) (18*P r-7)=70*P r+29:=by
 have hp:=phi_neg 2 2 r 18 7 (by decide) (by decide) (by decide) (by decide)
 rw [show paddedReverse 2 7=70 by decide,show paddedReverse 2 (18-1)=71 by decide] at hp
 change phi (2+(2+r)) (18*10^(2+r)-7)=10^(2+r)*70+29 at hp
 rw [show 10^(2+r)=P r by unfold P;rw [Nat.add_comm],show 2+(2+r)=r+4 by omega,Nat.mul_comm (P r) 70] at hp
 exact hp

theorem phiS (r:Nat):phi (r+4) (11*P r)=99:=by
 have hp:=Pge r
 have he:11*P r-1=(P r-1)+P r*10:=by omega
 have hrev:paddedReverse (r+4) (11*P r-1)=100*(P r-1)+1:=by
  rw [he]
  change paddedReverse (r+4) ((P r-1)+10^(r+2)*10)=_
  rw [show r+4=(r+2)+2 by omega,reverse_blocks (r+2) 2 (P r-1) 10 (by change P r-1<P r;omega) (by decide)]
  rw [show paddedReverse (r+2) (P r-1)=P r-1 by unfold P;exact reverse_nines _,show paddedReverse 2 10=1 by decide]
  omega
 unfold phi
 rw [hrev,show 10^(r+4)=100*P r by unfold P;rw [show r+4=(r+2)+2 by omega,Nat.pow_add,Nat.mul_comm]]
 omega

theorem phi_cap (r A:Nat)(hA:A=11∨A=22∨A=44∨A=88):
 phi (r+4) (A*P r+(110-A))=A*P r-A:=by
 have hp:=Pge r
 have hpos:0<110-A:=by omega
 have hAfit:A<10^2:=by omega
 have hBfit:110-A-1<10^2:=by omega
 have hh:=phi_pos_balance 2 2 r A (110-A) hAfit hpos hBfit
 rw [show 2+r=r+2 by omega,show 2+(r+2)=r+4 by omega] at hh
 have he:paddedReverse 2 A=A:=by rcases hA with h|h|h|h<;>subst A<;>decide
 have hB:paddedReverse 2 (110-A-1)=100-A:=by rcases hA with h|h|h|h<;>subst A<;>decide
 rw [he,hB] at hh
 change phi (r+4) (A*P r+(110-A))+P r*(100-A)+A=10^(r+4) at hh
 rw [show 10^(r+4)=100*P r by unfold P;rw [show r+4=(r+2)+2 by omega,Nat.pow_add,Nat.mul_comm]] at hh
 have h:P r*(100-A)+A*P r=100*P r:=by rw [Nat.mul_comm (P r) (100-A),←Nat.add_mul, Nat.sub_add_cancel (by omega)]
 omega

theorem scalar_rev (r g d c v:Nat)
 (hd:0<d)(hde:d≤r+4)(hc:0<c)(hC:c<100*P r)
 (hl:10^(d-1)≤c-1)(hh:c-1<10^d)(hv:phi d c=v):
 reverse10 (M r g*c)=M r g*v:=by
 have hsum:d+(r+4+g-d)=r+4+g:=by omega
 have hH:=Hge r g
 have hr:=Fusion196.IndependentGapRankRelay.reverse_factor d (r+4+g-d) c hd hc (by rw [hsum];change c<H r g;omega) hl hh
 rw [hsum] at hr
 change reverse10 (M r g*c)=M r g*phi d c at hr
 rw [hv] at hr
 exact hr

theorem raw (r g:Nat):
 reverse10 (M r g*(9*P r-9))=M r g*(9*P r+2) ∧
 reverse10 (M r g*(18*P r-7))=M r g*(70*P r+29) ∧
 reverse10 (M r g*(10*P r-1))=M r g*(P r+1) ∧
 reverse10 (M r g*(11*P r))=M r g*99 ∧
 (∀ A:Nat,A=11∨A=22∨A=44∨A=88→reverse10 (M r g*(A*P r+(110-A)))=M r g*(A*P r-A)):=by
 have hp:=Pge r
 have hpow1:10^(r+3)=10*P r:=by simp [P,Nat.pow_succ,Nat.mul_comm]
 have hpow2:10^(r+4)=100*P r:=by unfold P;rw [show r+4=(r+2)+2 by omega,Nat.pow_add,Nat.mul_comm]
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply scalar_rev r g (r+3) (9*P r-9) (9*P r+2)
   all_goals first
    | exact phi0 r
    | change 10^(r+3-1)≤_;rw [show r+3-1=r+2 by omega];change P r≤_;omega
    | rw [hpow1];omega
    | omega
 · apply scalar_rev r g (r+4) (18*P r-7) (70*P r+29)
   all_goals first
    | exact phi1 r
    | change 10^(r+4-1)≤_;rw [show r+4-1=r+3 by omega,hpow1];omega
    | rw [hpow2];omega
    | omega
 · have h:=Fusion196.IndependentGapRankRelay.reverse_Kgap (r+1) (g+1)
   unfold Fusion196.IndependentGapRankRelay.Kgap Fusion196.IndependentGapRankRelay.T Fusion196.IndependentGapRankRelay.H Fusion196.IndependentGapRankRelay.P at h
   rw [show r+1+2+(g+1)=r+4+g by omega,show r+1+2=r+3 by omega,show r+1+1=r+2 by omega] at h
   change reverse10 ((10^(r+4+g)-1)*(10^(r+3)-1))=(10^(r+4+g)-1)*(P r+1) at h
   simpa [M,H,hpow1] using h
 · apply scalar_rev r g (r+4) (11*P r) 99
   all_goals first
    | exact phiS r
    | change 10^(r+4-1)≤_;rw [show r+4-1=r+3 by omega,hpow1];omega
    | rw [hpow2];omega
    | omega
 · intro A hA
   apply scalar_rev r g (r+4) (A*P r+(110-A)) (A*P r-A)
   all_goals first
    | exact phi_cap r A hA
    | rw [show r+4-1=r+3 by omega,hpow1];rcases hA with h|h|h|h<;>subst A<;>omega
    | rw [hpow2];rcases hA with h|h|h|h<;>subst A<;>omega
    | rcases hA with h|h|h|h<;>subst A<;>omega

theorem step_from_rev (r g c v w:Nat)(hr:reverse10 (M r g*c)=M r g*v)(he:c+v=w):
 step (M r g*c)=M r g*w:=by rw [step,hr,←Nat.mul_add,he]
theorem safe_from_rev (r g c v:Nat)(hr:reverse10 (M r g*c)=M r g*v)(hne:c≠v):
 ¬Palindrome (M r g*c):=by
 intro h
 change reverse10 (M r g*c)=M r g*c at h
 rw [hr] at h
 have h0:=Nat.eq_of_mul_eq_mul_left (Mpos r g) h
 exact hne h0.symm

theorem separated_edges (r g:Nat):
 step (M r g*(9*P r-9))=M r g*(18*P r-7) ∧
 step (M r g*(18*P r-7))=M r g*(88*P r+22) ∧
 step (M r g*(10*P r-1))=M r g*(11*P r) ∧
 step (M r g*(11*P r))=M r g*(11*P r+99) ∧
 step (M r g*(11*P r+99))=M r g*(22*P r+88) ∧
 step (M r g*(22*P r+88))=M r g*(44*P r+66) ∧
 step (M r g*(44*P r+66))=M r g*(88*P r+22):=by
 rcases raw r g with ⟨h0,h1,h2,hS,hc⟩
 have hp:=Pge r
 exact ⟨step_from_rev _ _ _ _ _ h0 (by omega),
  step_from_rev _ _ _ _ _ h1 (by omega),
  step_from_rev _ _ _ _ _ h2 (by omega),
  step_from_rev _ _ _ _ _ hS (by omega),
  step_from_rev _ _ _ _ _ (hc 11 (Or.inl rfl)) (by omega),
  step_from_rev _ _ _ _ _ (hc 22 (Or.inr (Or.inl rfl))) (by omega),
  step_from_rev _ _ _ _ _ (hc 44 (Or.inr (Or.inr (Or.inl rfl)))) (by omega)⟩

theorem separated_safe (r g:Nat):
 ¬Palindrome (M r g*(9*P r-9)) ∧
 ¬Palindrome (M r g*(18*P r-7)) ∧
 ¬Palindrome (M r g*(10*P r-1)) ∧
 ¬Palindrome (M r g*(11*P r)) ∧
 ¬Palindrome (M r g*(11*P r+99)) ∧
 ¬Palindrome (M r g*(22*P r+88)) ∧
 ¬Palindrome (M r g*(44*P r+66)) ∧
 ¬Palindrome (M r g*(88*P r+22)):=by
 rcases raw r g with ⟨h0,h1,h2,hS,hc⟩
 have hp:=Pge r
 exact ⟨safe_from_rev _ _ _ _ h0 (by omega),
  safe_from_rev _ _ _ _ h1 (by omega),
  safe_from_rev _ _ _ _ h2 (by omega),
  safe_from_rev _ _ _ _ hS (by omega),
  safe_from_rev _ _ _ _ (hc 11 (Or.inl rfl)) (by omega),
  safe_from_rev _ _ _ _ (hc 22 (Or.inr (Or.inl rfl))) (by omega),
  safe_from_rev _ _ _ _ (hc 44 (Or.inr (Or.inr (Or.inl rfl)))) (by omega),
  safe_from_rev _ _ _ _ (hc 88 (Or.inr (Or.inr (Or.inr rfl)))) (by omega)⟩

def L (a b:Nat):Nat:=9*((10^a-1)*(10^b-1))
def R (a b:Nat):Nat:=(10^a-1)*(10^(b+1)-1)

theorem left_eq (r g:Nat):L (r+4+g) (r+2)=M r g*(9*P r-9):=by
 unfold L M H P
 have hp:1≤10^(r+2):=Nat.pow_pos (by decide)
 have h:9*(10^(r+2)-1)=9*10^(r+2)-9:=by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
 rw [←h]
 ac_rfl

theorem right_eq (r g:Nat):R (r+4+g) (r+2)=M r g*(10*P r-1):=by
 unfold R M H P
 rw [Nat.pow_succ,Nat.mul_comm (10^(r+2)) 10]

theorem allrank_common (a b:Nat)(hb:2≤b)(ha:b+1≤a):
 step (step (L a b))=step (step (step (step (step (R a b))))):=by
 by_cases he:a=b+1
 · subst a
   have h:=Fusion196.ScaledAdjacentDiagonal.general_common b hb
   unfold L R Fusion196.ScaledAdjacentDiagonal.A Fusion196.ScaledAdjacentDiagonal.D at *
   rw [Nat.mul_comm (10^(b+1)-1) (10^b-1)]
   exact h
 · let r:=b-2
   let g:=a-(b+2)
   have h1:b=r+2:=by unfold r;omega
   have h2:a=r+4+g:=by unfold r g;omega
   rw [h2,h1,left_eq,right_eq]
   rcases separated_edges r g with ⟨s0,s1,s2,s3,s4,s5,s6⟩
   rw [s0,s1,s2,s3,s4,s5,s6]

theorem allrank_safe (a b:Nat)(hb:2≤b)(ha:b+1≤a):
 ¬Palindrome (L a b) ∧ ¬Palindrome (step (L a b)) ∧ ¬Palindrome (step (step (L a b))) ∧
 ¬Palindrome (R a b) ∧ ¬Palindrome (step (R a b)) ∧ ¬Palindrome (step (step (R a b))) ∧
 ¬Palindrome (step (step (step (R a b)))) ∧ ¬Palindrome (step (step (step (step (R a b))))) ∧
 ¬Palindrome (step (step (step (step (step (R a b)))))):=by
 by_cases he:a=b+1
 · subst a
   have h:=Fusion196.ScaledAdjacentDiagonal.general_safe b hb
   unfold L R Fusion196.ScaledAdjacentDiagonal.A Fusion196.ScaledAdjacentDiagonal.D at *
   rw [Nat.mul_comm (10^(b+1)-1) (10^b-1)]
   exact h
 · let r:=b-2
   let g:=a-(b+2)
   have h1:b=r+2:=by unfold r;omega
   have h2:a=r+4+g:=by unfold r g;omega
   rw [h2,h1,left_eq,right_eq]
   rcases separated_edges r g with ⟨s0,s1,s2,s3,s4,s5,s6⟩
   rcases separated_safe r g with ⟨t0,t1,t2,t3,t4,t5,t6,t7⟩
   rw [s0,s1,s2,s3,s4,s5,s6]
   exact ⟨t0,t1,t7,t2,t3,t4,t5,t6,t7⟩

#print axioms raw
#print axioms separated_edges
#print axioms separated_safe
#print axioms allrank_common
#print axioms allrank_safe
end Fusion196.ScaledAdjacentAllRanks
