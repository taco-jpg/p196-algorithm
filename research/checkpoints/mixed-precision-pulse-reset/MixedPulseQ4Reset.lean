import MixedPulseReblock
import MixedPulseCapLaws

namespace Fusion196.MixedPulseQ4Reset
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge Fusion196.MixedPulseReversal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

def S (r:Nat) := r+6
def H (r g:Nat) := r+g+11
def U (r:Nat) := 10^(r+5)
def X (r:Nat) := 10^(r+6)

theorem Uge (r:Nat):100000≤U r:=Nat.pow_le_pow_right (by decide :0<(10:Nat)) (show 5≤r+5 by omega)
theorem X_eq (r:Nat):X r=10*U r:=by simp [X,U,Nat.pow_succ,Nat.mul_comm]

theorem phi_pure (a b p:Nat) (hp:0<p) (hfit:p-1<10^a) :
 phi (a+b) (p*10^b)=10^a-paddedReverse a (p-1) := by
 have hpos:0<10^b:=Nat.pow_pos (by decide)
 have he:p*10^b-1=(10^b-1)+10^b*(p-1):=by
   have hlin:=congrArg (fun n:Nat=>n*10^b) (Nat.sub_add_cancel (show 1≤p by omega))
   simp only [Nat.add_mul,Nat.one_mul] at hlin
   rw [Nat.mul_comm (10^b) (p-1)]
   omega
 unfold phi
 rw [he, Nat.add_comm a b,reverse_blocks b a (10^b-1) (p-1) (by omega) hfit,
     reverse_nines,Nat.pow_add]
 have hlin:10^a*(10^b-1)+10^a=10^b*10^a:=by
   calc _=10^a*(10^b-1+1):=by rw [Nat.mul_add,Nat.mul_one]
        _=_:=by rw [Nat.sub_add_cancel (show 1≤10^b by omega),Nat.mul_comm]
 have hh:=paddedReverse_lt a (p-1)
 omega

theorem phiA0 (r:Nat):phi (r+6) (1*10^(r+6)-1)=U r+1:=by
 have h:=phi_neg 0 1 (r+5) 1 1 (by decide) (by decide) (by decide) (by decide)
 have hr:paddedReverse 1 (1)=1:=by decide +kernel
 have hz:paddedReverse 0 (1-1)=0:=by decide +kernel
 rw [hr,hz] at h
 rw [show 0+(1+(r+5))=r+6 by omega] at h
 try rw [show 1+(r+5)=r+6 by omega] at h
 try rw [show 0+(r+5)=r+5 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiB0 (r:Nat):phi (r+7) (4*10^(r+6)-4)=4*X r+7:=by
 have h:=phi_neg 1 1 (r+5) 4 4 (by decide) (by decide) (by decide) (by decide)
 have hr:paddedReverse 1 (4)=4:=by decide +kernel
 have hz:paddedReverse 1 (4-1)=3:=by decide +kernel
 rw [hr,hz] at h
 rw [show 1+(1+(r+5))=r+7 by omega] at h
 try rw [show 1+(r+5)=r+6 by omega] at h
 try rw [show 1+(r+5)=r+6 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiB1 (r:Nat):phi (r+8) (44*10^(r+6)-33)=33*X r+66:=by
 have h:=phi_neg 2 2 (r+4) 44 33 (by decide) (by decide) (by decide) (by decide)
 have hr:paddedReverse 2 (33)=33:=by decide +kernel
 have hz:paddedReverse 2 (44-1)=34:=by decide +kernel
 rw [hr,hz] at h
 rw [show 2+(2+(r+4))=r+8 by omega] at h
 try rw [show 2+(r+4)=r+6 by omega] at h
 try rw [show 2+(r+4)=r+6 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiA2 (r:Nat):phi (r+7) (11*10^(r+5)+99)=11*U r-11:=by
 have h:=phi_pos_balance 2 2 (r+3) 11 99 (by decide) (by decide) (by decide)
 have hr:paddedReverse 2 (99-1)=89:=by decide +kernel
 have hz:paddedReverse 2 (11)=11:=by decide +kernel
 rw [hr,hz] at h
 rw [show 2+(2+(r+3))=r+7 by omega] at h
 try rw [show 2+(r+3)=r+5 by omega] at h
 try rw [show 2+(r+3)=r+5 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiB2 (r:Nat):phi (r+9) (374*10^(r+6)+627)=374*X r-473:=by
 have h:=phi_pos_balance 3 3 (r+3) 374 627 (by decide) (by decide) (by decide)
 have hr:paddedReverse 3 (627-1)=626:=by decide +kernel
 have hz:paddedReverse 3 (374)=473:=by decide +kernel
 rw [hr,hz] at h
 rw [show 3+(3+(r+3))=r+9 by omega] at h
 try rw [show 3+(r+3)=r+6 by omega] at h
 try rw [show 3+(r+3)=r+6 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiA3 (r:Nat):phi (r+7) (22*10^(r+5)+88)=22*U r-22:=by
 have h:=phi_pos_balance 2 2 (r+3) 22 88 (by decide) (by decide) (by decide)
 have hr:paddedReverse 2 (88-1)=78:=by decide +kernel
 have hz:paddedReverse 2 (22)=22:=by decide +kernel
 rw [hr,hz] at h
 rw [show 2+(2+(r+3))=r+7 by omega] at h
 try rw [show 2+(r+3)=r+5 by omega] at h
 try rw [show 2+(r+3)=r+5 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiB3 (r:Nat):phi (r+9) (748*10^(r+6)+154)=649*X r-847:=by
 have h:=phi_pos_balance 3 3 (r+3) 748 154 (by decide) (by decide) (by decide)
 have hr:paddedReverse 3 (154-1)=351:=by decide +kernel
 have hz:paddedReverse 3 (748)=847:=by decide +kernel
 rw [hr,hz] at h
 rw [show 3+(3+(r+3))=r+9 by omega] at h
 try rw [show 3+(r+3)=r+6 by omega] at h
 try rw [show 3+(r+3)=r+6 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiA4 (r:Nat):phi (r+7) (44*10^(r+5)+66)=44*U r-44:=by
 have h:=phi_pos_balance 2 2 (r+3) 44 66 (by decide) (by decide) (by decide)
 have hr:paddedReverse 2 (66-1)=56:=by decide +kernel
 have hz:paddedReverse 2 (44)=44:=by decide +kernel
 rw [hr,hz] at h
 rw [show 2+(2+(r+3))=r+7 by omega] at h
 try rw [show 2+(r+3)=r+5 by omega] at h
 try rw [show 2+(r+3)=r+5 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiB4 (r:Nat):phi (r+10) (1397*10^(r+6)-693)=3960*X r+3069:=by
 have h:=phi_neg 4 3 (r+3) 1397 693 (by decide) (by decide) (by decide) (by decide)
 have hr:paddedReverse 3 (693)=396:=by decide +kernel
 have hz:paddedReverse 4 (1397-1)=6931:=by decide +kernel
 rw [hr,hz] at h
 rw [show 4+(3+(r+3))=r+10 by omega] at h
 try rw [show 3+(r+3)=r+6 by omega] at h
 try rw [show 4+(r+3)=r+7 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiA5 (r:Nat):phi (r+7) (88*10^(r+5)+22)=88*U r-88:=by
 have h:=phi_pos_balance 2 2 (r+3) 88 22 (by decide) (by decide) (by decide)
 have hr:paddedReverse 2 (22-1)=12:=by decide +kernel
 have hz:paddedReverse 2 (88)=88:=by decide +kernel
 rw [hr,hz] at h
 rw [show 2+(2+(r+3))=r+7 by omega] at h
 try rw [show 2+(r+3)=r+5 by omega] at h
 try rw [show 2+(r+3)=r+5 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiB5 (r:Nat):phi (r+11) (17930*10^(r+6)-3861)=16830*X r+7029:=by
 have h:=phi_neg 5 4 (r+2) 17930 3861 (by decide) (by decide) (by decide) (by decide)
 have hr:paddedReverse 4 (3861)=1683:=by decide +kernel
 have hz:paddedReverse 5 (17930-1)=92971:=by decide +kernel
 rw [hr,hz] at h
 rw [show 5+(4+(r+2))=r+11 by omega] at h
 try rw [show 4+(r+2)=r+6 by omega] at h
 try rw [show 5+(r+2)=r+7 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiA6 (r:Nat):phi (r+8) (176*10^(r+5)-66)=660*U r+429:=by
 have h:=phi_neg 3 2 (r+3) 176 66 (by decide) (by decide) (by decide) (by decide)
 have hr:paddedReverse 2 (66)=66:=by decide +kernel
 have hz:paddedReverse 3 (176-1)=571:=by decide +kernel
 rw [hr,hz] at h
 rw [show 3+(2+(r+3))=r+8 by omega] at h
 try rw [show 2+(r+3)=r+5 by omega] at h
 try rw [show 3+(r+3)=r+6 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiB6 (r:Nat):phi (r+11) (34760*10^(r+6)+3168)=23870*X r-6743:=by
 have h:=phi_pos_balance 5 4 (r+2) 34760 3168 (by decide) (by decide) (by decide)
 have hr:paddedReverse 4 (3168-1)=7613:=by decide +kernel
 have hz:paddedReverse 5 (34760)=6743:=by decide +kernel
 rw [hr,hz] at h
 rw [show 5+(4+(r+2))=r+11 by omega] at h
 try rw [show 4+(r+2)=r+6 by omega] at h
 try rw [show 5+(r+2)=r+7 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiA7 (r:Nat):phi (r+8) (836*10^(r+5)+363)=737*U r-638:=by
 have h:=phi_pos_balance 3 3 (r+2) 836 363 (by decide) (by decide) (by decide)
 have hr:paddedReverse 3 (363-1)=263:=by decide +kernel
 have hz:paddedReverse 3 (836)=638:=by decide +kernel
 rw [hr,hz] at h
 rw [show 3+(3+(r+2))=r+8 by omega] at h
 try rw [show 3+(r+2)=r+5 by omega] at h
 try rw [show 3+(r+2)=r+5 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiAR (r:Nat):phi (r+8) (173*10^(r+5)+734)=663*U r-371:=by
 have h:=phi_pos_balance 3 3 (r+2) 173 734 (by decide) (by decide) (by decide)
 have hr:paddedReverse 3 (734-1)=337:=by decide +kernel
 have hz:paddedReverse 3 (173)=371:=by decide +kernel
 rw [hr,hz] at h
 rw [show 3+(3+(r+2))=r+8 by omega] at h
 try rw [show 3+(r+2)=r+5 by omega] at h
 try rw [show 3+(r+2)=r+5 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiBR (r:Nat):phi (r+11) (3460*10^(r+6)+38)=27000*X r-6430:=by
 have h:=phi_pos_balance 5 2 (r+4) 3460 38 (by decide) (by decide) (by decide)
 have hr:paddedReverse 2 (38-1)=73:=by decide +kernel
 have hz:paddedReverse 5 (3460)=6430:=by decide +kernel
 rw [hr,hz] at h
 rw [show 5+(2+(r+4))=r+11 by omega] at h
 try rw [show 2+(r+4)=r+6 by omega] at h
 try rw [show 5+(r+4)=r+9 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiBsmall (r:Nat):phi (r+9) (66*10^(r+6)+814)=682*X r-660:=by
 have h:=phi_pos_balance 3 3 (r+3) 66 814 (by decide) (by decide) (by decide)
 have hr:paddedReverse 3 (814-1)=318:=by decide +kernel
 have hz:paddedReverse 3 (66)=660:=by decide +kernel
 rw [hr,hz] at h
 rw [show 3+(3+(r+3))=r+9 by omega] at h
 try rw [show 3+(r+3)=r+6 by omega] at h
 try rw [show 3+(r+3)=r+6 by omega] at h
 simp only [U,X]
 simp only [Nat.pow_add,Nat.reducePow] at h ⊢
 have hp:1≤10^r:=Nat.pow_pos (by decide)
 omega

theorem phiA1 (r:Nat):phi (r+7) (11*U r)=99:=by
 have h:=phi_pure 2 (r+5) 11 (by decide) (by decide)
 have hz:paddedReverse 2 10=1:=by decide +kernel
 rw [hz] at h
 unfold U
 simpa [show 2+(r+5)=r+7 by omega] using h

theorem phiA2pure (r:Nat):phi (r+7) (22*U r)=88:=by
 have h:=phi_pure 2 (r+5) 22 (by decide) (by decide)
 have hz:paddedReverse 2 21=12:=by decide +kernel
 rw [hz] at h
 unfold U
 simpa [show 2+(r+5)=r+7 by omega] using h


def ww (r g t d A B:Nat) : List Block :=
 word (H r g-t) (2*H r g) (H r g+t) (S r+d) A B

theorem lower_gap (r g t:Nat) (ht:t≤2) :
 1000*X r≤10^(H r g-t) := by
 have he: S r+3≤H r g-t:=by unfold S H;omega
 have hp:=Nat.pow_le_pow_right (by decide :0<(10:Nat)) he
 rw [show 10^(S r+3)=1000*X r by unfold S X;rw [Nat.pow_add,Nat.mul_comm]] at hp
 exact hp

theorem upper_gap (r g t:Nat) :
 10^(t+5)*X r≤10^(H r g+t) := by
 have he:S r+(t+5)≤H r g+t:=by unfold S H;omega
 have hp:=Nat.pow_le_pow_right (by decide :0<(10:Nat)) he
 rw [show 10^(S r+(t+5))=10^(t+5)*X r by unfold S X;rw [Nat.pow_add,Nat.mul_comm]] at hp
 exact hp

theorem middle_gap (r g:Nat) : 1000000*X r≤10^(2*H r g) := by
 have he:S r+6≤2*H r g:=by unfold S H;omega
 have hp:=Nat.pow_le_pow_right (by decide :0<(10:Nat)) he
 rw [show 10^(S r+6)=1000000*X r by unfold S X;rw [Nat.pow_add,Nat.mul_comm]] at hp
 exact hp

theorem right (r g t d c j d' A B A' B':Nat)
 (ht:t≤2) (hd:d≤2) (_hc:c≤6) (hrel:c+j=d+2*t)
 (hA:0<A) (hB:0<B)
 (hAmax:A≤100*X r) (hA'max:A'≤100*X r)
 (hBmax:B≤10^(t+5)*X r) (hB'max:B'≤10^(t+5)*X r)
 (hTop:10^(S r+d-1)≤A-1) (hfit:A-1<10^(S r+d)) (hBfit:B-1<10^(S r+c))
 (hAp:A'=A+phi (S r+d) A)
 (hBp:B'=B+10^j*phi (S r+c) B) :
 step (num (ww r g t d A B))=num (ww r g t d' A' B') := by
 have hu:=lower_gap r g t ht;have hw:=upper_gap r g t
 have hda:S r+d≤H r g-t:=by unfold S H;omega
 have hcw:S r+c≤H r g+t:=by
   have hh:c≤d+2*t:=by omega
   unfold S H;omega
 have hcv:S r+c≤2*H r g:=by unfold S H;omega
 have hpos:0<S r+d:=by unfold S;omega
 have hk:10^(S r+d)*10^(H r g+t-(S r+c))=10^j*10^(H r g-t):=by
   rw [←Nat.pow_add,←Nat.pow_add]
   congr 1
   omega
 unfold ww
 rw [hAp,hBp]
 apply forward_word_right (H r g-t) (2*H r g) (H r g+t) (S r+d) (S r+c) A B (10^j) (S r+d') hA hB
 · omega
 · omega
 · exact hda
 · exact hcw
 · exact hcv
 · exact hpos
 · exact hTop
 · exact hfit
 · exact hBfit
 · exact hk
 · rw [←hAp];omega
 · rw [←hBp];omega

theorem left (r g t d c d' A B A' B':Nat)
 (ht:t+1≤2) (hd:d≤2) (hc:c≤6) (hrel:c=d+2*t+1)
 (hA:0<A) (hB:0<B)
 (hAmax:A≤100*X r) (hA'max:A'≤100*X r)
 (hBmax:B≤10^(t+5)*X r) (hB'max:B'≤10^(t+1+5)*X r)
 (hTop:10^(S r+d-1)≤A-1) (hfit:A-1<10^(S r+d)) (hBfit:B-1<10^(S r+c))
 (hAp:A'=A+phi (S r+d) A)
 (hBp:B'=10*B+phi (S r+c) B) :
 step (num (ww r g t d A B))=num (ww r g (t+1) d' A' B') := by
 have hu:=lower_gap r g t (by omega);have hu':=lower_gap r g (t+1) ht
 have hw:=upper_gap r g t;have hw':=upper_gap r g (t+1)
 have hda:S r+d≤H r g-t:=by unfold S H;omega
 have hcw:S r+c≤H r g+t:=by unfold S H;omega
 have hcv:S r+c≤2*H r g:=by unfold S H;omega
 have hpos:0<S r+d:=by unfold S;omega
 have hk:10^(H r g-t)=10*(10^(S r+d)*10^(H r g+t-(S r+c))):=by
   rw [←Nat.pow_add, show (10:Nat)=10^1 by rfl,←Nat.pow_add]
   congr 1
   omega
 have huEq:10^(H r g-(t+1))=10^(S r+d)*10^(H r g+t-(S r+c)):=by
   rw [←Nat.pow_add]
   congr 1
   omega
 have hwEq:H r g-(t+1)+(H r g+(t+1))=H r g-t+(H r g+t):=by unfold H;omega
 unfold ww
 rw [hAp,hBp]
 apply forward_word_left (H r g-t) (2*H r g) (H r g+t) (S r+d) (S r+c) A B 10 (H r g-(t+1)) (H r g+(t+1)) (S r+d') hA hB
 · omega
 · omega
 · exact hda
 · exact hcw
 · exact hcv
 · exact hpos
 · exact hTop
 · exact hfit
 · exact hBfit
 · exact hk
 · exact huEq
 · exact hwEq
 · rw [←hAp];omega
 · rw [←hBp];omega

theorem word_full_safe (r g t d c A B:Nat)
 (ht:t≤2) (hd:d≤2) (hc:c≤6) (hcw:S r+c≤H r g+t)
 (hA:0<A) (hB:0<B)
 (hAmax:A≤100*X r) (hBmax:B≤10^(t+5)*X r)
 (hTop:10^(S r+d-1)≤A-1) (hfit:A-1<10^(S r+d)) (hBfit:B-1<10^(S r+c))
 (hgap:A+2≤phi (S r+d) A ∨ phi (S r+d) A+2≤A) :
 Full (ww r g t d A B) ∧ reverse10 (num (ww r g t d A B))≠num (ww r g t d A B) := by
 have hu:=lower_gap r g t ht;have hw:=upper_gap r g t;have hv:=middle_gap r g
 have hda:S r+d≤H r g-t:=by unfold S H;omega
 have hcv:S r+c≤2*H r g:=by unfold S H;omega
 have hpos:0<S r+d:=by unfold S;omega
 have hAhd:A≤10^(H r g-t):=by omega
 have hBhw:B≤10^(H r g+t):=by omega
 have hBvh:B-1<10^(2*H r g):=Nat.lt_of_lt_of_le hBfit
   (Nat.pow_le_pow_right (by decide) hcv)
 refine ⟨(fullword _ _ _ _ _ _ hA hB hAhd hBhw hBvh hpos hTop hfit).2,?_⟩
 exact nonpal_gap _ _ _ _ _ _ _ hA hB hAhd hBhw hda hcw hcv hpos hTop hfit hBfit hgap


theorem powX (r k:Nat):10^(S r+k)=10^k*X r:=by
 unfold S X
 rw [Nat.pow_add,Nat.mul_comm]

theorem pow0 (r:Nat):10^(S r)=X r:=rfl

theorem top0 (r:Nat):10^(S r-1)=U r:=rfl
theorem top1 (r:Nat):10^(S r+1-1)=X r:=rfl
theorem top2 (r:Nat):10^(S r+2-1)=10*X r:=by
 rw [show S r+2-1=S r+1 by omega,powX]

def w0 (r g:Nat):List Block := ww r g 0 0 (X r-1) (4*X r-4)

def w1 (r g:Nat):List Block := ww r g 1 1 (11*U r) (44*X r-33)

def w2 (r g:Nat):List Block := ww r g 1 1 (11*U r+99) (374*X r+627)

def w3 (r g:Nat):List Block := ww r g 1 1 (22*U r+88) (748*X r+154)

def w4 (r g:Nat):List Block := ww r g 1 1 (44*U r+66) (1397*X r-693)

def w5 (r g:Nat):List Block := ww r g 2 1 (88*U r+22) (17930*X r-3861)

def w6 (r g:Nat):List Block := ww r g 2 2 (176*U r-66) (34760*X r+3168)

def w7 (r g:Nat):List Block := ww r g 2 2 (836*U r+363) (273460*X r-64262)

def wR (r g:Nat):List Block := ww r g 2 2 (173*U r+734) (3460*X r+38)

def wS (r g:Nat):List Block := ww r g 1 1 (22*U r) (66*X r+814)

theorem step0_1 (r g:Nat):step (num (w0 r g))=num (w1 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+0) (X r-1)=U r+1:=by simpa [S,U,X] using phiA0 r
 have hpb:phi (S r+1) (4*X r-4)=4*X r+7:=by simpa [S,U,X] using phiB0 r
 unfold w0 w1
 apply left r g 0 0 1 1 (X r-1) (4*X r-4) (11*U r) (44*X r-33)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa,hpb] ; omega)
  | decide

theorem step1_2 (r g:Nat):step (num (w1 r g))=num (w2 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (11*U r)=99:=by simpa [S,U,X] using phiA1 r
 have hpb:phi (S r+2) (44*X r-33)=33*X r+66:=by simpa [S,U,X] using phiB1 r
 unfold w1 w2
 apply right r g 1 1 2 1 1 (11*U r) (44*X r-33) (11*U r+99) (374*X r+627)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa,hpb] ; omega)
  | decide

theorem step2_3 (r g:Nat):step (num (w2 r g))=num (w3 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (11*U r+99)=11*U r-11:=by simpa [S,U,X] using phiA2 r
 have hpb:phi (S r+3) (374*X r+627)=374*X r-473:=by simpa [S,U,X] using phiB2 r
 unfold w2 w3
 apply right r g 1 1 3 0 1 (11*U r+99) (374*X r+627) (22*U r+88) (748*X r+154)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa,hpb] ; omega)
  | decide

theorem step3_4 (r g:Nat):step (num (w3 r g))=num (w4 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (22*U r+88)=22*U r-22:=by simpa [S,U,X] using phiA3 r
 have hpb:phi (S r+3) (748*X r+154)=649*X r-847:=by simpa [S,U,X] using phiB3 r
 unfold w3 w4
 apply right r g 1 1 3 0 1 (22*U r+88) (748*X r+154) (44*U r+66) (1397*X r-693)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa,hpb] ; omega)
  | decide

theorem step4_5 (r g:Nat):step (num (w4 r g))=num (w5 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (44*U r+66)=44*U r-44:=by simpa [S,U,X] using phiA4 r
 have hpb:phi (S r+4) (1397*X r-693)=3960*X r+3069:=by simpa [S,U,X] using phiB4 r
 unfold w4 w5
 apply left r g 1 1 4 1 (44*U r+66) (1397*X r-693) (88*U r+22) (17930*X r-3861)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa,hpb] ; omega)
  | decide

theorem step5_6 (r g:Nat):step (num (w5 r g))=num (w6 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (88*U r+22)=88*U r-88:=by simpa [S,U,X] using phiA5 r
 have hpb:phi (S r+5) (17930*X r-3861)=16830*X r+7029:=by simpa [S,U,X] using phiB5 r
 unfold w5 w6
 apply right r g 2 1 5 0 2 (88*U r+22) (17930*X r-3861) (176*U r-66) (34760*X r+3168)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa,hpb] ; omega)
  | decide

theorem step6_7 (r g:Nat):step (num (w6 r g))=num (w7 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+2) (176*U r-66)=660*U r+429:=by simpa [S,U,X] using phiA6 r
 have hpb:phi (S r+5) (34760*X r+3168)=23870*X r-6743:=by simpa [S,U,X] using phiB6 r
 unfold w6 w7
 apply right r g 2 2 5 1 2 (176*U r-66) (34760*X r+3168) (836*U r+363) (273460*X r-64262)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa,hpb] ; omega)
  | decide

theorem stepR_7 (r g:Nat):step (num (wR r g))=num (w7 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+2) (173*U r+734)=663*U r-371:=by simpa [S,U,X] using phiAR r
 have hpb:phi (S r+5) (3460*X r+38)=27000*X r-6430:=by simpa [S,U,X] using phiBR r
 unfold wR w7
 apply right r g 2 2 5 1 2 (173*U r+734) (3460*X r+38) (836*U r+363) (273460*X r-64262)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa,hpb] ; omega)
  | decide

theorem stepS_3 (r g:Nat):step (num (wS r g))=num (w3 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (22*U r)=88:=by simpa [S,U,X] using phiA2pure r
 have hpb:phi (S r+3) (66*X r+814)=682*X r-660:=by simpa [S,U,X] using phiBsmall r
 unfold wS w3
 apply right r g 1 1 3 0 1 (22*U r) (66*X r+814) (22*U r+88) (748*X r+154)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa,hpb] ; omega)
  | decide

theorem safe0 (r g:Nat):Full (w0 r g) ∧ reverse10 (num (w0 r g))≠num (w0 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+0) (X r-1)=U r+1:=by simpa [S,U,X] using phiA0 r
 unfold w0
 apply word_full_safe r g 0 0 1 (X r-1) (4*X r-4)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inr ; omega)

theorem safe1 (r g:Nat):Full (w1 r g) ∧ reverse10 (num (w1 r g))≠num (w1 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (11*U r)=99:=by simpa [S,U,X] using phiA1 r
 unfold w1
 apply word_full_safe r g 1 1 2 (11*U r) (44*X r-33)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inr ; omega)

theorem safe2 (r g:Nat):Full (w2 r g) ∧ reverse10 (num (w2 r g))≠num (w2 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (11*U r+99)=11*U r-11:=by simpa [S,U,X] using phiA2 r
 unfold w2
 apply word_full_safe r g 1 1 3 (11*U r+99) (374*X r+627)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inr ; omega)

theorem safe3 (r g:Nat):Full (w3 r g) ∧ reverse10 (num (w3 r g))≠num (w3 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (22*U r+88)=22*U r-22:=by simpa [S,U,X] using phiA3 r
 unfold w3
 apply word_full_safe r g 1 1 3 (22*U r+88) (748*X r+154)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inr ; omega)

theorem safe4 (r g:Nat):Full (w4 r g) ∧ reverse10 (num (w4 r g))≠num (w4 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (44*U r+66)=44*U r-44:=by simpa [S,U,X] using phiA4 r
 unfold w4
 apply word_full_safe r g 1 1 4 (44*U r+66) (1397*X r-693)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inr ; omega)

theorem safe5 (r g:Nat):Full (w5 r g) ∧ reverse10 (num (w5 r g))≠num (w5 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (88*U r+22)=88*U r-88:=by simpa [S,U,X] using phiA5 r
 unfold w5
 apply word_full_safe r g 2 1 5 (88*U r+22) (17930*X r-3861)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inr ; omega)

theorem safe6 (r g:Nat):Full (w6 r g) ∧ reverse10 (num (w6 r g))≠num (w6 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+2) (176*U r-66)=660*U r+429:=by simpa [S,U,X] using phiA6 r
 unfold w6
 apply word_full_safe r g 2 2 5 (176*U r-66) (34760*X r+3168)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inl ; omega)

theorem safe7 (r g:Nat):Full (w7 r g) ∧ reverse10 (num (w7 r g))≠num (w7 r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+2) (836*U r+363)=737*U r-638:=by simpa [S,U,X] using phiA7 r
 unfold w7
 apply word_full_safe r g 2 2 6 (836*U r+363) (273460*X r-64262)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inr ; omega)

theorem safeR (r g:Nat):Full (wR r g) ∧ reverse10 (num (wR r g))≠num (wR r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+2) (173*U r+734)=663*U r-371:=by simpa [S,U,X] using phiAR r
 unfold wR
 apply word_full_safe r g 2 2 5 (173*U r+734) (3460*X r+38)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inl ; omega)

theorem safeS (r g:Nat):Full (wS r g) ∧ reverse10 (num (wS r g))≠num (wS r g):=by
 have hu:=Uge r
 have hx:=X_eq r
 have hpa:phi (S r+1) (22*U r)=88:=by simpa [S,U,X] using phiA2pure r
 unfold wS
 apply word_full_safe r g 1 1 3 (22*U r) (66*X r+814)
 all_goals first
  | omega
  | (simp only [Nat.add_zero,top0,top1,top2,pow0,powX,Nat.reducePow,Nat.reduceAdd,hpa] ; omega)
  | (unfold S H ; omega)
  | (apply Or.inr ; omega)

theorem ww_width (r g t d A B:Nat) (ht:t≤H r g) :
 width (ww r g t d A B)=4*H r g+S r+d:=by
 unfold ww word
 simp only [width]
 omega


theorem true_width_gain (r g:Nat):width (wR r g)=width (w0 r g)+2:=by
 unfold wR w0
 rw [ww_width _ _ _ _ _ _ (by unfold H;omega),ww_width _ _ _ _ _ _ (by unfold H;omega)]


theorem actual_path (r g:Nat):
 step (step (step (step (step (step (num (w0 r g))))))) = num (w6 r g) := by
 rw [step0_1,step1_2,step2_3,step3_4,step4_5,step5_6]

theorem first_precision_common (r g:Nat):
 step (num (wR r g)) = step (step (step (step (step (step (step (num (w0 r g)))))))) := by
 rw [stepR_7,step0_1,step1_2,step2_3,step3_4,step4_5,step5_6,step6_7]

theorem residual_common (r g:Nat):step (num (wS r g))=step (step (step (num (w0 r g)))):=by
 rw [stepS_3,step0_1,step1_2,step2_3]

theorem all_safe (r g:Nat):
 ¬Palindrome (num (w0 r g)) ∧ ¬Palindrome (num (w1 r g)) ∧
 ¬Palindrome (num (w2 r g)) ∧ ¬Palindrome (num (w3 r g)) ∧
 ¬Palindrome (num (w4 r g)) ∧ ¬Palindrome (num (w5 r g)) ∧
 ¬Palindrome (num (w6 r g)) ∧ ¬Palindrome (num (w7 r g)) ∧
 ¬Palindrome (num (wR r g)) ∧ ¬Palindrome (num (wS r g)) :=
 ⟨(safe0 r g).2,(safe1 r g).2,(safe2 r g).2,(safe3 r g).2,(safe4 r g).2,
  (safe5 r g).2,(safe6 r g).2,(safe7 r g).2,(safeR r g).2,(safeS r g).2⟩

#print axioms actual_path
#print axioms first_precision_common
#print axioms residual_common
#print axioms all_safe

#print axioms true_width_gain

#print axioms phiA0
#print axioms phiB0
#print axioms phiB1
#print axioms phiA2
#print axioms phiB2
#print axioms phiA3
#print axioms phiB3
#print axioms phiA4
#print axioms phiB4
#print axioms phiA5
#print axioms phiB5
#print axioms phiA6
#print axioms phiB6
#print axioms phiA7
#print axioms phiAR
#print axioms phiBR
#print axioms phiBsmall
#print axioms phiA1
#print axioms phiA2pure
end Fusion196.MixedPulseQ4Reset
