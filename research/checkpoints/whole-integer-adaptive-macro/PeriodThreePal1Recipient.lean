import TransportedSignedGauge
import P196.Foundations.Pal5ComplementAncestor
namespace Fusion196.PeriodThreePal1Recipient
open Lychrel196 DecimalDigits ExactLengthResidues X07GuardBridge PaperX07Rigidity
open Fusion196.AdjacentBlockAlias Fusion196.Pal5ComplementAncestor
open Fusion196.DynamicSignedQuotientLedger
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option maxHeartbeats 0

/-- k=t-3 in the existing B+A family. X reads MSD-first, but
X.reverse is the other half, so the palindrome is also this LSD tape. -/
def pref : Nat→Nat
 | 0=>1 | 1=>3 | 2=>2 | 3=>4 | 4=>2 | 5=>6 | 6=>1 | 7=>7 | _=>0
def rep (i:Nat):Nat := if i%3=0 then 2 else if i%3=1 then 7 else 0
def tail : Nat→Nat
 | 0=>5 | 1=>9 | 2=>7 | 3=>2 | 4=>2 | 5=>4 | 6=>8 | _=>0
def X (k i:Nat):Nat := if i<9 then pref i else if i<9+3*k then rep (i-9) else tail (i-(9+3*k))
def m (k:Nat):Nat:=17+3*k
def Pdig (k i:Nat):Nat := if i<m k then X k i else X k (2*m k-1-i)
def P (k:Nat):Nat:=value (Pdig k) (2*m k)
def L (k:Nat):Nat:=2*m k+1
def endPref : Nat→Nat
 | 0=>1 | 1=>4 | 2=>5 | 3=>6 | 4=>6 | 5=>8 | 6=>7 | 7=>8 | _=>7
def endRep (i:Nat):Nat:=if i%3=0 then 2 else if i%3=1 then 9 else 7
def endTail : Nat→Nat
 | 0=>5 | 1=>14 | 2=>16 | 3=>9 | 4=>4 | 5=>6 | 6=>12 | _=>8
def folded (k i:Nat):Nat := if i<9 then endPref i else if i<9+3*k then endRep (i-9) else endTail (i-(9+3*k))

theorem X_bound (k i:Nat):X k i≤9:=by
  unfold X
  split
  · unfold pref;split <;> omega
  · split
    · unfold rep;split <;> (first | omega | split <;> omega)
    · unfold tail;split <;> omega

theorem X_head (k:Nat):X k 0=1:=rfl
theorem X_end (k:Nat):X k (m k-1)=0:=by
  unfold X m
  rw [if_neg (by omega:¬17+3*k-1<9),if_neg (by omega:¬17+3*k-1<9+3*k),show 17+3*k-1-(9+3*k)=7 by omega]
  rfl

theorem X_adjacent (k i:Nat)(hi:i<m k):
    folded k i=X k i+(if i=0 then 0 else X k (i-1)):=by
  unfold m at hi
  by_cases hp:i<9
  · have h:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8:=by omega
    rcases h with h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl
  · by_cases hr:i<9+3*k
    · unfold folded X
      rw [if_neg hp,if_pos hr,if_neg hp,if_pos hr,if_neg (by omega:i≠0)]
      by_cases h0:i=9
      · rw [h0,if_pos (by omega:9-1<9)]
        rfl
      · rw [if_neg (by omega:¬i-1<9),if_pos (by omega:i-1<9+3*k)]
        unfold endRep rep
        have hm:(i-9)%3=0∨(i-9)%3=1∨(i-9)%3=2:=by omega
        rcases hm with h|h|h
        · rw [if_pos h,if_pos h,if_neg (by omega:¬(i-1-9)%3=0),if_neg (by omega:¬(i-1-9)%3=1)]
        · rw [if_neg (by omega:¬(i-9)%3=0),if_pos h,if_neg (by omega:¬(i-9)%3=0),if_pos h,if_pos (by omega:(i-1-9)%3=0)]
        · rw [if_neg (by omega:¬(i-9)%3=0),if_neg (by omega:¬(i-9)%3=1),if_neg (by omega:¬(i-9)%3=0),if_neg (by omega:¬(i-9)%3=1),if_neg (by omega:¬(i-1-9)%3=0),if_pos (by omega:(i-1-9)%3=1)]
    · have hj:i-(9+3*k)<8:=by omega
      have h:i-(9+3*k)=0∨i-(9+3*k)=1∨i-(9+3*k)=2∨i-(9+3*k)=3∨i-(9+3*k)=4∨i-(9+3*k)=5∨i-(9+3*k)=6∨i-(9+3*k)=7:=by omega
      unfold folded X
      rw [if_neg hp,if_neg hr,if_neg hp,if_neg hr,if_neg (by omega:i≠0)]
      rcases h with h|h|h|h|h|h|h|h
      · rw [h]
        by_cases hk:k=0
        · rw [if_pos (by omega:i-1<9)]
          have he:i-1=8:=by omega
          rw [he];rfl
        · rw [if_neg (by omega:¬i-1<9),if_pos (by omega:i-1<9+3*k)]
          unfold rep
          rw [if_neg (by omega:¬(i-1-9)%3=0),if_neg (by omega:¬(i-1-9)%3=1)]
          rfl
      all_goals
        rw [if_neg (by omega:¬i-1<9),if_neg (by omega:¬i-1<9+3*k),h]
        have hh:i-1-(9+3*k)=i-(9+3*k)-1:=by omega
        rw [hh,h]
        rfl

theorem Pdig_bound (k i:Nat):Pdig k i≤9:=by unfold Pdig;split <;> exact X_bound _ _
theorem Pdig_mirror (k i:Nat)(hi:i<2*m k):Pdig k (2*m k-1-i)=Pdig k i:=by
  unfold Pdig
  by_cases hh:i<m k
  · rw [if_neg (by omega:¬2*m k-1-i<m k),if_pos hh,show 2*m k-1-(2*m k-1-i)=i by omega]
  · rw [if_pos (by omega:2*m k-1-i<m k),if_neg hh]

theorem Pdig_head (k:Nat):Pdig k (2*m k-1)=1:=by
  unfold Pdig
  rw [if_neg (by unfold m;omega:¬2*m k-1<m k),show 2*m k-1-(2*m k-1)=0 by omega]
  exact X_head k

theorem P_step (k:Nat):step (10*P k)=11*P k:=by
  have hp:∀i,i<2*m k→Pdig k i≤9:=fun i _=>Pdig_bound k i
  have hpa:value (reflected (Pdig k) (2*m k)) (2*m k)=value (Pdig k) (2*m k):=by
    apply value_congr
    intro i hi
    exact Pdig_mirror k i hi
  have h:=pal_pad_step (Pdig k) (2*m k) 1 (by unfold m;omega) hp (by rw [Pdig_head];decide) hpa
  exact h

theorem M_digits (k:Nat):
  let f:=cat zeroD 1 (Pdig k)
  10^(L k-1)≤10*P k ∧ 10*P k<10^(L k) ∧
  (∀i,i<L k→paddedDigits (10*P k) i=f i):=by
  let f:=cat zeroD 1 (Pdig k)
  have hV:value f (L k)=10*P k:=by
    unfold L f P
    rw [show 2*m k+1=1+2*m k by omega,valCat,zeroVal]
    simp
  have hb:∀i,i<L k→f i≤9:=by
    intro i hi
    unfold f cat
    split
    · simp [zeroD]
    · exact Pdig_bound _ _
  have hl:f (L k-1)=1:=by
    unfold f cat L
    rw [if_neg (by unfold m;omega:¬2*m k+1-1<1),show 2*m k+1-1-1=2*m k-1 by omega,Pdig_head]
  have hlo:10^(L k-1)≤10*P k:=by
    rw [←hV,show L k=(L k-1)+1 by unfold L m;omega,value,hl,Nat.one_mul]
    rw [show L k-1+1-1=L k-1 by omega]
    omega
  have hhi:10*P k<10^(L k):=by rw [←hV];exact value_lt_ten_pow _ _ hb
  have hh:=value_injective f (paddedDigits (10*P k)) (L k) hb (fun i _=>paddedDigits_bound _ i) (by rw [hV,paddedDigits_value _ _ hhi])
  exact ⟨hlo,hhi,fun i hi=>(hh i hi).symm⟩

theorem M_folded (k i:Nat)(hi:i<m k):
    actualRaw (10*P k) (L k) i=(folded k i:Int):=by
  obtain ⟨hlo,hhi,hd⟩:=M_digits k
  unfold actualRaw
  rw [hd i (by unfold L;omega),hd (L k-1-i) (by unfold L;omega)]
  unfold cat
  rw [if_neg (by unfold L;omega:¬L k-1-i<1),show L k-1-i-1=2*m k-1-i by unfold L;omega,Pdig_mirror k i (by omega)]
  have hXi:Pdig k i=X k i:=by simp [Pdig,hi]
  rw [hXi]
  have hA:=X_adjacent k i hi
  rw [hA]
  by_cases hz:i=0
  · rw [hz,if_pos (by decide:0<1),if_pos rfl]
    simp [zeroD]
  · rw [if_neg (by omega:¬i<1),if_neg hz]
    have hp:Pdig k (i-1)=X k (i-1):=by simp [Pdig,show i-1<m k by omega]
    rw [hp]
    omega

theorem M_center (k:Nat):actualRaw (10*P k) (L k) (m k)=0:=by
  obtain ⟨hlo,hhi,hd⟩:=M_digits k
  unfold actualRaw
  rw [show L k-1-m k=m k by unfold L;omega,hd (m k) (by unfold L;omega)]
  unfold cat
  rw [if_neg (by unfold m;omega:¬m k<1)]
  unfold Pdig
  rw [if_pos (by unfold m;omega:m k-1<m k),X_end]
  rfl

theorem recipient_common_next (k N:Nat)
    (hlo:10^(L k-1)≤N)(hhi:N<10^(L k))
    (hq:∀i,i<m k→actualRaw N (L k) i=(folded k i:Int))
    (hc:actualRaw N (L k) (m k)=0):
    step N=step (10*P k) ∧ step N=11*P k:=by
  obtain ⟨hloM,hhiM,_⟩:=M_digits k
  have hl:0<L k:=by unfold L;omega
  have h1:=actualRaw_eval N (L k) hl hlo hhi
  have h2:=actualRaw_eval (10*P k) (L k) hl hloM hhiM
  have hR:∀i,i<L k→actualRaw N (L k) i=actualRaw (10*P k) (L k) i:=by
    intro i hi
    by_cases h:i<m k
    · rw [hq i h,M_folded k i h]
    · by_cases hmid:i=m k
      · rw [hmid,hc,M_center]
      · have hOther:L k-1-i<m k:=by change i<2*m k+1 at hi;change 2*m k+1-1-i<m k;omega
        have hEq:=hq (L k-1-i) hOther
        have hEq2:=M_folded k (L k-1-i) hOther
        unfold actualRaw at *
        rw [show L k-1-(L k-1-i)=i by omega] at hEq hEq2
        omega
  have hv:=iv_congr _ _ _ hR
  rw [h1,h2] at hv
  have h:step N=step (10*P k):=by omega
  exact ⟨h,h.trans (P_step k)⟩

#print axioms X_adjacent
#print axioms M_folded
#print axioms M_center
#print axioms recipient_common_next

theorem raw_one_high_safe (N L i:Nat)(hL:0<L)(hlo:10^(L-1)≤N)(hhi:N<10^L)
    (h0:actualRaw N L 0=1)(hi:i<L)(hhigh:9<actualRaw N L i):
    ¬Palindrome N∧¬Palindrome (step N):=by
  let d:=paddedDigits N
  have hV:value d L=N:=paddedDigits_value _ _ hhi
  have hb:∀j,j<L→d j≤9:=fun j _=>paddedDigits_bound _ _
  have hlead:0<d (L-1):=by
    unfold d
    rw [digit_formula]
    have hpow:0<10^(L-1):=Nat.pow_pos (by decide)
    have h1:1≤N/10^(L-1):=(Nat.le_div_iff_mul_le hpow).2 (by simpa using hlo)
    have h2:N/10^(L-1)<10:=(Nat.div_lt_iff_lt_mul hpow).2 (by rw [Nat.mul_comm,←Nat.pow_succ,show (L-1).succ=L by omega];exact hhi)
    rw [Nat.mod_eq_of_lt h2]
    omega
  constructor
  · intro hp
    rw [←hV] at hp
    have hsym:∀j,j<L→d j=d (L-1-j):=(palindrome_value_iff d L hb (Or.inr hlead)).1 hp
    unfold actualRaw at h0
    change (d 0:Int)+(d (L-1-0):Int)=1 at h0
    have hsym0:d 0=d (L-1):=by simpa using hsym 0 hL
    rw [Nat.sub_zero,←hsym0] at h0
    omega
  · intro hp
    rw [←hV] at hp
    rcases (step_palindrome_iff d L hL hb hlead).1 hp with hlow|hg
    · have h:=hlow i hi
      unfold actualRaw at hhigh
      unfold columnSum reflected at h
      change d i+d (L-1-i)≤9 at h
      change 9<(d i:Int)+(d (L-1-i):Int) at hhigh
      omega
    · have h:=hg.1
      unfold columnSum reflected at h
      change d 0+d (L-1-0)=11 at h
      unfold actualRaw at h0
      change (d 0:Int)+(d (L-1-0):Int)=1 at h0
      omega

theorem recipient_safe (k N:Nat)
    (hlo:10^(L k-1)≤N)(hhi:N<10^(L k))
    (hq:∀i,i<m k→actualRaw N (L k) i=(folded k i:Int))
    (hc:actualRaw N (L k) (m k)=0):
    ¬Palindrome N∧¬Palindrome (10*P k)∧¬Palindrome (step N)∧step N=11*P k:=by
  let j:=10+3*k
  have hj:j<m k:=by unfold j m;omega
  have hF0:folded k 0=1:=rfl
  have hFj:folded k j=14:=by
    unfold folded j
    rw [if_neg (by omega:¬10+3*k<9),if_neg (by omega:¬10+3*k<9+3*k),show 10+3*k-(9+3*k)=1 by omega]
    rfl
  have h0:=hq 0 (by unfold m;omega)
  have hHigh:=hq j hj
  rw [hF0] at h0
  rw [hFj] at hHigh
  obtain ⟨hS,hNext⟩:=raw_one_high_safe N (L k) j (by unfold L;omega) hlo hhi h0 (by unfold L;omega) (by omega)
  obtain ⟨hloM,hhiM,_⟩:=M_digits k
  have h0M:=M_folded k 0 (by unfold m;omega)
  have hjM:=M_folded k j hj
  rw [hF0] at h0M
  rw [hFj] at hjM
  obtain ⟨hSM,_⟩:=raw_one_high_safe (10*P k) (L k) j (by unfold L;omega) hloM hhiM h0M (by unfold L;omega) (by omega)
  exact ⟨hS,hSM,hNext,(recipient_common_next k N hlo hhi hq hc).2⟩

#print axioms recipient_safe
end Fusion196.PeriodThreePal1Recipient
