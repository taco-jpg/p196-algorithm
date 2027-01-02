import CompressedRankBridge

namespace Fusion196.PalNineRoleRelay
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

def rep (d:Nat) : Nat→Nat
  | 0 => 0
  | k+1 => d+10*rep d k

theorem rep_balance (d k:Nat) : 9*rep d k+d=d*10^k:=by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep,Nat.pow_succ,Nat.mul_comm (10^k) 10,Nat.mul_left_comm d 10]
    omega

theorem rep_lt (d k:Nat) (hd:d≤9) : rep d k<10^k:=by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep,Nat.pow_succ];omega

theorem rep_rev (d k:Nat) (hd:d≤9) : paddedReverse k (rep d k)=rep d k:=by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hb:=reverse_blocks 1 k d (rep d k) (by omega) (rep_lt d k hd)
    have hD:paddedReverse 1 d=d:=by
      have hc:d=0∨d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8∨d=9:=by omega
      rcases hc with h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide
    rw [show 1+k=k+1 by omega,ih,hD] at hb
    change paddedReverse (k+1) (rep d (k+1)) = _
    change paddedReverse (k+1) (d+10*rep d k)=_ at hb
    rw [rep,hb]
    have h:=rep_balance d k
    rw [Nat.mul_comm (10^k) d]
    omega

def row (pl p d k sl s:Nat) : List Block := [(sl,s),(k,rep d k),(pl,p)]

def nrow (pl p d k sl s:Nat) := num (row pl p d k sl s)

theorem row_full (pl p d k sl s:Nat) (hp:0<pl) (hlo:10^(pl-1)≤p) (hhi:p<10^pl)
    (hd:d≤9) (hs:s<10^sl) : Full (row pl p d k sl s):=by
  exact full_cons _ _ _ hs (full_cons _ _ _ (rep_lt d k hd) (full_single pl p hp hlo hhi))

theorem row_balance (pl p d k sl s:Nat) :
    9*nrow pl p d k sl s+d*10^sl=(9*p+d)*10^sl*10^k+9*s:=by
  have h:=rep_balance d k
  have he:9*nrow pl p d k sl s=9*s+10^sl*(9*rep d k+9*10^k*p):=by
    simp only [nrow,row,num,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.add_mul]
    ac_rfl
  calc
    _ = 9*s+10^sl*(9*rep d k+d)+(9*p)*10^sl*10^k := by
      rw [he]
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
    _ = _ := by
      rw [h]
      simp only [Nat.add_mul]
      ac_rfl

theorem reverse_row (pl p d k sl s:Nat) (hp:0<pl) (hlo:10^(pl-1)≤p) (hhi:p<10^pl)
    (hd:d≤9) (hs:s<10^sl) :
    reverse10 (nrow pl p d k sl s) =
      nrow sl (paddedReverse sl s) d k pl (paddedReverse pl p):=by
  rw [nrow,actual_reverse _ (show Bounded (row pl p d k sl s) from ⟨hs,rep_lt d k hd,hhi,trivial⟩)
     (row_full _ _ _ _ _ _ hp hlo hhi hd hs)]
  simp only [row,backwards,scale,nrow,num,Nat.mul_zero,Nat.add_zero,Nat.mul_one,rep_rev d k hd]
  simp only [Nat.mul_add,Nat.add_mul]
  ac_rfl

theorem row_pos (pl p d k sl s:Nat) (hp:0<pl) (hlo:10^(pl-1)≤p) (hhi:p<10^pl)
    (hd:d≤9) (hs:s<10^sl) : 0<nrow pl p d k sl s:=by
  exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<10))
    (row_full _ _ _ _ _ _ hp hlo hhi hd hs).2.1

-- Balanced arithmetic with a shared arbitrary power X.
theorem scaled_balance (pl p d off sl s j:Nat) :
    9*nrow pl p d (j+off) sl s+d*10^sl=
       ((9*p+d)*10^sl*10^off)*10^j+9*s:=by
  rw [row_balance,Nat.pow_add]
  ac_rfl


theorem single_rev (d:Nat) (hd:d<10) : paddedReverse 1 d=d := by
  have hc:d=0∨d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8∨d=9:=by omega
  rcases hc with h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide

theorem const_rev_cons (m a b rv:Nat) (ha:a<10) (hb:b<10^m)
    (hr:paddedReverse m b=rv) :
    paddedReverse (1+m) (a+10*b)=10^m*a+rv:=by
  rw [reverse_blocks 1 m a b ha hb,single_rev a ha,hr,Nat.add_comm]


theorem imbalance (x n v A C B Ap Cp Bp D:Nat) (hx:1≤x)
    (ha:A=Ap+D) (hb:Bp+C<B+Cp+D)
    (hn:9*n+C=A*x+B) (hv:9*v+Cp=Ap*x+Bp) : n≠v:=by
  intro he
  rw [he,ha,Nat.add_mul] at hn
  have hmul:=Nat.mul_le_mul_left D hx
  rw [Nat.mul_one] at hmul
  omega

theorem balance_step (x n v w A C B Ap Cp Bp Aw Cw Bw:Nat)
    (ha:A+Ap=Aw) (hb:B+Bp+Cw=Bw+C+Cp)
    (hn:9*n+C=A*x+B) (hv:9*v+Cp=Ap*x+Bp) (hw:9*w+Cw=Aw*x+Bw) :
    n+v=w:=by
  rw [←ha,Nat.add_mul] at hw
  omega


def a0 (j:Nat) := nrow 3 996 3 (j+6) 4 6990
theorem a0_bal (j:Nat) : 9*a0 j+30000=89670000000000*10^j+62910:=by
  exact scaled_balance 3 996 3 6 4 6990 j
theorem a0_rev (j:Nat) : reverse10 (a0 j)=nrow 4 996 3 (j+6) 3 699:=by
  unfold a0
  rw [reverse_row 3 996 3 (j+6) 4 6990 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 4 6990=996 by exact const_rev_cons 3 0 699 996 (by decide) (by decide) (const_rev_cons 2 9 69 96 (by decide) (by decide) (const_rev_cons 1 9 6 6 (by decide) (by decide) (single_rev 6 (by decide)))),show paddedReverse 3 996=699 by exact const_rev_cons 2 6 99 99 (by decide) (by decide) (const_rev_cons 1 9 9 9 (by decide) (by decide) (single_rev 9 (by decide)))]
theorem a0_rev_bal (j:Nat) : 9*reverse10 (a0 j)+3000=8967000000000*10^j+6291:=by
  rw [a0_rev]
  exact scaled_balance 4 996 3 6 3 699 j
theorem a0_safe (j:Nat) : ¬Palindrome (a0 j):=by
  intro hp
  change reverse10 (a0 j)=a0 j at hp
  exact (imbalance (10^j) (a0 j) (reverse10 (a0 j)) 89670000000000 30000 62910 8967000000000 3000 6291 80703000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (a0_bal j) (a0_rev_bal j)) hp.symm
theorem a0_width (j:Nat) : 10^(j+12)≤a0 j ∧ a0 j<10^(j+13):=by
  have hf:=row_full 3 996 3 (j+6) 4 6990 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 3 996 3 (j+6) 4 6990)=j+13:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+13-1=j+12 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def a1 (j:Nat) := nrow 5 10959 6 (j+4) 5 70689
theorem a1_bal (j:Nat) : 9*a1 j+600000=98637000000000*10^j+636201:=by
  exact scaled_balance 5 10959 6 4 5 70689 j
theorem a1_rev (j:Nat) : reverse10 (a1 j)=nrow 5 98607 6 (j+4) 5 95901:=by
  unfold a1
  rw [reverse_row 5 10959 6 (j+4) 5 70689 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 5 70689=98607 by exact const_rev_cons 4 9 7068 8607 (by decide) (by decide) (const_rev_cons 3 8 706 607 (by decide) (by decide) (const_rev_cons 2 6 70 7 (by decide) (by decide) (const_rev_cons 1 0 7 7 (by decide) (by decide) (single_rev 7 (by decide))))),show paddedReverse 5 10959=95901 by exact const_rev_cons 4 9 1095 5901 (by decide) (by decide) (const_rev_cons 3 5 109 901 (by decide) (by decide) (const_rev_cons 2 9 10 1 (by decide) (by decide) (const_rev_cons 1 0 1 1 (by decide) (by decide) (single_rev 1 (by decide)))))]
theorem a1_rev_bal (j:Nat) : 9*reverse10 (a1 j)+600000=887469000000000*10^j+863109:=by
  rw [a1_rev]
  exact scaled_balance 5 98607 6 4 5 95901 j
theorem a1_safe (j:Nat) : ¬Palindrome (a1 j):=by
  intro hp
  change reverse10 (a1 j)=a1 j at hp
  exact (imbalance (10^j) (reverse10 (a1 j)) (a1 j) 887469000000000 600000 863109 98637000000000 600000 636201 788832000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (a1_rev_bal j) (a1_bal j)) hp
theorem a1_width (j:Nat) : 10^(j+13)≤a1 j ∧ a1 j<10^(j+14):=by
  have hf:=row_full 5 10959 6 (j+4) 5 70689 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 5 10959 6 (j+4) 5 70689)=j+14:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+14-1=j+13 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def a2 (j:Nat) := nrow 6 109567 3 (j+4) 5 66590
theorem a2_bal (j:Nat) : 9*a2 j+300000=986106000000000*10^j+599310:=by
  exact scaled_balance 6 109567 3 4 5 66590 j
theorem a2_rev (j:Nat) : reverse10 (a2 j)=nrow 5 9566 3 (j+4) 6 765901:=by
  unfold a2
  rw [reverse_row 6 109567 3 (j+4) 5 66590 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 5 66590=9566 by exact const_rev_cons 4 0 6659 9566 (by decide) (by decide) (const_rev_cons 3 9 665 566 (by decide) (by decide) (const_rev_cons 2 5 66 66 (by decide) (by decide) (const_rev_cons 1 6 6 6 (by decide) (by decide) (single_rev 6 (by decide))))),show paddedReverse 6 109567=765901 by exact const_rev_cons 5 7 10956 65901 (by decide) (by decide) (const_rev_cons 4 6 1095 5901 (by decide) (by decide) (const_rev_cons 3 5 109 901 (by decide) (by decide) (const_rev_cons 2 9 10 1 (by decide) (by decide) (const_rev_cons 1 0 1 1 (by decide) (by decide) (single_rev 1 (by decide))))))]
theorem a2_rev_bal (j:Nat) : 9*reverse10 (a2 j)+3000000=860970000000000*10^j+6893109:=by
  rw [a2_rev]
  exact scaled_balance 5 9566 3 4 6 765901 j
theorem a2_safe (j:Nat) : ¬Palindrome (a2 j):=by
  intro hp
  change reverse10 (a2 j)=a2 j at hp
  exact (imbalance (10^j) (a2 j) (reverse10 (a2 j)) 986106000000000 300000 599310 860970000000000 3000000 6893109 125136000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (a2_bal j) (a2_rev_bal j)) hp.symm
theorem a2_width (j:Nat) : 10^(j+14)≤a2 j ∧ a2 j<10^(j+15):=by
  have hf:=row_full 6 109567 3 (j+4) 5 66590 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 6 109567 3 (j+4) 5 66590)=j+15:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+15-1=j+14 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def b0 (j:Nat) := nrow 5 18657 3 (j+4) 6 756810
theorem b0_bal (j:Nat) : 9*b0 j+3000000=1679160000000000*10^j+6811290:=by
  exact scaled_balance 5 18657 3 4 6 756810 j
theorem b0_rev (j:Nat) : reverse10 (b0 j)=nrow 6 18657 3 (j+4) 5 75681:=by
  unfold b0
  rw [reverse_row 5 18657 3 (j+4) 6 756810 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 6 756810=18657 by exact const_rev_cons 5 0 75681 18657 (by decide) (by decide) (const_rev_cons 4 1 7568 8657 (by decide) (by decide) (const_rev_cons 3 8 756 657 (by decide) (by decide) (const_rev_cons 2 6 75 57 (by decide) (by decide) (const_rev_cons 1 5 7 7 (by decide) (by decide) (single_rev 7 (by decide)))))),show paddedReverse 5 18657=75681 by exact const_rev_cons 4 7 1865 5681 (by decide) (by decide) (const_rev_cons 3 5 186 681 (by decide) (by decide) (const_rev_cons 2 6 18 81 (by decide) (by decide) (const_rev_cons 1 8 1 1 (by decide) (by decide) (single_rev 1 (by decide)))))]
theorem b0_rev_bal (j:Nat) : 9*reverse10 (b0 j)+300000=167916000000000*10^j+681129:=by
  rw [b0_rev]
  exact scaled_balance 6 18657 3 4 5 75681 j
theorem b0_safe (j:Nat) : ¬Palindrome (b0 j):=by
  intro hp
  change reverse10 (b0 j)=b0 j at hp
  exact (imbalance (10^j) (b0 j) (reverse10 (b0 j)) 1679160000000000 3000000 6811290 167916000000000 300000 681129 1511244000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (b0_bal j) (b0_rev_bal j)) hp.symm
theorem b0_width (j:Nat) : 10^(j+14)≤b0 j ∧ b0 j<10^(j+15):=by
  have hf:=row_full 5 18657 3 (j+4) 6 756810 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 5 18657 3 (j+4) 6 756810)=j+15:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+15-1=j+14 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def b1 (j:Nat) := nrow 6 205230 6 (j+2) 7 7132491
theorem b1_bal (j:Nat) : 9*b1 j+60000000=1847076000000000*10^j+64192419:=by
  exact scaled_balance 6 205230 6 2 7 7132491 j
theorem b1_rev (j:Nat) : reverse10 (b1 j)=nrow 7 1942317 6 (j+2) 6 32502:=by
  unfold b1
  rw [reverse_row 6 205230 6 (j+2) 7 7132491 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 7 7132491=1942317 by exact const_rev_cons 6 1 713249 942317 (by decide) (by decide) (const_rev_cons 5 9 71324 42317 (by decide) (by decide) (const_rev_cons 4 4 7132 2317 (by decide) (by decide) (const_rev_cons 3 2 713 317 (by decide) (by decide) (const_rev_cons 2 3 71 17 (by decide) (by decide) (const_rev_cons 1 1 7 7 (by decide) (by decide) (single_rev 7 (by decide))))))),show paddedReverse 6 205230=32502 by exact const_rev_cons 5 0 20523 32502 (by decide) (by decide) (const_rev_cons 4 3 2052 2502 (by decide) (by decide) (const_rev_cons 3 2 205 502 (by decide) (by decide) (const_rev_cons 2 5 20 2 (by decide) (by decide) (const_rev_cons 1 0 2 2 (by decide) (by decide) (single_rev 2 (by decide))))))]
theorem b1_rev_bal (j:Nat) : 9*reverse10 (b1 j)+6000000=1748085900000000*10^j+292518:=by
  rw [b1_rev]
  exact scaled_balance 7 1942317 6 2 6 32502 j
theorem b1_safe (j:Nat) : ¬Palindrome (b1 j):=by
  intro hp
  change reverse10 (b1 j)=b1 j at hp
  exact (imbalance (10^j) (b1 j) (reverse10 (b1 j)) 1847076000000000 60000000 64192419 1748085900000000 6000000 292518 98990100000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (b1_bal j) (b1_rev_bal j)) hp.symm
theorem b1_width (j:Nat) : 10^(j+14)≤b1 j ∧ b1 j<10^(j+15):=by
  have hf:=row_full 6 205230 6 (j+2) 7 7132491 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 6 205230 6 (j+2) 7 7132491)=j+15:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+15-1=j+14 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def b2 (j:Nat) := nrow 7 3994624 3 (j+2) 6 164993
theorem b2_bal (j:Nat) : 9*b2 j+3000000=3595161900000000*10^j+1484937:=by
  exact scaled_balance 7 3994624 3 2 6 164993 j
theorem b2_rev (j:Nat) : reverse10 (b2 j)=nrow 6 399461 3 (j+2) 7 4264993:=by
  unfold b2
  rw [reverse_row 7 3994624 3 (j+2) 6 164993 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 6 164993=399461 by exact const_rev_cons 5 3 16499 99461 (by decide) (by decide) (const_rev_cons 4 9 1649 9461 (by decide) (by decide) (const_rev_cons 3 9 164 461 (by decide) (by decide) (const_rev_cons 2 4 16 61 (by decide) (by decide) (const_rev_cons 1 6 1 1 (by decide) (by decide) (single_rev 1 (by decide)))))),show paddedReverse 7 3994624=4264993 by exact const_rev_cons 6 4 399462 264993 (by decide) (by decide) (const_rev_cons 5 2 39946 64993 (by decide) (by decide) (const_rev_cons 4 6 3994 4993 (by decide) (by decide) (const_rev_cons 3 4 399 993 (by decide) (by decide) (const_rev_cons 2 9 39 93 (by decide) (by decide) (const_rev_cons 1 9 3 3 (by decide) (by decide) (single_rev 3 (by decide)))))))]
theorem b2_rev_bal (j:Nat) : 9*reverse10 (b2 j)+30000000=3595152000000000*10^j+38384937:=by
  rw [b2_rev]
  exact scaled_balance 6 399461 3 2 7 4264993 j
theorem b2_safe (j:Nat) : ¬Palindrome (b2 j):=by
  intro hp
  change reverse10 (b2 j)=b2 j at hp
  exact (imbalance (10^j) (b2 j) (reverse10 (b2 j)) 3595161900000000 3000000 1484937 3595152000000000 30000000 38384937 9900000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (b2_bal j) (b2_rev_bal j)) hp.symm
theorem b2_width (j:Nat) : 10^(j+14)≤b2 j ∧ b2 j<10^(j+15):=by
  have hf:=row_full 7 3994624 3 (j+2) 6 164993 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 7 3994624 3 (j+2) 6 164993)=j+15:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+15-1=j+14 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def b3 (j:Nat) := nrow 7 7989237 6 (j+1) 7 7429986
theorem b3_bal (j:Nat) : 9*b3 j+60000000=7190313900000000*10^j+66869874:=by
  exact scaled_balance 7 7989237 6 1 7 7429986 j
theorem b3_rev (j:Nat) : reverse10 (b3 j)=nrow 7 6899247 6 (j+1) 7 7329897:=by
  unfold b3
  rw [reverse_row 7 7989237 6 (j+1) 7 7429986 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 7 7429986=6899247 by exact const_rev_cons 6 6 742998 899247 (by decide) (by decide) (const_rev_cons 5 8 74299 99247 (by decide) (by decide) (const_rev_cons 4 9 7429 9247 (by decide) (by decide) (const_rev_cons 3 9 742 247 (by decide) (by decide) (const_rev_cons 2 2 74 47 (by decide) (by decide) (const_rev_cons 1 4 7 7 (by decide) (by decide) (single_rev 7 (by decide))))))),show paddedReverse 7 7989237=7329897 by exact const_rev_cons 6 7 798923 329897 (by decide) (by decide) (const_rev_cons 5 3 79892 29897 (by decide) (by decide) (const_rev_cons 4 2 7989 9897 (by decide) (by decide) (const_rev_cons 3 9 798 897 (by decide) (by decide) (const_rev_cons 2 8 79 97 (by decide) (by decide) (const_rev_cons 1 9 7 7 (by decide) (by decide) (single_rev 7 (by decide)))))))]
theorem b3_rev_bal (j:Nat) : 9*reverse10 (b3 j)+60000000=6209322900000000*10^j+65969073:=by
  rw [b3_rev]
  exact scaled_balance 7 6899247 6 1 7 7329897 j
theorem b3_safe (j:Nat) : ¬Palindrome (b3 j):=by
  intro hp
  change reverse10 (b3 j)=b3 j at hp
  exact (imbalance (10^j) (b3 j) (reverse10 (b3 j)) 7190313900000000 60000000 66869874 6209322900000000 60000000 65969073 980991000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (b3_bal j) (b3_rev_bal j)) hp.symm
theorem b3_width (j:Nat) : 10^(j+14)≤b3 j ∧ b3 j<10^(j+15):=by
  have hf:=row_full 7 7989237 6 (j+1) 7 7429986 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 7 7989237 6 (j+1) 7 7429986)=j+15:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+15-1=j+14 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def b4 (j:Nat) := nrow 8 14888485 3 (j+1) 7 4759883
theorem b4_bal (j:Nat) : 9*b4 j+30000000=13399636800000000*10^j+42838947:=by
  exact scaled_balance 8 14888485 3 1 7 4759883 j
theorem b4_rev (j:Nat) : reverse10 (b4 j)=nrow 7 3889574 3 (j+1) 8 58488841:=by
  unfold b4
  rw [reverse_row 8 14888485 3 (j+1) 7 4759883 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 7 4759883=3889574 by exact const_rev_cons 6 3 475988 889574 (by decide) (by decide) (const_rev_cons 5 8 47598 89574 (by decide) (by decide) (const_rev_cons 4 8 4759 9574 (by decide) (by decide) (const_rev_cons 3 9 475 574 (by decide) (by decide) (const_rev_cons 2 5 47 74 (by decide) (by decide) (const_rev_cons 1 7 4 4 (by decide) (by decide) (single_rev 4 (by decide))))))),show paddedReverse 8 14888485=58488841 by exact const_rev_cons 7 5 1488848 8488841 (by decide) (by decide) (const_rev_cons 6 8 148884 488841 (by decide) (by decide) (const_rev_cons 5 4 14888 88841 (by decide) (by decide) (const_rev_cons 4 8 1488 8841 (by decide) (by decide) (const_rev_cons 3 8 148 841 (by decide) (by decide) (const_rev_cons 2 8 14 41 (by decide) (by decide) (const_rev_cons 1 4 1 1 (by decide) (by decide) (single_rev 1 (by decide))))))))]
theorem b4_rev_bal (j:Nat) : 9*reverse10 (b4 j)+300000000=35006169000000000*10^j+526399569:=by
  rw [b4_rev]
  exact scaled_balance 7 3889574 3 1 8 58488841 j
theorem b4_safe (j:Nat) : ¬Palindrome (b4 j):=by
  intro hp
  change reverse10 (b4 j)=b4 j at hp
  exact (imbalance (10^j) (reverse10 (b4 j)) (b4 j) 35006169000000000 300000000 526399569 13399636800000000 30000000 42838947 21606532200000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (b4_rev_bal j) (b4_bal j)) hp
theorem b4_width (j:Nat) : 10^(j+15)≤b4 j ∧ b4 j<10^(j+16):=by
  have hf:=row_full 8 14888485 3 (j+1) 7 4759883 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 8 14888485 3 (j+1) 7 4759883)=j+16:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+16-1=j+15 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def c0 (j:Nat) := nrow 7 4889475 3 (j+1) 8 57498840
theorem c0_bal (j:Nat) : 9*c0 j+300000000=44005278000000000*10^j+517489560:=by
  exact scaled_balance 7 4889475 3 1 8 57498840 j
theorem c0_rev (j:Nat) : reverse10 (c0 j)=nrow 8 4889475 3 (j+1) 7 5749884:=by
  unfold c0
  rw [reverse_row 7 4889475 3 (j+1) 8 57498840 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 8 57498840=4889475 by exact const_rev_cons 7 0 5749884 4889475 (by decide) (by decide) (const_rev_cons 6 4 574988 889475 (by decide) (by decide) (const_rev_cons 5 8 57498 89475 (by decide) (by decide) (const_rev_cons 4 8 5749 9475 (by decide) (by decide) (const_rev_cons 3 9 574 475 (by decide) (by decide) (const_rev_cons 2 4 57 75 (by decide) (by decide) (const_rev_cons 1 7 5 5 (by decide) (by decide) (single_rev 5 (by decide)))))))),show paddedReverse 7 4889475=5749884 by exact const_rev_cons 6 5 488947 749884 (by decide) (by decide) (const_rev_cons 5 7 48894 49884 (by decide) (by decide) (const_rev_cons 4 4 4889 9884 (by decide) (by decide) (const_rev_cons 3 9 488 884 (by decide) (by decide) (const_rev_cons 2 8 48 84 (by decide) (by decide) (const_rev_cons 1 8 4 4 (by decide) (by decide) (single_rev 4 (by decide)))))))]
theorem c0_rev_bal (j:Nat) : 9*reverse10 (c0 j)+30000000=4400527800000000*10^j+51748956:=by
  rw [c0_rev]
  exact scaled_balance 8 4889475 3 1 7 5749884 j
theorem c0_safe (j:Nat) : ¬Palindrome (c0 j):=by
  intro hp
  change reverse10 (c0 j)=c0 j at hp
  exact (imbalance (10^j) (c0 j) (reverse10 (c0 j)) 44005278000000000 300000000 517489560 4400527800000000 30000000 51748956 39604750200000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (c0_bal j) (c0_rev_bal j)) hp.symm
theorem c0_width (j:Nat) : 10^(j+15)≤c0 j ∧ c0 j<10^(j+16):=by
  have hf:=row_full 7 4889475 3 (j+1) 8 57498840 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 7 4889475 3 (j+1) 8 57498840)=j+16:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+16-1=j+15 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def c1 (j:Nat) := nrow 8 53784228 6 (j+0) 8 93248724
theorem c1_bal (j:Nat) : 9*c1 j+600000000=48405805800000000*10^j+839238516:=by
  exact scaled_balance 8 53784228 6 0 8 93248724 j
theorem c1_rev (j:Nat) : reverse10 (c1 j)=nrow 8 42784239 6 (j+0) 8 82248735:=by
  unfold c1
  rw [reverse_row 8 53784228 6 (j+0) 8 93248724 (by decide) (by decide) (by decide) (by decide) (by decide),
    show paddedReverse 8 93248724=42784239 by exact const_rev_cons 7 4 9324872 2784239 (by decide) (by decide) (const_rev_cons 6 2 932487 784239 (by decide) (by decide) (const_rev_cons 5 7 93248 84239 (by decide) (by decide) (const_rev_cons 4 8 9324 4239 (by decide) (by decide) (const_rev_cons 3 4 932 239 (by decide) (by decide) (const_rev_cons 2 2 93 39 (by decide) (by decide) (const_rev_cons 1 3 9 9 (by decide) (by decide) (single_rev 9 (by decide)))))))),show paddedReverse 8 53784228=82248735 by exact const_rev_cons 7 8 5378422 2248735 (by decide) (by decide) (const_rev_cons 6 2 537842 248735 (by decide) (by decide) (const_rev_cons 5 2 53784 48735 (by decide) (by decide) (const_rev_cons 4 4 5378 8735 (by decide) (by decide) (const_rev_cons 3 8 537 735 (by decide) (by decide) (const_rev_cons 2 7 53 35 (by decide) (by decide) (const_rev_cons 1 3 5 5 (by decide) (by decide) (single_rev 5 (by decide))))))))]
theorem c1_rev_bal (j:Nat) : 9*reverse10 (c1 j)+600000000=38505815700000000*10^j+740238615:=by
  rw [c1_rev]
  exact scaled_balance 8 42784239 6 0 8 82248735 j
theorem c1_safe (j:Nat) : ¬Palindrome (c1 j):=by
  intro hp
  change reverse10 (c1 j)=c1 j at hp
  exact (imbalance (10^j) (c1 j) (reverse10 (c1 j)) 48405805800000000 600000000 839238516 38505815700000000 600000000 740238615 9899990100000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (c1_bal j) (c1_rev_bal j)) hp.symm
theorem c1_width (j:Nat) : 10^(j+15)≤c1 j ∧ c1 j<10^(j+16):=by
  have hf:=row_full 8 53784228 6 (j+0) 8 93248724 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 8 53784228 6 (j+0) 8 93248724)=j+16:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+16-1=j+15 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

theorem step_a0 (j:Nat) : step (a0 j)=a1 j:=by
  exact balance_step (10^j) (a0 j) (reverse10 (a0 j)) (a1 j)
    89670000000000 30000 62910 8967000000000 3000 6291 98637000000000 600000 636201
    (by decide) (by decide) (a0_bal j) (a0_rev_bal j) (a1_bal j)

theorem step_a1 (j:Nat) : step (a1 j)=a2 j:=by
  exact balance_step (10^j) (a1 j) (reverse10 (a1 j)) (a2 j)
    98637000000000 600000 636201 887469000000000 600000 863109 986106000000000 300000 599310
    (by decide) (by decide) (a1_bal j) (a1_rev_bal j) (a2_bal j)

theorem step_a2 (j:Nat) : step (a2 j)=b1 j:=by
  exact balance_step (10^j) (a2 j) (reverse10 (a2 j)) (b1 j)
    986106000000000 300000 599310 860970000000000 3000000 6893109 1847076000000000 60000000 64192419
    (by decide) (by decide) (a2_bal j) (a2_rev_bal j) (b1_bal j)

theorem step_b0 (j:Nat) : step (b0 j)=b1 j:=by
  exact balance_step (10^j) (b0 j) (reverse10 (b0 j)) (b1 j)
    1679160000000000 3000000 6811290 167916000000000 300000 681129 1847076000000000 60000000 64192419
    (by decide) (by decide) (b0_bal j) (b0_rev_bal j) (b1_bal j)

theorem step_b1 (j:Nat) : step (b1 j)=b2 j:=by
  exact balance_step (10^j) (b1 j) (reverse10 (b1 j)) (b2 j)
    1847076000000000 60000000 64192419 1748085900000000 6000000 292518 3595161900000000 3000000 1484937
    (by decide) (by decide) (b1_bal j) (b1_rev_bal j) (b2_bal j)

theorem step_b2 (j:Nat) : step (b2 j)=b3 j:=by
  exact balance_step (10^j) (b2 j) (reverse10 (b2 j)) (b3 j)
    3595161900000000 3000000 1484937 3595152000000000 30000000 38384937 7190313900000000 60000000 66869874
    (by decide) (by decide) (b2_bal j) (b2_rev_bal j) (b3_bal j)

theorem step_b3 (j:Nat) : step (b3 j)=b4 j:=by
  exact balance_step (10^j) (b3 j) (reverse10 (b3 j)) (b4 j)
    7190313900000000 60000000 66869874 6209322900000000 60000000 65969073 13399636800000000 30000000 42838947
    (by decide) (by decide) (b3_bal j) (b3_rev_bal j) (b4_bal j)

theorem step_b4 (j:Nat) : step (b4 j)=c1 j:=by
  exact balance_step (10^j) (b4 j) (reverse10 (b4 j)) (c1 j)
    13399636800000000 30000000 42838947 35006169000000000 300000000 526399569 48405805800000000 600000000 839238516
    (by decide) (by decide) (b4_bal j) (b4_rev_bal j) (c1_bal j)

theorem step_c0 (j:Nat) : step (c0 j)=c1 j:=by
  exact balance_step (10^j) (c0 j) (reverse10 (c0 j)) (c1 j)
    44005278000000000 300000000 517489560 4400527800000000 30000000 51748956 48405805800000000 600000000 839238516
    (by decide) (by decide) (c0_bal j) (c0_rev_bal j) (c1_bal j)

theorem safe_role_relay (j:Nat) :
    step (step (a0 j))=a2 j ∧ step (a2 j)=step (b0 j) ∧
    orbit (b0 j) 4=b4 j ∧ step (b4 j)=step (c0 j) ∧
    ¬Palindrome (a0 j) ∧ ¬Palindrome (a1 j) ∧ ¬Palindrome (a2 j) ∧
    ¬Palindrome (b0 j) ∧ ¬Palindrome (b1 j) ∧ ¬Palindrome (b2 j) ∧
    ¬Palindrome (b3 j) ∧ ¬Palindrome (b4 j) ∧ ¬Palindrome (c0 j) ∧ ¬Palindrome (c1 j):=by
  refine ⟨?_,?_,?_,?_,a0_safe j,a1_safe j,a2_safe j,b0_safe j,b1_safe j,b2_safe j,b3_safe j,b4_safe j,c0_safe j,c1_safe j⟩
  · rw [step_a0,step_a1]
  · rw [step_a2,step_b0]
  · simp only [orbit,step_b0,step_b1,step_b2,step_b3]
  · rw [step_b4,step_c0]

#print axioms safe_role_relay
#print axioms a0_width
#print axioms b0_width
#print axioms c0_width


def c1s (j:Nat) := nrow 8 53784228 6 (j+1) 8 93248724
theorem c1s_bal (j:Nat) : 9*c1s j+600000000=484058058000000000*10^j+839238516:=by
  exact scaled_balance 8 53784228 6 1 8 93248724 j
theorem c1s_rev (j:Nat) : reverse10 (c1s j)=nrow 8 42784239 6 (j+1) 8 82248735:=by
  have hr:=reverse_row 8 53784228 6 (j+1) 8 93248724 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 8 93248724=42784239 by exact const_rev_cons 7 4 9324872 2784239 (by decide) (by decide) (const_rev_cons 6 2 932487 784239 (by decide) (by decide) (const_rev_cons 5 7 93248 84239 (by decide) (by decide) (const_rev_cons 4 8 9324 4239 (by decide) (by decide) (const_rev_cons 3 4 932 239 (by decide) (by decide) (const_rev_cons 2 2 93 39 (by decide) (by decide) (const_rev_cons 1 3 9 9 (by decide) (by decide) (single_rev 9 (by decide)))))))),show paddedReverse 8 53784228=82248735 by exact const_rev_cons 7 8 5378422 2248735 (by decide) (by decide) (const_rev_cons 6 2 537842 248735 (by decide) (by decide) (const_rev_cons 5 2 53784 48735 (by decide) (by decide) (const_rev_cons 4 4 5378 8735 (by decide) (by decide) (const_rev_cons 3 8 537 735 (by decide) (by decide) (const_rev_cons 2 7 53 35 (by decide) (by decide) (const_rev_cons 1 3 5 5 (by decide) (by decide) (single_rev 5 (by decide))))))))] at hr
  exact hr
theorem c1s_rev_bal (j:Nat) : 9*reverse10 (c1s j)+600000000=385058157000000000*10^j+740238615:=by
  rw [c1s_rev]
  exact scaled_balance 8 42784239 6 1 8 82248735 j
theorem c1s_safe (j:Nat) : ¬Palindrome (c1s j):=by
  intro hp
  change reverse10 (c1s j)=c1s j at hp
  exact (imbalance (10^j) (c1s j) (reverse10 (c1s j)) 484058058000000000 600000000 839238516 385058157000000000 600000000 740238615 98999901000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (c1s_bal j) (c1s_rev_bal j)) hp.symm
theorem c1s_width (j:Nat) : 10^(j+16)≤c1s j ∧ c1s j<10^(j+17):=by
  have hf:=row_full 8 53784228 6 (j+1) 8 93248724 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 8 53784228 6 (j+1) 8 93248724)=j+17:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+17-1=j+16 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def c2 (j:Nat) := nrow 8 96568468 3 (j+1) 8 75497459
theorem c2_bal (j:Nat) : 9*c2 j+300000000=869116215000000000*10^j+679477131:=by
  exact scaled_balance 8 96568468 3 1 8 75497459 j
theorem c2_rev (j:Nat) : reverse10 (c2 j)=nrow 8 95479457 3 (j+1) 8 86486569:=by
  have hr:=reverse_row 8 96568468 3 (j+1) 8 75497459 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 8 75497459=95479457 by exact const_rev_cons 7 9 7549745 5479457 (by decide) (by decide) (const_rev_cons 6 5 754974 479457 (by decide) (by decide) (const_rev_cons 5 4 75497 79457 (by decide) (by decide) (const_rev_cons 4 7 7549 9457 (by decide) (by decide) (const_rev_cons 3 9 754 457 (by decide) (by decide) (const_rev_cons 2 4 75 57 (by decide) (by decide) (const_rev_cons 1 5 7 7 (by decide) (by decide) (single_rev 7 (by decide)))))))),show paddedReverse 8 96568468=86486569 by exact const_rev_cons 7 8 9656846 6486569 (by decide) (by decide) (const_rev_cons 6 6 965684 486569 (by decide) (by decide) (const_rev_cons 5 4 96568 86569 (by decide) (by decide) (const_rev_cons 4 8 9656 6569 (by decide) (by decide) (const_rev_cons 3 6 965 569 (by decide) (by decide) (const_rev_cons 2 5 96 69 (by decide) (by decide) (const_rev_cons 1 6 9 9 (by decide) (by decide) (single_rev 9 (by decide))))))))] at hr
  exact hr
theorem c2_rev_bal (j:Nat) : 9*reverse10 (c2 j)+300000000=859315116000000000*10^j+778379121:=by
  rw [c2_rev]
  exact scaled_balance 8 95479457 3 1 8 86486569 j
theorem c2_safe (j:Nat) : ¬Palindrome (c2 j):=by
  intro hp
  change reverse10 (c2 j)=c2 j at hp
  exact (imbalance (10^j) (c2 j) (reverse10 (c2 j)) 869116215000000000 300000000 679477131 859315116000000000 300000000 778379121 9801099000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (c2_bal j) (c2_rev_bal j)) hp.symm
theorem c2_width (j:Nat) : 10^(j+16)≤c2 j ∧ c2 j<10^(j+17):=by
  have hf:=row_full 8 96568468 3 (j+1) 8 75497459 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 8 96568468 3 (j+1) 8 75497459)=j+17:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+17-1=j+16 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def c3 (j:Nat) := nrow 9 192047925 6 (j+0) 9 761984028
theorem c3_bal (j:Nat) : 9*c3 j+6000000000=1728431331000000000*10^j+6857856252:=by
  exact scaled_balance 9 192047925 6 0 9 761984028 j
theorem c3_rev (j:Nat) : reverse10 (c3 j)=nrow 9 820489167 6 (j+0) 9 529740291:=by
  have hr:=reverse_row 9 192047925 6 (j+0) 9 761984028 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 9 761984028=820489167 by exact const_rev_cons 8 8 76198402 20489167 (by decide) (by decide) (const_rev_cons 7 2 7619840 489167 (by decide) (by decide) (const_rev_cons 6 0 761984 489167 (by decide) (by decide) (const_rev_cons 5 4 76198 89167 (by decide) (by decide) (const_rev_cons 4 8 7619 9167 (by decide) (by decide) (const_rev_cons 3 9 761 167 (by decide) (by decide) (const_rev_cons 2 1 76 67 (by decide) (by decide) (const_rev_cons 1 6 7 7 (by decide) (by decide) (single_rev 7 (by decide))))))))),show paddedReverse 9 192047925=529740291 by exact const_rev_cons 8 5 19204792 29740291 (by decide) (by decide) (const_rev_cons 7 2 1920479 9740291 (by decide) (by decide) (const_rev_cons 6 9 192047 740291 (by decide) (by decide) (const_rev_cons 5 7 19204 40291 (by decide) (by decide) (const_rev_cons 4 4 1920 291 (by decide) (by decide) (const_rev_cons 3 0 192 291 (by decide) (by decide) (const_rev_cons 2 2 19 91 (by decide) (by decide) (const_rev_cons 1 9 1 1 (by decide) (by decide) (single_rev 1 (by decide)))))))))] at hr
  exact hr
theorem c3_rev_bal (j:Nat) : 9*reverse10 (c3 j)+6000000000=7384402509000000000*10^j+4767662619:=by
  rw [c3_rev]
  exact scaled_balance 9 820489167 6 0 9 529740291 j
theorem c3_safe (j:Nat) : ¬Palindrome (c3 j):=by
  intro hp
  change reverse10 (c3 j)=c3 j at hp
  exact (imbalance (10^j) (reverse10 (c3 j)) (c3 j) 7384402509000000000 6000000000 4767662619 1728431331000000000 6000000000 6857856252 5655971178000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (c3_rev_bal j) (c3_bal j)) hp
theorem c3_width (j:Nat) : 10^(j+17)≤c3 j ∧ c3 j<10^(j+18):=by
  have hf:=row_full 9 192047925 6 (j+0) 9 761984028 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 9 192047925 6 (j+0) 9 761984028)=j+18:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+18-1=j+17 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def d0 (j:Nat) := nrow 7 9204882 6 (j+3) 8 28840290
theorem d0_bal (j:Nat) : 9*d0 j+600000000=8284394400000000000*10^j+259562610:=by
  exact scaled_balance 7 9204882 6 3 8 28840290 j
theorem d0_rev (j:Nat) : reverse10 (d0 j)=nrow 8 9204882 6 (j+3) 7 2884029:=by
  have hr:=reverse_row 7 9204882 6 (j+3) 8 28840290 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 8 28840290=9204882 by exact const_rev_cons 7 0 2884029 9204882 (by decide) (by decide) (const_rev_cons 6 9 288402 204882 (by decide) (by decide) (const_rev_cons 5 2 28840 4882 (by decide) (by decide) (const_rev_cons 4 0 2884 4882 (by decide) (by decide) (const_rev_cons 3 4 288 882 (by decide) (by decide) (const_rev_cons 2 8 28 82 (by decide) (by decide) (const_rev_cons 1 8 2 2 (by decide) (by decide) (single_rev 2 (by decide)))))))),show paddedReverse 7 9204882=2884029 by exact const_rev_cons 6 2 920488 884029 (by decide) (by decide) (const_rev_cons 5 8 92048 84029 (by decide) (by decide) (const_rev_cons 4 8 9204 4029 (by decide) (by decide) (const_rev_cons 3 4 920 29 (by decide) (by decide) (const_rev_cons 2 0 92 29 (by decide) (by decide) (const_rev_cons 1 2 9 9 (by decide) (by decide) (single_rev 9 (by decide)))))))] at hr
  exact hr
theorem d0_rev_bal (j:Nat) : 9*reverse10 (d0 j)+60000000=828439440000000000*10^j+25956261:=by
  rw [d0_rev]
  exact scaled_balance 8 9204882 6 3 7 2884029 j
theorem d0_safe (j:Nat) : ¬Palindrome (d0 j):=by
  intro hp
  change reverse10 (d0 j)=d0 j at hp
  exact (imbalance (10^j) (d0 j) (reverse10 (d0 j)) 8284394400000000000 600000000 259562610 828439440000000000 60000000 25956261 7455954960000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (d0_bal j) (d0_rev_bal j)) hp.symm
theorem d0_width (j:Nat) : 10^(j+17)≤d0 j ∧ d0 j<10^(j+18):=by
  have hf:=row_full 7 9204882 6 (j+3) 8 28840290 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 7 9204882 6 (j+3) 8 28840290)=j+18:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+18-1=j+17 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

def d1 (j:Nat) := nrow 9 101253709 3 (j+1) 9 291724319
theorem d1_bal (j:Nat) : 9*d1 j+3000000000=9112833840000000000*10^j+2625518871:=by
  exact scaled_balance 9 101253709 3 1 9 291724319 j
theorem d1_rev (j:Nat) : reverse10 (d1 j)=nrow 9 913427192 3 (j+1) 9 907352101:=by
  have hr:=reverse_row 9 101253709 3 (j+1) 9 291724319 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 9 291724319=913427192 by exact const_rev_cons 8 9 29172431 13427192 (by decide) (by decide) (const_rev_cons 7 1 2917243 3427192 (by decide) (by decide) (const_rev_cons 6 3 291724 427192 (by decide) (by decide) (const_rev_cons 5 4 29172 27192 (by decide) (by decide) (const_rev_cons 4 2 2917 7192 (by decide) (by decide) (const_rev_cons 3 7 291 192 (by decide) (by decide) (const_rev_cons 2 1 29 92 (by decide) (by decide) (const_rev_cons 1 9 2 2 (by decide) (by decide) (single_rev 2 (by decide))))))))),show paddedReverse 9 101253709=907352101 by exact const_rev_cons 8 9 10125370 7352101 (by decide) (by decide) (const_rev_cons 7 0 1012537 7352101 (by decide) (by decide) (const_rev_cons 6 7 101253 352101 (by decide) (by decide) (const_rev_cons 5 3 10125 52101 (by decide) (by decide) (const_rev_cons 4 5 1012 2101 (by decide) (by decide) (const_rev_cons 3 2 101 101 (by decide) (by decide) (const_rev_cons 2 1 10 1 (by decide) (by decide) (const_rev_cons 1 0 1 1 (by decide) (by decide) (single_rev 1 (by decide)))))))))] at hr
  exact hr
theorem d1_rev_bal (j:Nat) : 9*reverse10 (d1 j)+3000000000=82208447310000000000*10^j+8166168909:=by
  rw [d1_rev]
  exact scaled_balance 9 913427192 3 1 9 907352101 j
theorem d1_safe (j:Nat) : ¬Palindrome (d1 j):=by
  intro hp
  change reverse10 (d1 j)=d1 j at hp
  exact (imbalance (10^j) (reverse10 (d1 j)) (d1 j) 82208447310000000000 3000000000 8166168909 9112833840000000000 3000000000 2625518871 73095613470000000000
    (Nat.pow_pos (by decide)) (by decide) (by decide) (d1_rev_bal j) (d1_bal j)) hp
theorem d1_width (j:Nat) : 10^(j+18)≤d1 j ∧ d1 j<10^(j+19):=by
  have hf:=row_full 9 101253709 3 (j+1) 9 291724319 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,hl,hh⟩:=hf
  have hw:width (row 9 101253709 3 (j+1) 9 291724319)=j+19:=by
    simp only [row,width,Nat.add_zero];omega
  rw [hw,show j+19-1=j+18 by omega] at hl
  rw [hw] at hh
  exact ⟨hl,hh⟩

theorem step_c1s (j:Nat) : step (c1s j)=c2 j:=by
  exact balance_step (10^j) (c1s j) (reverse10 (c1s j)) (c2 j)
    484058058000000000 600000000 839238516 385058157000000000 600000000 740238615 869116215000000000 300000000 679477131
    (by decide) (by decide) (c1s_bal j) (c1s_rev_bal j) (c2_bal j)

theorem step_c2 (j:Nat) : step (c2 j)=c3 j:=by
  exact balance_step (10^j) (c2 j) (reverse10 (c2 j)) (c3 j)
    869116215000000000 300000000 679477131 859315116000000000 300000000 778379121 1728431331000000000 6000000000 6857856252
    (by decide) (by decide) (c2_bal j) (c2_rev_bal j) (c3_bal j)

theorem step_c3 (j:Nat) : step (c3 j)=d1 j:=by
  exact balance_step (10^j) (c3 j) (reverse10 (c3 j)) (d1 j)
    1728431331000000000 6000000000 6857856252 7384402509000000000 6000000000 4767662619 9112833840000000000 3000000000 2625518871
    (by decide) (by decide) (c3_bal j) (c3_rev_bal j) (d1_bal j)

theorem step_d0 (j:Nat) : step (d0 j)=d1 j:=by
  exact balance_step (10^j) (d0 j) (reverse10 (d0 j)) (d1 j)
    8284394400000000000 600000000 259562610 828439440000000000 60000000 25956261 9112833840000000000 3000000000 2625518871
    (by decide) (by decide) (d0_bal j) (d0_rev_bal j) (d1_bal j)

theorem c1_shift (j:Nat) : c1 (j+1)=c1s j:=by rfl

theorem last_relay (j:Nat) :
    orbit (c0 (j+1)) 3=c3 j ∧ step (c3 j)=step (d0 j) ∧
    ¬Palindrome (c0 (j+1)) ∧ ¬Palindrome (c1 (j+1)) ∧
    ¬Palindrome (c2 j) ∧ ¬Palindrome (c3 j) ∧ ¬Palindrome (d0 j) ∧
    ¬Palindrome (d1 j):=by
  refine ⟨?_,?_,c0_safe _,c1_safe _,c2_safe j,c3_safe j,d0_safe j,d1_safe j⟩
  · simp only [orbit,step_c0,c1_shift,step_c1s,step_c2]
  · rw [step_c3,step_d0]

-- Directed connection from actual quotient11 phase to next quotient11 phase.
theorem nine_clock_return (j:Nat) : orbit (a1 (j+1)) 9=d1 j:=by
  simp only [orbit,step_a1,step_a2,step_b1,step_b2,step_b3,step_b4,c1_shift,step_c1s,step_c2,step_c3]

#print axioms last_relay
#print axioms nine_clock_return
#print axioms d0_width


theorem safe_nine (j i:Nat) (hi:i≤9) : ¬Palindrome (orbit (a1 (j+1)) i):=by
  have h:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9:=by omega
  rcases h with h|h|h|h|h|h|h|h|h|h <;> subst i
  · exact a1_safe _
  · simp only [orbit,step_a1];exact a2_safe _
  · simp only [orbit,step_a1,step_a2];exact b1_safe _
  · simp only [orbit,step_a1,step_a2,step_b1];exact b2_safe _
  · simp only [orbit,step_a1,step_a2,step_b1,step_b2];exact b3_safe _
  · simp only [orbit,step_a1,step_a2,step_b1,step_b2,step_b3];exact b4_safe _
  · simp only [orbit,step_a1,step_a2,step_b1,step_b2,step_b3,step_b4];exact c1_safe _
  · simp only [orbit,step_a1,step_a2,step_b1,step_b2,step_b3,step_b4,c1_shift,step_c1s];exact c2_safe _
  · simp only [orbit,step_a1,step_a2,step_b1,step_b2,step_b3,step_b4,c1_shift,step_c1s,step_c2];exact c3_safe _
  · rw [nine_clock_return];exact d1_safe _

theorem actual_full_relay (j:Nat) :
    0<a1 (j+1) ∧ (∀ i:Nat,i≤9→¬Palindrome (orbit (a1 (j+1)) i)) ∧
    orbit (a1 (j+1)) 9=d1 j ∧
    10^(j+14)≤a1 (j+1) ∧ a1 (j+1)<10^(j+15) ∧
    10^(j+18)≤d1 j ∧ d1 j<10^(j+19):=by
  have ha:=a1_width (j+1)
  have hd:=d1_width j
  have hpos:0<a1 (j+1):=Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) ha.1
  exact ⟨hpos,safe_nine j,nine_clock_return j,ha.1,ha.2,hd.1,hd.2⟩

#print axioms safe_nine
#print axioms actual_full_relay
end Fusion196.PalNineRoleRelay
