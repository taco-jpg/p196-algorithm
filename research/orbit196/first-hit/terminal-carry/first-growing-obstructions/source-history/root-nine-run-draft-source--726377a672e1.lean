import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenSixteenth

/-!
The SAME selected actual history has a first exit from its common five-row
nine interval. An arbitrary finite nine run is handled by induction, with
all carry ports preserved. The first exit is 12,13 or14 strictly before
the terminal column. This is an all-length conditional branch reduction.
Prior scalar proofs, the existing width argument and actual-history
extraction are reused with attribution and no independent arithmetic credit.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunExit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenFifteenth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenSixteenth
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def NinePorts (L k : Nat) (I H G F E : Nat → Nat) : Prop :=
  DecimalDigits.carry I k=0 ∧ DecimalDigits.carry H k=1 ∧
  DecimalDigits.carry G k=0 ∧ DecimalDigits.carry F k=1 ∧
  DecimalDigits.carry I (L-k)=1 ∧ DecimalDigits.carry H (L-k)=0 ∧
  DecimalDigits.carry G (L-k)=1 ∧ DecimalDigits.carry F (L-k)=0 ∧
  DecimalDigits.carry E (L-k)=0

macro "nineRunPrevious%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenSixteenth
    (`Actual196FirstGrowingFifteenEThreeTwelveFourteenTenSixteenth ++ n.getId)))

private theorem wire_values
    {L N M V v : Nat} {I H G F E A P C : Nat → Nat}
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (k : Nat) (hk : k<L) (ports : NinePorts L k I H G F E) :
    I k=9 ∨ I k=12 ∨ I k=13 ∨ I k=14 := by
  obtain ⟨hil,hhl,_hgl,_hfl,hir,hhr,hgr,_hfr,_her⟩ := ports
  have ri := (eThreeSevenFolded% reverse_frame) I L k base.admissible_I hk
  rw [hir] at ri
  have rh := (eThreeSevenFolded% reverse_frame) H L k base.admissible_H hk
  rw [hhr] at rh
  have rg := (eThreeSevenFolded% reverse_frame) G L k base.admissible_G hk
  rw [hgr] at rg
  have ih := (eThreeSevenFolded% nongrowing_emission) I L k
    base.admissible_I hk base.mode_I
  rw [base.map_IH k hk,hil] at ih
  have hg := (eThreeSevenFolded% nongrowing_emission) H L k
    base.admissible_H hk base.mode_H
  rw [base.map_HG k hk,hhl] at hg
  exact (nineRunPrevious% stable_incoming_values) (I k) (H k) (G k)
    (DecimalDigits.carry I (L-(k+1))) (DecimalDigits.carry H (L-(k+1)))
    (DecimalDigits.carry G (L-(k+1))) (base.admissible_I.2.2.1 k hk)
    ((eThreeSevenFolded% port_bit) I L (k+1) base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L (k+1) base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L (k+1) base.admissible_G)
    ri rh rg ih hg

private theorem wire_step
    {L N M V v : Nat} {I H G F E A P C : Nat → Nat}
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (k : Nat) (hk : k<L) (ports : NinePorts L k I H G F E)
    (hi : I k=9) :
    H k=9 ∧ G k=9 ∧ F k=9 ∧ E k=9 ∧ NinePorts L (k+1) I H G F E := by
  obtain ⟨hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her⟩ := ports
  have hin : DecimalDigits.carry I (L-(k+1))=1 := by
    have hr := (eThreeSevenFolded% reverse_frame) I L k base.admissible_I hk
    rw [hi,hir] at hr
    have hb := (eThreeSevenFolded% port_bit) I L (k+1) base.admissible_I
    unfold SevenColumn.carry at hr
    omega
  have hh : H k=9 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) I L k
      base.admissible_I hk base.mode_I
    rw [base.map_IH k hk,hi,hil,hin] at hm
    unfold SevenColumn.lowDigit at hm
    omega
  have hhn : DecimalDigits.carry H (L-(k+1))=0 := by
    have hr := (eThreeSevenFolded% reverse_frame) H L k base.admissible_H hk
    rw [hh,hhr] at hr
    have hb := (eThreeSevenFolded% port_bit) H L (k+1) base.admissible_H
    unfold SevenColumn.carry at hr
    omega
  have hg : G k=9 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) H L k
      base.admissible_H hk base.mode_H
    rw [base.map_HG k hk,hh,hhl,hhn] at hm
    unfold SevenColumn.lowDigit at hm
    omega
  have hgn : DecimalDigits.carry G (L-(k+1))=1 := by
    have hr := (eThreeSevenFolded% reverse_frame) G L k base.admissible_G hk
    rw [hg,hgr] at hr
    have hb := (eThreeSevenFolded% port_bit) G L (k+1) base.admissible_G
    unfold SevenColumn.carry at hr
    omega
  have hf : F k=9 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) G L k
      base.admissible_G hk base.mode_G
    rw [base.map_GF k hk,hg,hgl,hgn] at hm
    unfold SevenColumn.lowDigit at hm
    omega
  have hfn : DecimalDigits.carry F (L-(k+1))=0 := by
    have hr := (eThreeSevenFolded% reverse_frame) F L k base.admissible_F hk
    rw [hf,hfr] at hr
    have hb := (eThreeSevenFolded% port_bit) F L (k+1) base.admissible_F
    unfold SevenColumn.carry at hr
    omega
  have he : E k=9 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) F L k
      base.admissible_F hk base.mode_F
    rw [base.map_FE k hk,hf,hfl,hfn] at hm
    unfold SevenColumn.lowDigit at hm
    omega
  have hen : DecimalDigits.carry E (L-(k+1))=0 := by
    have hr := (eThreeSevenFolded% reverse_frame) E L k base.admissible_E hk
    rw [he,her] at hr
    have hb := (eThreeSevenFolded% port_bit) E L (k+1) base.admissible_E
    unfold SevenColumn.carry at hr
    omega
  refine ⟨hh,hg,hf,he,?_,?_,?_,?_,hin,hhn,hgn,hfn,hen⟩
  · change SevenColumn.carry (I k) (DecimalDigits.carry I k)=0
    rw [hi,hil]
    rfl
  · change SevenColumn.carry (H k) (DecimalDigits.carry H k)=1
    rw [hh,hhl]
    rfl
  · change SevenColumn.carry (G k) (DecimalDigits.carry G k)=0
    rw [hg,hgl]
    rfl
  · change SevenColumn.carry (F k) (DecimalDigits.carry F k)=1
    rw [hf,hfl]
    rfl

private theorem finite_nine_exit
    {L N M V v : Nat} {I H G F E A P C : Nat → Nat}
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (n : Nat) :
    ∀ k, k+n<L → NinePorts L k I H G F E → I (k+n)≠9 →
      ∃ j, k≤j ∧ j≤k+n ∧ 12≤I j ∧ I j≤14 ∧
        NinePorts L j I H G F E ∧
        (∀ m, k≤m → m<j → I m=9 ∧ H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9) := by
  induction n with
  | zero =>
      intro k hk ports ht
      simp only [Nat.add_zero] at hk ht ⊢
      have hb : 12≤I k ∧ I k≤14 := by
        have hv := wire_values base k hk ports
        rcases hv with h9|h12|h13|h14 <;> omega
      refine ⟨k,by omega,by omega,hb.1,hb.2,ports,?_⟩
      intro m hm0 hm1
      omega
  | succ n ih =>
      intro k hk ports ht
      have hk0 : k<L := by omega
      by_cases hi : I k=9
      · obtain ⟨hh,hg,hf,he,nextPorts⟩ := wire_step base k hk0 ports hi
        have hindex : k+1+n=k+Nat.succ n := by omega
        have hterminal : I (k+1+n)≠9 := by
          rw [hindex]
          exact ht
        obtain ⟨j,hj0,hj1,hlo,hup,atj,all⟩ :=
          ih (k+1) (by omega) nextPorts hterminal
        refine ⟨j,by omega,by omega,hlo,hup,atj,?_⟩
        intro m hm0 hmj
        by_cases hm : m=k
        · rw [hm]
          exact ⟨hi,hh,hg,hf,he⟩
        · exact all m (by omega) hmj
      · have hb : 12≤I k ∧ I k≤14 := by
          have hv := wire_values base k hk0 ports
          rcases hv with h9|h12|h13|h14 <;> omega
        refine ⟨k,by omega,by omega,hb.1,hb.2,ports,?_⟩
        intro m hm0 hmj
        omega

theorem refine_fourteen_ten_nine_run_exit
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    I 14=5 ∧ j 14=10 ∧ H 14=12 ∧ G 14=4 ∧ F 14=9 ∧ E 14=9 ∧
    I 15=9 ∧ H 15=9 ∧ G 15=9 ∧ F 15=9 ∧ E 15=9 ∧
    DecimalDigits.carry I (L-16)=1 ∧ DecimalDigits.carry H (L-16)=0 ∧
    DecimalDigits.carry G (L-16)=1 ∧ DecimalDigits.carry F (L-16)=0 ∧
    DecimalDigits.carry E (L-16)=0 ∧
    16<L ∧ (I 16=9 ∨ I 16=12 ∨ I 16=13 ∨ I 16=14) ∧
    (∃ k, 16≤k ∧ k+1<L ∧ (I k=12 ∨ I k=13 ∨ I k=14) ∧
      DecimalDigits.carry I k=0 ∧ DecimalDigits.carry H k=1 ∧ DecimalDigits.carry G k=0 ∧ DecimalDigits.carry F k=1 ∧
      DecimalDigits.carry I (L-k)=1 ∧ DecimalDigits.carry H (L-k)=0 ∧
      DecimalDigits.carry G (L-k)=1 ∧ DecimalDigits.carry F (L-k)=0 ∧ DecimalDigits.carry E (L-k)=0 ∧
      (∀ m, 16≤m → m<k → I m=9 ∧ H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9)) := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨kept,hi14,hj14,hh14,hg14,hf14,he14,hi15,hh15,hg15,hf15,he15,
    hiR16,hhR16,hgR16,hfR16,heR16,h16L,hcases⟩ :=
    refine_fourteen_ten_sixteenth R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n history hi12 hi13
  have h15L : 15<L := by omega
  have hil16 : DecimalDigits.carry I 16=0 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) I L 15
      base.admissible_I h15L base.mode_I
    simp only [Nat.reduceAdd] at hm
    rw [base.map_IH 15 h15L,hi15,hh15,hiR16] at hm
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 15 (by omega)
    have heq := (nineRunPrevious% nine_lower_balance) (DecimalDigits.carry I 15) 1
      (by omega) (by decide) hm
    change SevenColumn.carry (I 15) (DecimalDigits.carry I 15)=0
    rw [hi15]
    omega
  have hhl16 : DecimalDigits.carry H 16=1 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) H L 15
      base.admissible_H h15L base.mode_H
    simp only [Nat.reduceAdd] at hm
    rw [base.map_HG 15 h15L,hh15,hg15,hhR16] at hm
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 15 (by omega)
    have heq := (nineRunPrevious% nine_lower_balance) (DecimalDigits.carry H 15) 0
      (by omega) (by decide) hm
    change SevenColumn.carry (H 15) (DecimalDigits.carry H 15)=1
    rw [hh15]
    omega
  have hgl16 : DecimalDigits.carry G 16=0 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) G L 15
      base.admissible_G h15L base.mode_G
    simp only [Nat.reduceAdd] at hm
    rw [base.map_GF 15 h15L,hg15,hf15,hgR16] at hm
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 15 (by omega)
    have heq := (nineRunPrevious% nine_lower_balance) (DecimalDigits.carry G 15) 1
      (by omega) (by decide) hm
    change SevenColumn.carry (G 15) (DecimalDigits.carry G 15)=0
    rw [hg15]
    omega
  have hfl16 : DecimalDigits.carry F 16=1 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) F L 15
      base.admissible_F h15L base.mode_F
    simp only [Nat.reduceAdd] at hm
    rw [base.map_FE 15 h15L,hf15,he15,hfR16] at hm
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 15 (by omega)
    have heq := (nineRunPrevious% nine_lower_balance) (DecimalDigits.carry F 15) 0
      (by omega) (by decide) hm
    change SevenColumn.carry (F 15) (DecimalDigits.carry F 15)=1
    rw [hf15]
    omega
  have startPorts : NinePorts L 16 I H G F E :=
    ⟨hil16,hhl16,hgl16,hfl16,hiR16,hhR16,hgR16,hfR16,heR16⟩
  have hj0 : j 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
  have htop : extended j S S=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,incoming.grow_j]
  have hhead := folded_emission_overflow j S 0
    incoming.j_admissible.1 incoming.grow_j
  rw [incoming.map_ji 0 (by omega),hj0,
    show DecimalDigits.carry j 0=0 from rfl] at hhead
  change I 0=(10+0)%10+extended j S S at hhead
  rw [htop] at hhead
  have hi0 : I 0=1 := hhead
  have reflection := base.admissible_I.2.2.2.1 0 base.admissible_I.1
  simp only [Nat.sub_zero] at reflection
  have hlast : I (L-1)=1 := by
    rw [←reflection,hi0]
  have hindex : 16+(L-1-16)=L-1 := by omega
  have hterminal : I (16+(L-1-16))≠9 := by
    rw [hindex,hlast]
    decide
  obtain ⟨k,hk0,hk1,hlo,hup,contactPorts,all⟩ :=
    finite_nine_exit base (L-1-16) 16 (by omega) startPorts hterminal
  have hnotlast : k≠L-1 := by
    intro heq
    rw [heq,hlast] at hlo
    omega
  have hkL : k+1<L := by omega
  have hc : I k=12 ∨ I k=13 ∨ I k=14 := by omega
  obtain ⟨kil,khl,kgl,kfl,kir,khr,kgr,kfr,ker⟩ := contactPorts
  exact ⟨kept,hi14,hj14,hh14,hg14,hf14,he14,hi15,hh15,hg15,hf15,he15,
    hiR16,hhR16,hgR16,hfR16,heR16,h16L,hcases,
    k,hk0,hkL,hc,kil,khl,kgl,kfl,kir,khr,kgr,kfr,ker,all⟩

theorem actual_fourteen_ten_nine_run_exit
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧ columnSum i L 14=5 ∧ columnSum i L 15=9 ∧
    16<L ∧ (columnSum i L 16=9 ∨ columnSum i L 16=12 ∨
      columnSum i L 16=13 ∨ columnSum i L 16=14) ∧
    (∃ k, 16≤k ∧ k+1<L ∧ ((columnSum i L) k=12 ∨ (columnSum i L) k=13 ∨ (columnSum i L) k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧ DecimalDigits.carry (columnSum h L) k=1 ∧ DecimalDigits.carry (columnSum g L) k=0 ∧ DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧ DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=1 ∧ DecimalDigits.carry (columnSum f L) (L-k)=0 ∧ DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 16≤m → m<k → (columnSum i L) m=9 ∧ (columnSum h L) m=9 ∧ (columnSum g L) m=9 ∧ (columnSum f L) m=9 ∧ (columnSum e L) m=9)) := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have result := refine_fourteen_ten_nine_run_exit R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_kept,hi14,_hj14,_hh14,_hg14,_hf14,_he14,hi15,
    _hh15,_hg15,_hf15,_he15,_hiR16,_hhR16,_hgR16,_hfR16,_heR16,h16L,hcases,exit⟩ := result
  exact ⟨saved,hi14,hi15,h16L,hcases,exit⟩

end Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunExit

#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunExit.refine_fourteen_ten_nine_run_exit
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunExit.actual_fourteen_ten_nine_run_exit
