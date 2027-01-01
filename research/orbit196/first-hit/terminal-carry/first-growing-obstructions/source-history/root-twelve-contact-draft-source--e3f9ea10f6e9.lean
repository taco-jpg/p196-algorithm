import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunContact

/-!
Classify the remaining12 first-contact arm into four exact port families.
The SAME arbitrary even exit and complete prior word/actual conclusions
remain. Free carry bits remain free; no contact value is excluded.
The13/14 classifications are imported unchanged rather than reproved.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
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
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunExit
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunContact
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem twelve_contact_port_families
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2) (hbe : be<2)
    (hrH : SevenColumn.carry h bh=0) (hrG : SevenColumn.carry g bg=1)
    (hrF : SevenColumn.carry f bf=0) (hrE : SevenColumn.carry e be=0)
    (heH : h=SevenColumn.lowDigit 12 0+SevenColumn.lowDigit 12 bi)
    (heG : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (heF : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (heE : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (h=4 ∧ g=9 ∧ f=9 ∧ e=9 ∧
      bi=0 ∧ bh=0 ∧ bg=1 ∧ bf=0 ∧ be=0) ∨
    (h=4 ∧ g=10 ∧ bi=0 ∧ bh=1 ∧
      f=bg ∧ e=2*f+1+bf) ∨
    (h=5 ∧ g=11 ∧ bi=1 ∧ bh=0 ∧
      f=2+bg ∧ e=2*f+1+bf) ∨
    (h=5 ∧ g=12 ∧ f=4 ∧ e=9 ∧
      bi=1 ∧ bh=1 ∧ bg=0 ∧ bf=0 ∧ be=0) := by
  have hbi' : bi=0 ∨ bi=1 := by omega
  have hbh' : bh=0 ∨ bh=1 := by omega
  have hbg' : bg=0 ∨ bg=1 := by omega
  have hbf' : bf=0 ∨ bf=1 := by omega
  have hbe' : be=0 ∨ be=1 := by omega
  rcases hbi' with rfl|rfl <;> rcases hbh' with rfl|rfl <;>
    rcases hbg' with rfl|rfl <;> rcases hbf' with rfl|rfl <;>
    rcases hbe' with rfl|rfl <;>
    simp_all [SevenColumn.carry,SevenColumn.lowDigit]
  all_goals omega

theorem refine_fourteen_ten_nine_run_twelve_contact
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
      (∀ m, 16≤m → m<k → I m=9 ∧ H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9) ∧ k%2=0 ∧
    (I k=13 → H k=6 ∧ G k=14 ∧ F k=9 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=0 ∧
      DecimalDigits.carry H (L-(k+1))=1 ∧
      DecimalDigits.carry G (L-(k+1))=1 ∧
      DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0) ∧
    (I k=14 → H k=9 ∧ G k=9 ∧ F k=9 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=1 ∧
      DecimalDigits.carry H (L-(k+1))=0 ∧
      DecimalDigits.carry G (L-(k+1))=1 ∧
      DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0) ∧
    (I k=12 →
    (H k=4 ∧ G k=9 ∧ F k=9 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=0 ∧ DecimalDigits.carry H (L-(k+1))=0 ∧ DecimalDigits.carry G (L-(k+1))=1 ∧ DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0) ∨
    (H k=4 ∧ G k=10 ∧ DecimalDigits.carry I (L-(k+1))=0 ∧ DecimalDigits.carry H (L-(k+1))=1 ∧
      F k=DecimalDigits.carry G (L-(k+1)) ∧ E k=2*F k+1+DecimalDigits.carry F (L-(k+1))) ∨
    (H k=5 ∧ G k=11 ∧ DecimalDigits.carry I (L-(k+1))=1 ∧ DecimalDigits.carry H (L-(k+1))=0 ∧
      F k=2+DecimalDigits.carry G (L-(k+1)) ∧ E k=2*F k+1+DecimalDigits.carry F (L-(k+1))) ∨
    (H k=5 ∧ G k=12 ∧ F k=4 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=1 ∧ DecimalDigits.carry H (L-(k+1))=1 ∧ DecimalDigits.carry G (L-(k+1))=0 ∧ DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0))) := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨kept,hi14,hj14,hh14,hg14,hf14,he14,hi15,hh15,hg15,hf15,he15,
    hiR16,hhR16,hgR16,hfR16,heR16,h16L,hcases,
    k,hk0,hkL,hc,kil,khl,kgl,kfl,kir,khr,kgr,kfr,ker,all,even,contact13,contact14⟩ :=
    refine_fourteen_ten_nine_run_contact R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n history hi12 hi13
  have hk : k<L := by omega
  have hHr := (eThreeSevenFolded% reverse_frame) H L k base.admissible_H hk
  rw [khr] at hHr
  have hGr := (eThreeSevenFolded% reverse_frame) G L k base.admissible_G hk
  rw [kgr] at hGr
  have hFr := (eThreeSevenFolded% reverse_frame) F L k base.admissible_F hk
  rw [kfr] at hFr
  have hEr := (eThreeSevenFolded% reverse_frame) E L k base.admissible_E hk
  rw [ker] at hEr
  have hIH := (eThreeSevenFolded% nongrowing_emission) I L k
    base.admissible_I hk base.mode_I
  rw [base.map_IH k hk,kil] at hIH
  have hHG := (eThreeSevenFolded% nongrowing_emission) H L k
    base.admissible_H hk base.mode_H
  rw [base.map_HG k hk,khl] at hHG
  have hGF := (eThreeSevenFolded% nongrowing_emission) G L k
    base.admissible_G hk base.mode_G
  rw [base.map_GF k hk,kgl] at hGF
  have hFE := (eThreeSevenFolded% nongrowing_emission) F L k
    base.admissible_F hk base.mode_F
  rw [base.map_FE k hk,kfl] at hFE
  have contact12 : (I k=12 →
    (H k=4 ∧ G k=9 ∧ F k=9 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=0 ∧ DecimalDigits.carry H (L-(k+1))=0 ∧ DecimalDigits.carry G (L-(k+1))=1 ∧ DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0) ∨
    (H k=4 ∧ G k=10 ∧ DecimalDigits.carry I (L-(k+1))=0 ∧ DecimalDigits.carry H (L-(k+1))=1 ∧
      F k=DecimalDigits.carry G (L-(k+1)) ∧ E k=2*F k+1+DecimalDigits.carry F (L-(k+1))) ∨
    (H k=5 ∧ G k=11 ∧ DecimalDigits.carry I (L-(k+1))=1 ∧ DecimalDigits.carry H (L-(k+1))=0 ∧
      F k=2+DecimalDigits.carry G (L-(k+1)) ∧ E k=2*F k+1+DecimalDigits.carry F (L-(k+1))) ∨
    (H k=5 ∧ G k=12 ∧ F k=4 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=1 ∧ DecimalDigits.carry H (L-(k+1))=1 ∧ DecimalDigits.carry G (L-(k+1))=0 ∧ DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0)) := by
    intro hi
    have he := hIH
    rw [hi] at he
    exact twelve_contact_port_families (H k) (G k) (F k) (E k)
      (DecimalDigits.carry I (L-(k+1))) (DecimalDigits.carry H (L-(k+1)))
      (DecimalDigits.carry G (L-(k+1))) (DecimalDigits.carry F (L-(k+1)))
      (DecimalDigits.carry E (L-(k+1)))
      ((eThreeSevenFolded% port_bit) I L (k+1) base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L (k+1) base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L (k+1) base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L (k+1) base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L (k+1) base.admissible_E)
      hHr hGr hFr hEr he hHG hGF hFE
  exact ⟨kept,hi14,hj14,hh14,hg14,hf14,he14,hi15,hh15,hg15,hf15,he15,
    hiR16,hhR16,hgR16,hfR16,heR16,h16L,hcases,
    k,hk0,hkL,hc,kil,khl,kgl,kfl,kir,khr,kgr,kfr,ker,all,even,contact13,contact14,contact12⟩

theorem actual_fourteen_ten_nine_run_twelve_contact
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
      (∀ m, 16≤m → m<k → (columnSum i L) m=9 ∧ (columnSum h L) m=9 ∧ (columnSum g L) m=9 ∧ (columnSum f L) m=9 ∧ (columnSum e L) m=9) ∧ k%2=0 ∧
    ((columnSum i L) k=13 → (columnSum h L) k=6 ∧ (columnSum g L) k=14 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=14 → (columnSum h L) k=9 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=12 →
    ((columnSum h L) k=4 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∨
    ((columnSum h L) k=4 ∧ (columnSum g L) k=10 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      (columnSum f L) k=DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=11 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      (columnSum f L) k=2+DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=12 ∧ (columnSum f L) k=4 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0))) := by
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
  have result := refine_fourteen_ten_nine_run_twelve_contact R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_kept,hi14,_hj14,_hh14,_hg14,_hf14,_he14,hi15,
    _hh15,_hg15,_hf15,_he15,_hiR16,_hhR16,_hgR16,_hfR16,_heR16,h16L,hcases,exit⟩ := result
  exact ⟨saved,hi14,hi15,h16L,hcases,exit⟩

end Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact

#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.refine_fourteen_ten_nine_run_twelve_contact
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.actual_fourteen_ten_nine_run_twelve_contact
