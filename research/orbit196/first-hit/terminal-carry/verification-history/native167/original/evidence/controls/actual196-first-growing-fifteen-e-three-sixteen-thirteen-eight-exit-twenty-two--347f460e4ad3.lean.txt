import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree

/-!
Remove the SAME post-contact exit23. The exact incoming J source is tracked
through the retained 19..22 nine interval. The F=9 source-nine alternative
is preserved; it supplies the existing original-time positive-cell callback.
All old records and maps remain. The remaining post-run exits19..22 stay open.
Accepted balance/width/scaffold and the full prior callback receive no new
generic proof credit. No earlier GrowingLow or shifted FirstHit is used.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit
open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem post_ten_split
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit 10 0+SevenColumn.lowDigit 10 bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (f=9 ∧ e=9 ∧ bf=0 ∧ be=0) ∨
    (h=0 ∧ g=1 ∧ f≤4 ∧ bi=0 ∧ bh=0 ∧ (bg=1 → bf=0)) := by
  have hfsmall : f+bf<10 := by
    unfold SevenColumn.carry at rf
    omega
  have hesmall : e+be<10 := by
    unfold SevenColumn.carry at re
    omega
  have bitI : bi=0 ∨ bi=1 := by omega
  have bitH : bh=0 ∨ bh=1 := by omega
  rcases bitI with hzero | hone
  · subst bi
    change h=0 at ih
    subst h
    have hmodH : SevenColumn.lowDigit 0 bh=bh := by
      simpa only [SevenColumn.lowDigit, Nat.zero_add] using
        (Nat.mod_eq_of_lt (show bh<10 by omega))
    rw [hmodH] at hg
    change g=1+bh at hg
    rcases bitH with hzero | hone
    · subst bh
      have hg1 : g=1 := by omega
      subst g
      have hmodG : SevenColumn.lowDigit 1 bg=1+bg :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmodG] at gf
      change f=2+(1+bg) at gf
      have hf4 : f≤4 := by omega
      right
      refine ⟨rfl,rfl,hf4,rfl,rfl,?_⟩
      intro hbg1
      have hf4eq : f=4 := by omega
      have hmodF : SevenColumn.lowDigit f bf=f+bf :=
        Nat.mod_eq_of_lt hfsmall
      rw [hmodF,hf4eq] at fe
      change e=5+(4+bf) at fe
      omega
    · subst bh
      have hg2 : g=2 := by omega
      subst g
      have hmodG : SevenColumn.lowDigit 2 bg=2+bg :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmodG] at gf
      change f=3+(2+bg) at gf
      have hmodF1 : SevenColumn.lowDigit f 1=f+1 :=
        Nat.mod_eq_of_lt (by omega)
      have hmodF : SevenColumn.lowDigit f bf=f+bf :=
        Nat.mod_eq_of_lt hfsmall
      rw [hmodF1,hmodF] at fe
      omega
  · subst bi
    change h=1 at ih
    subst h
    have hmodH : SevenColumn.lowDigit 1 bh=1+bh :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmodH] at hg
    change g=2+(1+bh) at hg
    rcases bitH with hzero | hone
    · subst bh
      have hg3 : g=3 := by omega
      subst g
      have hmodG : SevenColumn.lowDigit 3 bg=3+bg :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmodG] at gf
      change f=4+(3+bg) at gf
      have hmodF1 : SevenColumn.lowDigit f 1=f+1 :=
        Nat.mod_eq_of_lt (by omega)
      have hmodF : SevenColumn.lowDigit f bf=f+bf :=
        Nat.mod_eq_of_lt hfsmall
      rw [hmodF1,hmodF] at fe
      omega
    · subst bh
      have hg4 : g=4 := by omega
      subst g
      have hmodG : SevenColumn.lowDigit 4 bg=4+bg :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmodG] at gf
      change f=5+(4+bg) at gf
      have hf9 : f=9 := by omega
      have hbf0 : bf=0 := by omega
      have he9 : e=9 := by
        rw [hf9,hbf0] at fe
        exact fe
      have hbe0 : be=0 := by omega
      exact Or.inl ⟨hf9,he9,hbf0,hbe0⟩

private theorem post_ten_small_next
    (i h g f a b c d bg bf : Nat)
    (hc : c<2)
    (ri : SevenColumn.carry i a=0)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=bg)
    (rf : SevenColumn.carry f d=bf)
    (hlink : bg=1 → bf=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g c) :
    i≤4 := by
  have hismall : i+a<10 := by
    unfold SevenColumn.carry at ri
    omega
  have hhsmall : h+b<10 := by
    unfold SevenColumn.carry at rh
    omega
  by_cases hi9 : i=9
  · subst i
    have ha0 : a=0 := by omega
    have hh9 : h=9 := by
      rw [ha0] at ih
      exact ih
    have hb0 : b=0 := by omega
    have hg18 : g=18 := by
      rw [hh9,hb0] at hg
      exact hg
    have hbg1 : bg=1 := by
      rw [hg18] at rg
      unfold SevenColumn.carry at rg
      omega
    have hbf0 := hlink hbg1
    have hmodG : SevenColumn.lowDigit 18 c=8+c := by
      have hbit : c=0 ∨ c=1 := by omega
      rcases hbit with hz | ho
      · subst c
        decide +kernel
      · subst c
        decide +kernel
    rw [hg18,hmodG] at gf
    change f=8+(8+c) at gf
    rw [hbf0] at rf
    unfold SevenColumn.carry at rf
    omega
  · have hi8 : i≤8 := by omega
    have hmodI1 : SevenColumn.lowDigit i 1=i+1 :=
      Nat.mod_eq_of_lt (by omega)
    have hmodI : SevenColumn.lowDigit i a=i+a :=
      Nat.mod_eq_of_lt hismall
    rw [hmodI1,hmodI] at ih
    omega

private theorem tracked_growing_step
    (S L k A B p : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ i, i<L → nextColumns j S i=I i)
    (hmode : DecimalDigits.carry j S=1)
    (hk0 : 0<k) (hk : k<S)
    (hA1 : 1≤A) (hA8 : A≤8) (hB1 : 1≤B) (hB8 : B≤8)
    (hp : p<2)
    (hprevious : j (k-1)=A+9*p)
    (hlower : DecimalDigits.carry j k=p)
    (hvalue : I k=A+B) :
    j k=B+9*DecimalDigits.carry j (S-k) ∧
      DecimalDigits.carry j (k+1)=DecimalDigits.carry j (S-k) := by
  have hz := (eThreeSevenFolded% port_bit) j S k hj
  have hr := (eThreeSevenFolded% port_bit) j S (k+1) hj
  have hbound : j k<19 := by
    have hb := hj.2.2.1 k hk
    omega
  have hpreviousReverse :
      SevenColumn.carry (A+9*p) (DecimalDigits.carry j (S-k))=p := by
    have hbit : p=0 ∨ p=1 := by omega
    rcases hbit with hz0 | hz1
    · subst p
      unfold SevenColumn.carry
      omega
    · subst p
      unfold SevenColumn.carry
      omega
  have he := (eThreeSevenFolded% growing_emission) j S k hj hk hk0 hmode
  rw [hmap k (by omega),hvalue,hprevious,hlower] at he
  have hreverse := (eThreeSevenFolded% reverse_frame) j S k hj hk
  obtain ⟨hsource,hcarry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      A B p (j k) (DecimalDigits.carry j (S-k))
      (DecimalDigits.carry j (S-(k+1)))
      hB1 hB8 hp hbound hz hr hpreviousReverse he hreverse
  refine ⟨hsource,?_⟩
  change SevenColumn.carry (j k) (DecimalDigits.carry j k)=_
  rw [hlower]
  exact hcarry

private theorem one_ten_source
    (p U z r : Nat)
    (hp : p<2) (hU : U<19) (hz : z<2) (hr : r<2)
    (he : 10=SevenColumn.lowDigit U p+SevenColumn.lowDigit (1+9*p) z)
    (hreverse : SevenColumn.carry U r=z) :
    U=9+9*z ∧ SevenColumn.carry U p=z := by
  have hp' : p=0 ∨ p=1 := by omega
  have hz' : z=0 ∨ z=1 := by omega
  have hr' : r=0 ∨ r=1 := by omega
  rcases hp' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;>
    rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    constructor <;> omega

private theorem middle_ten_at_twenty_three_next_high
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hwide : 25<L)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=8) (hi23 : I 23=10)
    (run : ∀ m, 19≤m → m<23 → I m=9) :
    8≤I 24 := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have hSL := incoming.width_ji
  have h24S : 24<S := by omega
  have first := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,hi15,_tail⟩ := first
  have next := refine_sixteen_thirteen_next
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨_hh17,_hg17,_hf17,_he17,_hir18,_hhr18,_hgr18,_hfr18,_her18,
    hi18,_following⟩ := next.2.2 hi17
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1
      14 (by omega)
    unfold SevenColumn.carry
    omega
  obtain ⟨hj15,hjl16⟩ := tracked_growing_step S L 15 1 8
    1 j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    hj14 hjl15 hi15
  obtain ⟨hj16,hjl17⟩ := tracked_growing_step S L 16 8 5
    (DecimalDigits.carry j (S-15)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible)
    hj15 hjl16 hi16
  obtain ⟨hj17,hjl18⟩ := tracked_growing_step S L 17 5 3
    (DecimalDigits.carry j (S-16)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible)
    hj16 hjl17 hi17
  obtain ⟨hj18,hjl19⟩ := tracked_growing_step S L 18 3 1
    (DecimalDigits.carry j (S-17)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible)
    hj17 hjl18 hi18
  obtain ⟨hj19,hjl20⟩ := tracked_growing_step S L 19 1 8
    (DecimalDigits.carry j (S-18)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible)
    hj18 hjl19 (run 19 (by decide) (by decide))
  obtain ⟨hj20,hjl21⟩ := tracked_growing_step S L 20 8 1
    (DecimalDigits.carry j (S-19)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible)
    hj19 hjl20 (run 20 (by decide) (by decide))
  obtain ⟨hj21,hjl22⟩ := tracked_growing_step S L 21 1 8
    (DecimalDigits.carry j (S-20)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible)
    hj20 hjl21 (run 21 (by decide) (by decide))
  obtain ⟨hj22,hjl23⟩ := tracked_growing_step S L 22 8 1
    (DecimalDigits.carry j (S-21)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 21 incoming.j_admissible)
    hj21 hjl22 (run 22 (by decide) (by decide))
  have h23S : 23<S := by omega
  have hJI23 := (eThreeSevenFolded% growing_emission) j S 23
    incoming.j_admissible h23S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI23
  rw [incoming.map_ji 23 (by omega),hi23,hjl23,hj22] at hJI23
  have hJr23 := (eThreeSevenFolded% reverse_frame) j S 23
    incoming.j_admissible h23S
  simp only [Nat.reduceAdd] at hJr23
  have hj23bound : j 23<19 := by
    have hb := incoming.j_admissible.2.2.1 23 h23S
    omega
  have hb22 := (eThreeSevenFolded% port_bit) j S 22 incoming.j_admissible
  have hb23 := (eThreeSevenFolded% port_bit) j S 23 incoming.j_admissible
  have hb24 := (eThreeSevenFolded% port_bit) j S 24 incoming.j_admissible
  obtain ⟨hj23,hj23carry⟩ := one_ten_source
    (DecimalDigits.carry j (S-22)) (j 23)
    (DecimalDigits.carry j (S-23)) (DecimalDigits.carry j (S-24))
    hb22 hj23bound hb23 hb24 hJI23 hJr23
  have hjl24 : DecimalDigits.carry j 24=DecimalDigits.carry j (S-23) := by
    change SevenColumn.carry (j 23) (DecimalDigits.carry j 23)=_
    rw [hjl23]
    exact hj23carry
  have hJI24 := (eThreeSevenFolded% growing_emission) j S 24
    incoming.j_admissible h24S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI24
  rw [incoming.map_ji 24 (by omega),hjl24,hj23] at hJI24
  rw [hj23] at hJr23
  have hbound := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    9 (DecimalDigits.carry j (S-23)) (I 24) (j 24)
    (DecimalDigits.carry j (S-24)) hb23 hb24 hJr23 hJI24
  omega

theorem original_sixteen_thirteen_eight_exit_twenty_two
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=8) :
    OriginalNineRunTwentySixExcludedHistory W t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum e L 16=9 ∧ columnSum e L 17=9 ∧ columnSum e L 18=9 ∧
    ∃ k, 19≤k ∧ k≤22 ∧ k+1<L ∧
      (columnSum i L k=10 ∨ columnSum i L k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧
      DecimalDigits.carry (columnSum h L) k=1 ∧
      DecimalDigits.carry (columnSum g L) k=1 ∧
      DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 19≤m → m<k →
        columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
        columnSum f L m=9 ∧ columnSum e L m=9 ∧
        DecimalDigits.carry (columnSum e L) (L-m)=0)
      ∧ (columnSum i L k=14 → k≤22) := by
  have old := original_sixteen_thirteen_eight_fourteen_before_twenty_three
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk23,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,hfourteenBefore⟩ := old
  have hk22 : k≤22 := by
    by_cases hsmall : k≤22
    · exact hsmall
    · have hk : k=23 := by omega
      subst k
      have hi23 : columnSum i L 23=10 := by
        rcases hvalues with hten | hfourteen
        · exact hten
        · have bad := hfourteenBefore hfourteen
          omega
      have witnesses := kept.2
      obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
        _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
        _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
        r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
        _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := witnesses
      have base := ports.previous_remaining.previous.previous.1
      have hL25 : 25<L := by
        by_cases hwide : 25<L
        · exact hwide
        · have hL : L=25 := by omega
          have reflected := base.admissible_I.2.2.2.1 8 (by omega)
          have hindex : L-1-8=16 := by omega
          rw [hindex,hi8,hi16] at reflected
          omega
      have twelve := refine_fifteen_e_three_twelve_seven_twelfth
        R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
      have high := middle_ten_at_twenty_three_next_high
        R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n twelve
        hL25 hi12 hi13 hi16 hi17 hi23
        (fun m hm19 hm23 => (run m hm19 hm23).1)
      have h23L : 23<L := by omega
      have h24L : 24<L := by omega
      have hFr := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 23
        base.admissible_F h23L
      have hEr := (eThreeSevenFolded% reverse_frame) (columnSum e L) L 23
        base.admissible_E h23L
      simp only [Nat.reduceAdd] at hFr hEr
      rw [hfr] at hFr
      rw [her] at hEr
      have hIH := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 23
        base.admissible_I h23L base.mode_I
      have hHG := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 23
        base.admissible_H h23L base.mode_H
      have hGF := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 23
        base.admissible_G h23L base.mode_G
      have hFE := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 23
        base.admissible_F h23L base.mode_F
      simp only [Nat.reduceAdd] at hIH hHG hGF hFE
      rw [base.map_IH 23 h23L,hil,hi23] at hIH
      rw [base.map_HG 23 h23L,hhl] at hHG
      rw [base.map_GF 23 h23L,hgl] at hGF
      rw [base.map_FE 23 h23L,hfl] at hFE
      have split := post_ten_split
        (columnSum h L 23) (columnSum g L 23) (columnSum f L 23) (columnSum e L 23)
        (DecimalDigits.carry (columnSum i L) (L-24))
        (DecimalDigits.carry (columnSum h L) (L-24))
        (DecimalDigits.carry (columnSum g L) (L-24))
        (DecimalDigits.carry (columnSum f L) (L-24))
        (DecimalDigits.carry (columnSum e L) (L-24))
        ((eThreeSevenFolded% port_bit) (columnSum i L) L 24 base.admissible_I)
        ((eThreeSevenFolded% port_bit) (columnSum h L) L 24 base.admissible_H)
        ((eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G)
        hFr hEr hIH hHG hGF hFE
      rcases split with big | small
      · obtain ⟨hF9,hE23,hFback,hEback⟩ := big
        have hpositive : 1≤columnSum e L 24 :=
          (postExitContact% following_contact_positive)
            (columnSum f L) (columnSum e L) L 23
            base.admissible_F base.mode_F base.map_FE (by omega)
            hF9 hfl hFback
        have interval : ∀ m, 16≤m → m<24 → columnSum e L m=9 := by
          intro m hm hm24
          by_cases h16 : m=16
          · simpa only [h16] using he16
          by_cases h17 : m=17
          · simpa only [h17] using he17
          by_cases h18 : m=18
          · simpa only [h18] using he18
          by_cases h23 : m=23
          · simpa only [h23] using hE23
          exact (run m (by omega) (by omega)).2.2.2.2.1
        exact False.elim
          ((postExitTwentyFour% original_twenty_four_positive_exit_impossible)
            tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
            segment0 frame time0 kept hi7 hi8 hi9 hi12 hi13 hL25
            interval hpositive hEback)
      · obtain ⟨hH0,hG1,_hFsmall,hIback,hHback,hlink⟩ := small
        have hil24 : DecimalDigits.carry (columnSum i L) 24=1 := by
          change SevenColumn.carry (columnSum i L 23)
            (DecimalDigits.carry (columnSum i L) 23)=1
          rw [hi23,hil]
          decide +kernel
        have hhl24 : DecimalDigits.carry (columnSum h L) 24=0 := by
          change SevenColumn.carry (columnSum h L 23)
            (DecimalDigits.carry (columnSum h L) 23)=0
          rw [hH0,hhl]
          decide +kernel
        have hgl24 : DecimalDigits.carry (columnSum g L) 24=0 := by
          change SevenColumn.carry (columnSum g L 23)
            (DecimalDigits.carry (columnSum g L) 23)=0
          rw [hG1,hgl]
          decide +kernel
        have rI := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24
          base.admissible_I h24L
        have rH := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24
          base.admissible_H h24L
        have rG := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24
          base.admissible_G h24L
        have rF := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24
          base.admissible_F h24L
        simp only [Nat.reduceAdd] at rI rH rG rF
        rw [hIback] at rI
        rw [hHback] at rH
        have eIH := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24
          base.admissible_I h24L base.mode_I
        have eHG := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24
          base.admissible_H h24L base.mode_H
        have eGF := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24
          base.admissible_G h24L base.mode_G
        simp only [Nat.reduceAdd] at eIH eHG eGF
        rw [base.map_IH 24 h24L,hil24] at eIH
        rw [base.map_HG 24 h24L,hhl24] at eHG
        rw [base.map_GF 24 h24L,hgl24] at eGF
        have low := post_ten_small_next
          (columnSum i L 24) (columnSum h L 24) (columnSum g L 24) (columnSum f L 24)
          (DecimalDigits.carry (columnSum i L) (L-25))
          (DecimalDigits.carry (columnSum h L) (L-25))
          (DecimalDigits.carry (columnSum g L) (L-25))
          (DecimalDigits.carry (columnSum f L) (L-25))
          (DecimalDigits.carry (columnSum g L) (L-24))
          (DecimalDigits.carry (columnSum f L) (L-24))
          ((eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G)
          rI rH rG rF hlink eIH eHG eGF
        omega
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,hfourteenBefore⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo.original_sixteen_thirteen_eight_exit_twenty_two
