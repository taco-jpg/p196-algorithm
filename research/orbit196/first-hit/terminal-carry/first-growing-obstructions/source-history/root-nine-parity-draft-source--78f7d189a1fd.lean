import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunExit

/-!
The SAME finite common-nine interval has an even first12/13/14 exit.
The original growing predecessor alternates its residual bases8 and1.
The complete previous word and actual conclusions are retained.
This conditional parity restriction leaves all three exit values open.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem stable_previous_balance
    (B x y : Nat) (hB0 : 1≤B) (hB8 : B≤8) (hx : x<2) (hy : y<2) :
    SevenColumn.lowDigit (B+9*x) y+x=B+y := by
  have hxc : x=0 ∨ x=1 := by omega
  rcases hxc with hx0|hx1
  · rw [hx0]
    unfold SevenColumn.lowDigit
    omega
  · rw [hx1]
    unfold SevenColumn.lowDigit
    omega

private theorem nine_incoming_switch
    (B u x y z : Nat) (hB0 : 1≤B) (hB8 : B≤8) (hu : u≤18)
    (hx : x<2) (hy : y<2) (hz : z<2)
    (hr : SevenColumn.carry u z=y)
    (he : 9=SevenColumn.lowDigit u x+SevenColumn.lowDigit (B+9*x) y) :
    u=9-B+9*y ∧ SevenColumn.carry u x=y := by
  have hp := stable_previous_balance B x y hB0 hB8 hx hy
  have hbal := Nat.mod_add_div (u+x) 10
  change SevenColumn.lowDigit u x+10*SevenColumn.carry u x=u+x at hbal
  have hlinear : u+B+y=9+10*SevenColumn.carry u x := by omega
  have hq : SevenColumn.carry u x=0 ∨ SevenColumn.carry u x=1 := by
    unfold SevenColumn.carry
    omega
  have hyc : y=0 ∨ y=1 := by omega
  have hrange : 10*y≤u+z ∧ u+z<10*(y+1) := by
    unfold SevenColumn.carry at hr
    omega
  have hsame : SevenColumn.carry u x=y := by
    rcases hq with hq0|hq1 <;> rcases hyc with hy0|hy1 <;> omega
  exact ⟨by omega,hsame⟩

private theorem switch_on_nine
    (S L : Nat) (J I : Nat → Nat)
    (ha : Admissible S J) (hg : DecimalDigits.carry J S=1)
    (hwidth : S+1=L)
    (hmap : ∀ m, m<L → nextColumns J S m=I m)
    (B m : Nat) (hB0 : 1≤B) (hB8 : B≤8)
    (hm0 : 0<m) (hmS : m<S)
    (hprevious : J (m-1)=B+9*DecimalDigits.carry J m)
    (hi : I m=9) :
    J m=9-B+9*DecimalDigits.carry J (m+1) := by
  have he := (eThreeSevenFolded% growing_emission) J S m ha hmS hm0 hg
  rw [hmap m (by omega),hi,hprevious] at he
  have hr := (eThreeSevenFolded% reverse_frame) J S m ha hmS
  have hl := DecimalDigits.carry_bounded J S ha.2.2.1 m (by omega)
  have result := nine_incoming_switch B (J m) (DecimalDigits.carry J m)
    (DecimalDigits.carry J (S-m)) (DecimalDigits.carry J (S-(m+1)))
    hB0 hB8 (ha.2.2.1 m hmS) (by omega)
    ((eThreeSevenFolded% port_bit) J S m ha)
    ((eThreeSevenFolded% port_bit) J S (m+1) ha) hr he
  have hc : DecimalDigits.carry J (m+1)=DecimalDigits.carry J (S-m) := by
    change SevenColumn.carry (J m) (DecimalDigits.carry J m)=_
    exact result.2
  have hv := result.1
  rw [←hc] at hv
  exact hv

theorem refine_fourteen_ten_nine_run_parity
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
      (∀ m, 16≤m → m<k → I m=9 ∧ H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9) ∧ k%2=0) := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  obtain ⟨kept,hi14,hj14,hh14,hg14,hf14,he14,hi15,hh15,hg15,hf15,he15,
    hiR16,hhR16,hgR16,hfR16,heR16,h16L,hcases,
    k,hk0,hkL,hc,kil,khl,kgl,kfl,kir,khr,kgr,kfr,ker,all⟩ :=
    refine_fourteen_ten_nine_run_exit R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n history hi12 hi13
  have hSL := incoming.width_ji
  have hkS : k<S := by omega
  have hjl15 : DecimalDigits.carry j 15=1 := by
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 14 (by omega)
    change (j 14+DecimalDigits.carry j 14)/10=1
    rw [hj14]
    omega
  have hprevious : j (15-1)=1+9*DecimalDigits.carry j 15 := by
    change j 14=1+9*DecimalDigits.carry j 15
    rw [hj14,hjl15]
  have initial := switch_on_nine S L j I incoming.j_admissible
    incoming.grow_j hSL incoming.map_ji 1 15 (by decide) (by decide)
    (by decide) (by omega) hprevious hi15
  change j 15=8+9*DecimalDigits.carry j 16 at initial
  have phase : ∀ n, 16+n≤k →
      (n%2=0 ∧ j (15+n)=8+9*DecimalDigits.carry j (16+n)) ∨
      (n%2=1 ∧ j (15+n)=1+9*DecimalDigits.carry j (16+n)) := by
    intro n
    induction n with
    | zero =>
        intro _bound
        exact Or.inl ⟨by decide,by simpa only [Nat.add_zero] using initial⟩
    | succ n ih =>
        intro bound
        have before := ih (by omega)
        have hi : I (16+n)=9 := (all (16+n) (by omega) (by omega)).1
        rcases before with ⟨hn,previous⟩|⟨hn,previous⟩
        · have hp : j (16+n-1)=8+9*DecimalDigits.carry j (16+n) := by
            rw [show 16+n-1=15+n by omega]
            exact previous
          have hs := switch_on_nine S L j I incoming.j_admissible
            incoming.grow_j hSL incoming.map_ji 8 (16+n) (by decide) (by decide)
            (by omega) (by omega) hp hi
          change j (16+n)=1+9*DecimalDigits.carry j (16+n+1) at hs
          refine Or.inr ⟨by omega,?_⟩
          rw [show 15+Nat.succ n=16+n by omega,
            show 16+Nat.succ n=16+n+1 by omega]
          exact hs
        · have hp : j (16+n-1)=1+9*DecimalDigits.carry j (16+n) := by
            rw [show 16+n-1=15+n by omega]
            exact previous
          have hs := switch_on_nine S L j I incoming.j_admissible
            incoming.grow_j hSL incoming.map_ji 1 (16+n) (by decide) (by decide)
            (by omega) (by omega) hp hi
          change j (16+n)=8+9*DecimalDigits.carry j (16+n+1) at hs
          refine Or.inl ⟨by omega,?_⟩
          rw [show 15+Nat.succ n=16+n by omega,
            show 16+Nat.succ n=16+n+1 by omega]
          exact hs
  have finalPhase := phase (k-16) (by omega)
  have indexPrevious : 15+(k-16)=k-1 := by omega
  have indexCurrent : 16+(k-16)=k := by omega
  rw [indexPrevious,indexCurrent] at finalPhase
  have evenExit : k%2=0 := by
    rcases finalPhase with ⟨hn,_previous⟩|⟨_hn,previous⟩
    · omega
    · have he := (eThreeSevenFolded% growing_emission) j S k
        incoming.j_admissible hkS (by omega) incoming.grow_j
      rw [incoming.map_ji k (by omega),previous] at he
      have hl : SevenColumn.lowDigit (j k) (DecimalDigits.carry j k)<10 :=
        Nat.mod_lt _ (by decide)
      have hx := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 k (by omega)
      have hy := (eThreeSevenFolded% port_bit) j S k incoming.j_admissible
      have hp := stable_previous_balance 1 (DecimalDigits.carry j k)
        (DecimalDigits.carry j (S-k)) (by decide) (by decide) (by omega) hy
      have hu : I k≤11 := by omega
      rcases hc with h12|h13|h14 <;> omega
  exact ⟨kept,hi14,hj14,hh14,hg14,hf14,he14,hi15,hh15,hg15,hf15,he15,
    hiR16,hhR16,hgR16,hfR16,heR16,h16L,hcases,
    k,hk0,hkL,hc,kil,khl,kgl,kfl,kir,khr,kgr,kfr,ker,all,evenExit⟩

theorem actual_fourteen_ten_nine_run_parity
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
      (∀ m, 16≤m → m<k → (columnSum i L) m=9 ∧ (columnSum h L) m=9 ∧ (columnSum g L) m=9 ∧ (columnSum f L) m=9 ∧ (columnSum e L) m=9) ∧ k%2=0) := by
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
  have result := refine_fourteen_ten_nine_run_parity R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_kept,hi14,_hj14,_hh14,_hg14,_hf14,_he14,hi15,
    _hh15,_hg15,_hf15,_he15,_hiR16,_hhR16,_hgR16,_hfR16,_heR16,h16L,hcases,exit⟩ := result
  exact ⟨saved,hi14,hi15,h16L,hcases,exit⟩

end Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity

#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity.refine_fourteen_ten_nine_run_parity
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity.actual_fourteen_ten_nine_run_parity
