import Lean
import P196.CapActualFourThreeEighteenEightAncestry
import P196.Actual196C2BOneJZeroFirstGrowingNinePort

/-!
The selected fifth column of the SAME w=1 ancestry fixes both input bits.
The four existing actual predecessors and their full maps are retained.
The source-nine alternatives are resolved only by the coupled fifth emissions.
Reflection and the odd middle column exclude short widths; later incoming modes
of the retained prefix [6,14,13,9,14] remain open.
The three folded-column APIs are reused from the accepted NinePort module.
-/
namespace CapActualSixteenFifteenThirteenFifthAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capFifthPort%" n:ident : term => do
  let name := Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingNinePort
    (`Actual196C2BOneJZeroFirstGrowingNinePort ++ n.getId)
  pure (Lean.mkIdent name)

private theorem two_nongrowing_fifths
    (z c b d r s : Nat) (hz : z<2) (hc : c<2)
    (hd : d≤10) (hr : r<2) (hs : s<2)
    (hbr : SevenColumn.carry b r=0)
    (hds : SevenColumn.carry d s=1)
    (hdb : b=SevenColumn.lowDigit d 0+SevenColumn.lowDigit d s)
    (hbf : 2+5*z+9*c=SevenColumn.lowDigit b 1+SevenColumn.lowDigit b r) :
    z=0 ∧ c=0 ∧ b=0 ∧ d=10 ∧ r=1 ∧ s=0 := by
  have hdlo : 9≤d := by
    unfold SevenColumn.carry at hds
    omega
  have hdc : d=9 ∨ d=10 := by omega
  rcases hdc with rfl|rfl
  · have hs1 : s=1 := by
      change (9+s)/10=1 at hds
      omega
    subst s
    have hb9 : b=9 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hdb
    subst b
    have hr0 : r=0 := by
      change (9+r)/10=0 at hbr
      omega
    subst r
    have hvalue : 2+5*z+9*c=9 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hbf
    omega
  · have hs10 : s<10 := by omega
    have hbs : b=s := by
      simpa [SevenColumn.lowDigit,Nat.add_mod_left,Nat.mod_eq_of_lt hs10] using hdb
    have hb1 : b+1<10 := by omega
    have hbr10 : b+r<10 := by omega
    have hlow1 : SevenColumn.lowDigit b 1=b+1 := Nat.mod_eq_of_lt hb1
    have hlowr : SevenColumn.lowDigit b r=b+r := Nat.mod_eq_of_lt hbr10
    rw [hlow1,hlowr] at hbf
    have hz0 : z=0 := by omega
    have hc0 : c=0 := by omega
    have hb0 : b=0 := by omega
    have hr1 : r=1 := by omega
    have hs0 : s=0 := by omega
    exact ⟨hz0,hc0,hb0,rfl,hr1,hs0⟩

private theorem growing_zero_then_ten
    (a r : Nat) (ha : a<19) (hr : r<2)
    (he : 10=SevenColumn.lowDigit a 0+SevenColumn.lowDigit 0 r) :
    a=9 ∧ r=1 := by
  have hr10 : r<10 := by omega
  have hzero : SevenColumn.lowDigit 0 r=r := by
    simpa only [SevenColumn.lowDigit,Nat.zero_add] using Nat.mod_eq_of_lt hr10
  have hlow : SevenColumn.lowDigit a 0<10 := Nat.mod_lt _ (by decide)
  rw [hzero] at he
  have hr1 : r=1 := by omega
  have ha9 : a%10=9 := by
    change 10=(a+0)%10+r at he
    omega
  exact ⟨by omega,hr1⟩

private theorem nongrowing_lower_one_nine
    (a r : Nat) (ha : a<19) (hr : r<2)
    (hc : SevenColumn.carry a r=1)
    (he : 9=SevenColumn.lowDigit a 1+SevenColumn.lowDigit a r) :
    a=14 ∧ r=0 := by
  have hquot : (a+r)/10=1 := hc
  have hsum : 10≤a+r := by omega
  have hlo : 9≤a := by omega
  by_cases h9 : a=9
  · have hr1 : r=1 := by omega
    subst a
    subst r
    have hfalse : 9=0 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    omega
  · have hten : 10≤a := by omega
    have hquot1 : (a+1)/10=1 := by omega
    have hbalance1 := Nat.mod_add_div (a+1) 10
    have hbalancer := Nat.mod_add_div (a+r) 10
    rw [hquot1] at hbalance1
    rw [hquot] at hbalancer
    change 9=(a+1)%10+(a+r)%10 at he
    exact ⟨by omega,by omega⟩

private theorem same_four_maps_fifth
    (K M N H z c : Nat) (B D R T : Nat → Nat)
    (hK : 5≤K) (hM : 5≤M) (_hN : 5≤N) (hH : 5≤H) (hHN : H=N)
    (hz : z<2) (hc : c<2)
    (haB : Admissible K B) (haD : Admissible M D)
    (haR : Admissible N R) (haT : Admissible H T)
    (hoB : DecimalDigits.carry B K=0) (hoD : DecimalDigits.carry D M=0)
    (hoR : DecimalDigits.carry R N=1) (hoT : DecimalDigits.carry T H=0)
    (hpB : wordPrefix B 4=[8,7,16,18])
    (hpD : wordPrefix D 4=[4,3,18,8])
    (hpR : wordPrefix R 4=[13,9,8,0])
    (hpT : wordPrefix T 4=[6,14,13,9])
    (houtB3 : nextColumns B K 3=17)
    (houtB4 : nextColumns B K 4=2+5*z+9*c)
    (hDB : ∀ i, i<K → nextColumns D M i=B i)
    (hRD : ∀ i, i<M → nextColumns R N i=D i)
    (hTR : ∀ i, i<N → nextColumns T H i=R i) :
    z=0 ∧ c=0 ∧ B 4=0 ∧ D 4=10 ∧ R 4=9 ∧ T 4=14 ∧ 10≤N ∧
      DecimalDigits.carry B (K-5)=1 ∧
      DecimalDigits.carry D (M-5)=0 ∧
      DecimalDigits.carry R (N-4)=1 ∧
      DecimalDigits.carry T (H-5)=0 := by
  have hB0 := congrArg (fun xs : List Nat => xs.getD 0 0) hpB
  change B 0=8 at hB0
  have hB1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpB
  change B 1=7 at hB1
  have hB2 := congrArg (fun xs : List Nat => xs.getD 2 0) hpB
  change B 2=16 at hB2
  have hB3 := congrArg (fun xs : List Nat => xs.getD 3 0) hpB
  change B 3=18 at hB3
  have hD0 := congrArg (fun xs : List Nat => xs.getD 0 0) hpD
  change D 0=4 at hD0
  have hD1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpD
  change D 1=3 at hD1
  have hD2 := congrArg (fun xs : List Nat => xs.getD 2 0) hpD
  change D 2=18 at hD2
  have hD3 := congrArg (fun xs : List Nat => xs.getD 3 0) hpD
  change D 3=8 at hD3
  have hR0 := congrArg (fun xs : List Nat => xs.getD 0 0) hpR
  change R 0=13 at hR0
  have hR1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpR
  change R 1=9 at hR1
  have hR2 := congrArg (fun xs : List Nat => xs.getD 2 0) hpR
  change R 2=8 at hR2
  have hR3 := congrArg (fun xs : List Nat => xs.getD 3 0) hpR
  change R 3=0 at hR3
  have hT0 := congrArg (fun xs : List Nat => xs.getD 0 0) hpT
  change T 0=6 at hT0
  have hT1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpT
  change T 1=14 at hT1
  have hT2 := congrArg (fun xs : List Nat => xs.getD 2 0) hpT
  change T 2=13 at hT2
  have hT3 := congrArg (fun xs : List Nat => xs.getD 3 0) hpT
  change T 3=9 at hT3
  have hlB3 : DecimalDigits.carry B 3=1 := by
    simp only [DecimalDigits.carry,hB0,hB1,hB2,Nat.reduceAdd,Nat.reduceDiv]
  have hlB4 : DecimalDigits.carry B 4=1 := by
    change (B 3+DecimalDigits.carry B 3)/10=1
    rw [hB3,hlB3]
    all_goals decide +kernel
  have hlD3 : DecimalDigits.carry D 3=1 := by
    simp only [DecimalDigits.carry,hD0,hD1,hD2,Nat.reduceAdd,Nat.reduceDiv]
  have hlD4 : DecimalDigits.carry D 4=0 := by
    change (D 3+DecimalDigits.carry D 3)/10=0
    rw [hD3,hlD3]
    all_goals decide +kernel
  have hlR4 : DecimalDigits.carry R 4=0 := by
    simp only [DecimalDigits.carry,hR0,hR1,hR2,hR3,Nat.reduceAdd,Nat.reduceDiv]
  have hlT3 : DecimalDigits.carry T 3=1 := by
    simp only [DecimalDigits.carry,hT0,hT1,hT2,Nat.reduceAdd,Nat.reduceDiv]
  have hlT4 : DecimalDigits.carry T 4=1 := by
    change (T 3+DecimalDigits.carry T 3)/10=1
    rw [hT3,hlT3]
    all_goals decide +kernel
  have hbB4 := DecimalDigits.carry_bounded B K haB.2.2.1 (K-4) (Nat.sub_le K 4)
  have hbB5 := DecimalDigits.carry_bounded B K haB.2.2.1 (K-5) (Nat.sub_le K 5)
  have hbD4 := DecimalDigits.carry_bounded D M haD.2.2.1 (M-4) (Nat.sub_le M 4)
  have hbD5 := DecimalDigits.carry_bounded D M haD.2.2.1 (M-5) (Nat.sub_le M 5)
  have hbR4 := DecimalDigits.carry_bounded R N haR.2.2.1 (N-4) (Nat.sub_le N 4)
  have hbT4 := DecimalDigits.carry_bounded T H haT.2.2.1 (H-4) (Nat.sub_le H 4)
  have hbT5 := DecimalDigits.carry_bounded T H haT.2.2.1 (H-5) (Nat.sub_le H 5)
  have hrB4 : DecimalDigits.carry B (K-4)=0 := by
    have he := (capFifthPort% nongrowing_emission) B K 3 haB (by omega) hoB
    simp only [Nat.reduceAdd] at he
    rw [houtB3,hB3,hlB3] at he
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have hrD4 : DecimalDigits.carry D (M-4)=1 := by
    have he := (capFifthPort% nongrowing_emission) D M 3 haD (by omega) hoD
    simp only [Nat.reduceAdd] at he
    rw [hDB 3 (by omega),hB3,hD3,hlD3] at he
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have hbr := (capFifthPort% reverse_frame) B K 4 haB (by omega)
  have hdr := (capFifthPort% reverse_frame) D M 4 haD (by omega)
  simp only [Nat.reduceAdd,hrB4] at hbr
  simp only [Nat.reduceAdd,hrD4] at hdr
  have hbf := (capFifthPort% nongrowing_emission) B K 4 haB (by omega) hoB
  have hdb := (capFifthPort% nongrowing_emission) D M 4 haD (by omega) hoD
  simp only [Nat.reduceAdd] at hbf hdb
  rw [houtB4,hlB4] at hbf
  rw [hDB 4 (by omega),hlD4] at hdb
  have hrd := (capFifthPort% growing_emission) R N 4 haR (by omega) (by decide) hoR
  simp only [Nat.reduceSub] at hrd
  rw [hRD 4 (by omega),hlR4,hR3] at hrd
  have hrzero : SevenColumn.lowDigit 0 (DecimalDigits.carry R (N-4))=
      DecimalDigits.carry R (N-4) := by
    simpa only [SevenColumn.lowDigit,Nat.zero_add] using
      (Nat.mod_eq_of_lt (show DecimalDigits.carry R (N-4)<10 by omega))
  have hrmod : SevenColumn.lowDigit (R 4) 0<10 := Nat.mod_lt _ (by decide)
  have hdten : D 4≤10 := by
    rw [hrzero] at hrd
    omega
  obtain ⟨hz0,hc0,hb40,hd410,hrB51,hrD50⟩ :=
    two_nongrowing_fifths z c (B 4) (D 4)
      (DecimalDigits.carry B (K-5)) (DecimalDigits.carry D (M-5))
      hz hc hdten (by omega) (by omega) hbr hdr hdb hbf
  have hR4small := haR.2.2.1 4 (by omega)
  have hrd10 : 10=SevenColumn.lowDigit (R 4) 0+
      SevenColumn.lowDigit 0 (DecimalDigits.carry R (N-4)) := by
    simpa only [hd410] using hrd
  obtain ⟨hr49,hrR41⟩ := growing_zero_then_ten
    (R 4) (DecimalDigits.carry R (N-4)) (by omega) (by omega) hrd10
  have hrT4 : DecimalDigits.carry T (H-4)=1 := by
    have he := (capFifthPort% nongrowing_emission) T H 3 haT (by omega) hoT
    simp only [Nat.reduceAdd] at he
    rw [hTR 3 (by omega),hR3,hT3,hlT3] at he
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have htr := (capFifthPort% reverse_frame) T H 4 haT (by omega)
  simp only [Nat.reduceAdd,hrT4] at htr
  have hte := (capFifthPort% nongrowing_emission) T H 4 haT (by omega) hoT
  simp only [Nat.reduceAdd] at hte
  rw [hTR 4 (by omega),hr49,hlT4] at hte
  have hT4small := haT.2.2.1 4 (by omega)
  obtain ⟨ht414,hrT50⟩ := nongrowing_lower_one_nine
    (T 4) (DecimalDigits.carry T (H-5)) (by omega) (by omega) htr hte
  have hH9 : 9≤H := by
    by_cases hlarge : 9≤H
    · exact hlarge
    · have hcases : H=5 ∨ H=6 ∨ H=7 ∨ H=8 := by omega
      rcases hcases with h5|h6|h7|h8
      · have he := haT.2.2.2.1 0 (by omega)
        simp only [h5,Nat.sub_zero,Nat.reduceSub,hT0,ht414] at he
        all_goals omega
      · have he := haT.2.2.2.1 2 (by omega)
        simp only [h6,Nat.reduceSub,hT2,hT3] at he
        all_goals omega
      · have he := haT.2.2.2.1 2 (by omega)
        simp only [h7,Nat.reduceSub,hT2,ht414] at he
        all_goals omega
      · have he := haT.2.2.2.1 3 (by omega)
        simp only [h8,Nat.reduceSub,hT3,ht414] at he
        all_goals omega
  have hN10 : 10≤N := by
    by_cases hlarge : 10≤N
    · exact hlarge
    · have hN9 : N=9 := by omega
      have he := haR.2.2.2.2 4 (by omega) (by omega)
      simp only [hr49,Nat.reduceMod] at he
      omega
  exact ⟨hz0,hc0,hb40,hd410,hr49,ht414,hN10,hrB51,hrD50,hrR41,hrT50⟩

theorem actual_sixteen_fifteen_thirteen_seventeen_fifth_ancestry
    (t L z c : Nat) (f : Nat → Nat) (hL : 5≤L) (hz : z<2) (hc : c<2)
    (hf : Canonical (orbit 196 t) f L)
    (hp : wordPrefix (columnSum f L) 5=[16,15,13,17,2+5*z+9*c]) :
    z=0 ∧ c=0 ∧ 5≤t ∧ 11≤L ∧
    ∃ b K d M r N s H,
      Canonical (orbit 196 (t-1)) b K ∧ K=L ∧
      nextWidth (columnSum b K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum b K) K i=columnSum f L i) ∧
      DecimalDigits.carry (columnSum b K) K=0 ∧
      wordPrefix (columnSum b K) 5=[8,7,16,18,0] ∧
      NoOverflow [16,15,13,17] (wordPrefix (columnSum b K) 4) 0 0 ∧
      Canonical (orbit 196 ((t-1)-1)) d M ∧ M=K ∧
      nextWidth (columnSum d M) M=K ∧
      (∀ i, i<K → nextColumns (columnSum d M) M i=columnSum b K i) ∧
      DecimalDigits.carry (columnSum d M) M=0 ∧
      wordPrefix (columnSum d M) 5=[4,3,18,8,10] ∧
      NoOverflow [8,7,16,18] (wordPrefix (columnSum d M) 4) 0 0 ∧
      Canonical (orbit 196 (((t-1)-1)-1)) r N ∧ 10≤N ∧ N+1=M ∧
      nextWidth (columnSum r N) N=M ∧
      (∀ i, i<M → nextColumns (columnSum r N) N i=columnSum d M i) ∧
      DecimalDigits.carry (columnSum r N) N=1 ∧
      wordPrefix (columnSum r N) 5=[13,9,8,0,9] ∧
      OverflowTail [3,18,8] (segment (columnSum r N) 1 3) 13 1 1 ∧
      Canonical (orbit 196 ((((t-1)-1)-1)-1)) s H ∧ H=N ∧
      nextWidth (columnSum s H) H=N ∧
      (∀ i, i<N → nextColumns (columnSum s H) H i=columnSum r N i) ∧
      DecimalDigits.carry (columnSum s H) H=0 ∧
      wordPrefix (columnSum s H) 5=[6,14,13,9,14] ∧
      NoOverflow [13,9,8,0] (wordPrefix (columnSum s H) 4) 0 0 ∧
      DecimalDigits.carry (columnSum b K) (K-5)=1 ∧
      DecimalDigits.carry (columnSum d M) (M-5)=0 ∧
      DecimalDigits.carry (columnSum r N) (N-4)=1 ∧
      DecimalDigits.carry (columnSum s H) (H-5)=0 := by
  have hp4 : wordPrefix (columnSum f L) 4=[16,15,13,17] := by
    have he := congrArg (fun xs : List Nat => xs.take 4) hp
    change wordPrefix (columnSum f L) 4=[16,15,13,17] at he
    exact he
  have hf3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hf4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  change columnSum f L 3=17 at hf3
  change columnSum f L 4=2+5*z+9*c at hf4
  obtain ⟨b,K,hb,hKL,hwB,hBF,hoB,hpB,hnoBF,
      d,M,hd,hwD,hDB,hmodes⟩ :=
    CapActualSixteenFifteenThirteenAncestorModes.actual_sixteen_fifteen_thirteen_same_two_modes
      t L 1 f hL (by decide) hf hp4
  rcases hmodes with hzero|hone
  · obtain ⟨hbad,_⟩ := hzero
    omega
  · obtain ⟨_hone,hMK,hoD,hpD,hnoDB⟩ := hone
    have hK : 5≤K := by omega
    have hM : 5≤M := by omega
    obtain ⟨r,N,s,H,hr,hN,hNM,hwR,hRD,hoR,hpR,htail,
        hs,hHN,hwT,hTR,hoT,hpT,hnoTR⟩ :=
      CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_same_two_predecessors
        ((t-1)-1) M d hM hd hpD
    have hH : 5≤H := by omega
    have haB : Admissible K (columnSum b K) := canonical_admissible _ _ _ hb
    have haD : Admissible M (columnSum d M) := canonical_admissible _ _ _ hd
    have haR : Admissible N (columnSum r N) := canonical_admissible _ _ _ hr
    have haT : Admissible H (columnSum s H) := canonical_admissible _ _ _ hs
    have hpB4 : wordPrefix (columnSum b K) 4=[8,7,16,18] := hpB
    have houtB3 : nextColumns (columnSum b K) K 3=17 :=
      (hBF 3 (by omega)).trans hf3
    have houtB4 : nextColumns (columnSum b K) K 4=2+5*z+9*c :=
      (hBF 4 (by omega)).trans hf4
    obtain ⟨hz0,hc0,hb40,hd410,hr49,ht414,hN10,hrB51,hrD50,hrR41,hrT50⟩ :=
      same_four_maps_fifth K M N H z c
        (columnSum b K) (columnSum d M) (columnSum r N) (columnSum s H)
        hK hM hN hH hHN hz hc haB haD haR haT hoB hoD hoR hoT
        hpB4 hpD hpR hpT houtB3 houtB4 hDB hRD hTR
    have hpB5 : wordPrefix (columnSum b K) 5=[8,7,16,18,0] := by
      change wordPrefix (columnSum b K) 4 ++ [columnSum b K 4]=[8,7,16,18,0]
      rw [hpB4,hb40]
      all_goals rfl
    have hpD5 : wordPrefix (columnSum d M) 5=[4,3,18,8,10] := by
      change wordPrefix (columnSum d M) 4 ++ [columnSum d M 4]=[4,3,18,8,10]
      rw [hpD,hd410]
      all_goals rfl
    have hpR5 : wordPrefix (columnSum r N) 5=[13,9,8,0,9] := by
      change wordPrefix (columnSum r N) 4 ++ [columnSum r N 4]=[13,9,8,0,9]
      rw [hpR,hr49]
      all_goals rfl
    have hpT5 : wordPrefix (columnSum s H) 5=[6,14,13,9,14] := by
      change wordPrefix (columnSum s H) 4 ++ [columnSum s H 4]=[6,14,13,9,14]
      rw [hpT,ht414]
      all_goals rfl
    have htT := actual_width_four_positive ((((t-1)-1)-1)-1) H s (by omega) hs
    refine ⟨hz0,hc0,by omega,by omega,b,K,d,M,r,N,s,H,
      hb,hKL,hwB,hBF,hoB,hpB5,hnoBF,
      hd,hMK,hwD,hDB,hoD,hpD5,hnoDB,
      hr,hN10,hNM,hwR,hRD,hoR,hpR5,htail,
      hs,hHN,hwT,hTR,hoT,hpT5,hnoTR,hrB51,hrD50,hrR41,hrT50⟩

end CapActualSixteenFifteenThirteenFifthAncestry

#print axioms CapActualSixteenFifteenThirteenFifthAncestry.actual_sixteen_fifteen_thirteen_seventeen_fifth_ancestry
