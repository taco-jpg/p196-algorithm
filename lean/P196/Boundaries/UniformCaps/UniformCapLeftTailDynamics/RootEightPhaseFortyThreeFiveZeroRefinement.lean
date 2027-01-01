import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineContinuation

/-! Refine the actual phase43 second-cell5/following-zero arm.
The complete phase40,42,44,46,48 equations retain the same literal
tails. No existence or whole-head5 exclusion is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseFortySixFiftyComplete PhaseThirtyThreeTwelveFortyFiveHeads
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyNineFiveSixSources
open PhaseFortyThreeSixSources PhaseFortyThreeFiveZeroSources
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFiveZeroRefinement

def phase40ThirteenResidual (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[4+exitCarry B 1])
    ((3+exitCarry B.reverse 1)::(digits B.reverse 1).reverse)

def phase42ThirteenResidual (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])
    ((3+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)

private theorem phase40_thirteen_factor
    (B : List Nat) (hB : bounded B) :
    phase40Prefix (2::13::B)=10::6::phase40ThirteenResidual B := by
  have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hq : (13+exitCarry B.reverse 1)/10=1 := by omega
  have hm : (13+exitCarry B.reverse 1)%10=3+exitCarry B.reverse 1 := by omega
  have hrev : exitCarry (2::13::B).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hq,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (2::13::B).reverse 1).reverse=
      3::(3+exitCarry B.reverse 1)::(digits B.reverse 1).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      exit_append,exitCarry,hq,hm,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  simp only [phase40Prefix,phase40ThirteenResidual,hrev,hhi,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem phase42_thirteen_factor
    (N : List Nat) (hN : bounded N) :
    phase42Prefix (1::13::N)=6::5::phase42ThirteenResidual N := by
  have hr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hq : (13+exitCarry N.reverse 0)/10=1 := by omega
  have hm : (13+exitCarry N.reverse 0)%10=3+exitCarry N.reverse 0 := by omega
  have hrev : exitCarry (1::13::N).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hq,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (1::13::N).reverse 0).reverse=
      2::(3+exitCarry N.reverse 0)::(digits N.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      exit_append,exitCarry,hq,hm,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  simp only [phase42Prefix,phase42ThirteenResidual,hrev,hhi,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem three_le_sum (a b : Nat) : 3≤a+3+b := by omega

/-- The complete terminal10 equation supplies the lower source bound.
An empty B is retained; an empty C contradicts its actual reverse1 port. -/
theorem phase40_thirteen_source_head_lower
    (B C : List Nat) (hB : bounded B)
    (hCr : exitCarry C.reverse 1=0)
    (hmap : phase40Prefix (2::13::B)=(10::6::C)++[10]) :
    3≤C.headD 0 := by
  have hcut : phase40ThirteenResidual B=C++[10] := by
    have he : 10::6::phase40ThirteenResidual B=10::6::(C++[10]) := by
      simpa only [List.cons_append] using
        (phase40_thirteen_factor B hB).symm.trans hmap
    exact (List.cons.inj (List.cons.inj he).2).2
  cases C with
  | nil =>
    change (1:Nat)=0 at hCr
    exact False.elim ((by decide : (1:Nat)≠0) hCr)
  | cons c R =>
    change 3≤c
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    cases B with
    | nil =>
      have hc : 9=c := by
        simpa only [phase40ThirteenResidual,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.headD_cons,
          List.cons_append,Nat.reduceAdd] using hh
      exact hc ▸ (by decide : 3≤(9:Nat))
    | cons b S =>
      have hc : (b+1)%10+3+exitCarry (b::S).reverse 1=c := by
        simpa only [phase40ThirteenResidual,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh
      exact hc ▸ three_le_sum ((b+1)%10) (exitCarry (b::S).reverse 1)

abbrev FiveZeroOpeningRows (c g n r l : Nat) : Prop :=
  (c=4 ∧ g=1 ∧ n=9 ∧ r=0 ∧ l=3) ∨
  (c=4 ∧ g=1 ∧ n=9 ∧ r=1 ∧ l=4) ∨
  (c=5 ∧ g=0 ∧ n=10 ∧ r=1 ∧ l=5) ∨
  (c=5 ∧ g=1 ∧ n=11 ∧ r=1 ∧ l=6) ∨
  (c=6 ∧ g=0 ∧ n=12 ∧ r=1 ∧ l=7) ∨
  (c=6 ∧ g=1 ∧ n=13 ∧ r=1 ∧ l=8)

private theorem zero_quotient_bounds
    (c g : Nat) (hq : (c+g)/10=0) : c<10 ∧ c+g<10 := by omega

private theorem opening_rows_scalar
    (c g d n r l : Nat)
    (hc : 3≤c) (hcg : c+g<10) (hg : g≤1) (hd : d≤1)
    (hn : n=c+(c+g)) (hr : r=(n+d)/10)
    (hl : l=(n+1)%10+3+r) (hl8 : l≤8) :
    FiveZeroOpeningRows c g n r l := by
  have hcs : c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 := by omega
  have hgs : g=0 ∨ g=1 := by omega
  have hds : d=0 ∨ d=1 := by omega
  rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hgs with rfl|rfl <;>
    rcases hds with rfl|rfl <;>
    subst n <;> subst r <;> subst l <;>
    simp_all [FiveZeroOpeningRows,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem opening_rows_lower
    (c g n r l : Nat) (hrows : FiveZeroOpeningRows c g n r l) :
    3≤l := by
  rcases hrows with hrows|hrows|hrows|hrows|hrows|hrows <;> omega

/-- Six correlated rows use the actual reverse ports of C and N.
The complete terminal10/4 equalities, rather than a selected carry,
force the lower bound on the SAME L. -/
theorem phase40_phase42_five_zero_opening_rows
    (B C N L : List Nat)
    (hB : bounded B) (hC : bounded C) (hN : bounded N)
    (hCr : exitCarry C.reverse 1=0)
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1)
    (h40 : phase40Prefix (2::13::B)=(10::6::C)++[10])
    (h42 : phase42Prefix (1::13::N)=(6::5::L)++[4])
    (hL8 : L.headD 0≤8) :
    FiveZeroOpeningRows (C.headD 0) (exitCarry C.tail.reverse 1)
      (N.headD 0) (exitCarry N.reverse 0) (L.headD 0) ∧
      3≤L.headD 0 ∧ L.headD 0≤8 := by
  have hC3 := phase40_thirteen_source_head_lower B C hB hCr h40
  have hcut : phase42ThirteenResidual N=L++[4] := by
    have he : 6::5::phase42ThirteenResidual N=6::5::(L++[4]) := by
      simpa only [List.cons_append] using
        (phase42_thirteen_factor N hN).symm.trans h42
    exact (List.cons.inj (List.cons.inj he).2).2
  cases C with
  | nil =>
    change (1:Nat)=0 at hCr
    exact False.elim ((by decide : (1:Nat)≠0) hCr)
  | cons c R =>
    have hR : bounded R := by
      intro a ha
      exact hC a (List.mem_cons_of_mem c ha)
    let g := exitCarry R.reverse 1
    have hg : g≤1 := exit_bound R.reverse 1 (by decide)
      (fun a ha => hR a (List.mem_reverse.mp ha))
    have hq : (c+g)/10=0 := by
      simpa only [g,List.reverse_cons,exit_append,exitCarry] using hCr
    have hsmall := zero_quotient_bounds c g hq
    have hcm : c%10=c := Nat.mod_eq_of_lt hsmall.1
    have hcd : c/10=0 := Nat.div_eq_of_lt hsmall.1
    have hcgm : (c+g)%10=c+g := Nat.mod_eq_of_lt hsmall.2
    let n := c+(c+g)
    let D := N152CarrySeparation.NeutralRunInverse.aligned R 0 1
    have hNshape : N=n::D := by
      simpa only [n,D,g,Nat.add_zero,hcm,hcd,hcgm] using
        hNword.trans (aligned_cons c R 0 1)
    have hD : bounded D := by
      intro a ha
      apply hN a
      rw [hNshape]
      exact List.mem_cons_of_mem n ha
    let d := exitCarry D.reverse 0
    have hd : d≤1 := exit_bound D.reverse 0 (by decide)
      (fun a ha => hD a (List.mem_reverse.mp ha))
    have hNr : exitCarry N.reverse 0=(n+d)/10 := by
      rw [hNshape]
      simp only [List.reverse_cons,exit_append,exitCarry,d]
    have hlen : N.length+1=L.length+1 := by
      simpa [phase42ThirteenResidual,digits_length] using congrArg List.length hcut
    cases L with
    | nil =>
      simp only [hNshape,List.length_cons,List.length_nil] at hlen
      omega
    | cons l S =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hcut
      have hhead : (phase42ThirteenResidual N).headD 0=
          (n+1)%10+(3+exitCarry N.reverse 0) := by
        rw [hNshape]
        simp only [phase42ThirteenResidual,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons]
      have he : (phase42ThirteenResidual N).headD 0=l := by
        simpa only [List.cons_append,List.headD_cons] using hh
      have hl : l=(n+1)%10+3+exitCarry N.reverse 0 := by
        simpa only [Nat.add_assoc] using he.symm.trans hhead
      have hrows := opening_rows_scalar c g d n (exitCarry N.reverse 0) l
        hC3 hsmall.2 hg hd rfl hNr hl hL8
      have hlower := opening_rows_lower _ _ _ _ _ hrows
      refine ⟨?_,hlower,hL8⟩
      simpa only [hNshape,List.headD_cons,List.tail_cons,g] using hrows

private theorem eight_reverse_zero
    (q : Nat) (hq : q≤1) : (8+q)/10=0 := by omega

private theorem fifteen_aligned_head
    (r : Nat) (hr : r≤1) :
    (15+1)%10+(15+r)%10=11+r := by omega

private theorem eleven_phase48_head
    (r v : Nat) (hr : r≤1) (hv : v≤1) :
    (11+r+1)%10+(1+(11+r+v)/10)=4+r := by omega

/-- The complete phase46 inner word sends the SAME U=4::W to head15.
The actual phase48 terminal4 then leaves exactly target heads4/5. -/
theorem phase46_phase48_four_source_heads
    (W A D Z : List Nat)
    (hV : bounded (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1))
    (hA : bounded A) (hD : bounded D)
    (hWr : exitCarry W.reverse 1=0)
    (hAword : A=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1))
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (h48 : phase48Prefix D=Z++[4]) :
    A.headD 0=15 ∧ (Z.headD 0=4 ∨ Z.headD 0=5) := by
  let G := N152CarrySeparation.NeutralRunInverse.aligned W 0 1
  have hVshape :
      N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1=8::G := by
    simp only [aligned_cons,G,hWr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hG : bounded G := by
    intro a ha
    apply hV a
    rw [hVshape]
    exact List.mem_cons_of_mem 8 ha
  have hg : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hq := eight_reverse_zero _ hg
  have hAhead : A.headD 0=15 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hAword
    simpa only [hVshape,phase46Prefix,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,hq,Nat.reduceAdd,Nat.reduceMod] using hh
  refine ⟨hAhead,?_⟩
  cases A with
  | nil =>
    have hbad : (0:Nat)=15 := hAhead
    exact False.elim ((by decide : (0:Nat)≠15) hbad)
  | cons a R =>
    have ha : a=15 := hAhead
    subst a
    have hR : bounded R := by
      intro x hx
      exact hA x (List.mem_cons_of_mem 15 hx)
    let r := exitCarry R.reverse 1
    have hr : r≤1 := exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
    let T := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
    have hDshape : D=(11+r)::T := by
      have hh := hDword.trans (aligned_cons 15 R 1 1)
      change D=((15+1)%10+(15+r)%10)::T at hh
      rw [fifteen_aligned_head r hr] at hh
      exact hh
    have hT : bounded T := by
      intro x hx
      apply hD x
      rw [hDshape]
      exact List.mem_cons_of_mem (11+r) hx
    let v := exitCarry T.reverse 0
    have hv : v≤1 := exit_bound T.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hlen : D.length+1=Z.length+1 := by
      simpa [phase48Prefix,digits_length] using congrArg List.length h48
    cases Z with
    | nil =>
      simp only [hDshape,List.length_cons,List.length_nil] at hlen
      omega
    | cons z S =>
      have hh := congrArg (fun X : List Nat => X.headD 0) h48
      have he : (11+r+1)%10+(1+(11+r+v)/10)=z := by
        simpa only [hDshape,phase48Prefix,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,v] using hh
      have hz : z=4+r := he.symm.trans (eleven_phase48_head r v hr hv)
      have hrbit : r=0 ∨ r=1 := by omega
      rcases hrbit with hr0|hr1
      · left
        simpa only [List.headD_cons,hr0,Nat.add_zero] using hz
      · right
        simpa only [List.headD_cons,hr1,Nat.reduceAdd] using hz

private theorem five_row
    (p t y u k : Nat) (hr : FiveSixSecondRows p t y u k) (hk : k=5) :
    p=6 ∧ t=0 ∧ y=6 ∧ u=0 := by
  rcases hr with hr|hr|hr|hr|hr|hr <;> omega

abbrev FiveZeroRefinedWords (Q : Nat → List Nat) : Prop :=
  ∃ B C N U W : List Nat,
    C=(Q 41).tail.tail ∧
    N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1 ∧
    bounded B ∧ bounded C ∧ bounded N ∧ exitCarry C.reverse 1=0 ∧
    Q 40=2::13::B ∧ Q 41=10::6::C ∧ Q 42=1::13::N ∧
    Q 43=6::5::(Q 43).tail.tail ∧
    phase40Prefix (2::13::B)=(10::6::C)++[10] ∧
    phase42Prefix (1::13::N)=(6::5::(Q 43).tail.tail)++[4] ∧
    FiveZeroOpeningRows (C.headD 0) (exitCarry C.tail.reverse 1)
      (N.headD 0) (exitCarry N.reverse 0) ((Q 43).tail.tail.headD 0) ∧
    3≤(Q 43).tail.tail.headD 0 ∧ (Q 43).tail.tail.headD 0≤8 ∧
    Q 45=8::U ∧ FiveZeroSources (Q 43).tail.tail U ∧
    U=4::W ∧ bounded W ∧ W≠[] ∧
    exitCarry W 0=1 ∧ exitCarry W.reverse 1=0 ∧
    fiveResidual
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 43).tail.tail 0 0)=W++[16] ∧
    Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14] ∧
    Q 47=phase46Prefix (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) ∧
    Q 48=N152CarrySeparation.NeutralRunInverse.aligned (Q 47) 1 1 ∧
    phase48Prefix (Q 48)=Q 49++[4] ∧
    (Q 47).headD 0=15 ∧
    ((Q 49).headD 0=4 ∨ (Q 49).headD 0=5) ∧
    ((Q 49).headD 0=4 → exitCarry (Q 49).tail.reverse 0=1)

abbrev FiveZeroRefinedTrace (Q : Nat → List Nat) : Prop :=
  Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
    FortyThreeSixSourceTrace Q ∧ FortyThreeFiveZeroTrace Q ∧
    FiveSixSecondRows ((Q 39).tail.headD 0)
      (exitCarry (Q 39).tail.tail.reverse 1)
      ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
      ((Q 43).tail.headD 0) ∧
    ((Q 43).tail.headD 0=5 →
      exitCarry (Q 43).tail.tail.reverse 0=0 → FiveZeroRefinedWords Q)

/-- All five prior predicates and the same six-row producer stay intact.
The new conditions apply only to the actual head5/following-zero arm. -/
theorem returning_phase39_five_six_phase43_five_zero_refinement
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    FiveZeroRefinedTrace Q := by
  have hprior := returning_phase39_five_six_second_sources Q h hsix hp
  have hcap := returning_phase43_five_zero_sources Q h
  have hkeep := hprior.1
  have hrows := hprior.2.2
  refine ⟨hcap.1,hcap.2.1,hcap.2.2.1,hcap.2.2.2.1,
    hcap.2.2.2.2,hrows,?_⟩
  intro hk5 hnext0
  have hfive := five_row _ _ _ _ _ hrows hk5
  have hlate : TwelveLateTrace Q := hkeep.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,hlateRows,_,_,_,_,h43word,_⟩ := hlate
  have hrow := ffba_five_six_late_row ((Q 37).tail.headD 0) ((Q 39).headD 0)
    (exitCarry (Q 39).tail.reverse 1) ((Q 40).headD 0)
    (exitCarry (Q 40).reverse 1) ((Q 41).headD 0)
    (exitCarry (Q 41).tail.reverse 1) ((Q 42).headD 0)
    (exitCarry (Q 42).reverse 0) hlateRows hsix
  let A := (Q 39).tail.tail
  let C := (Q 41).tail.tail
  let L := (Q 43).tail.tail
  let B := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
  let N := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
  have hAr : exitCarry A.reverse 1=0 := hfive.2.1
  have hCr : exitCarry C.reverse 1=0 := hfive.2.2.2
  have h39head := ffba_five_six_word_of_head (Q 39) 11 hrow.1 (by decide)
  have h39tail := ffba_five_six_word_of_head (Q 39).tail 6 hfive.1 (by decide)
  have h39whole : Q 39=11::6::A :=
    h39head.trans (congrArg (List.cons 11) h39tail)
  have h41head := ffba_five_six_word_of_head (Q 41) 10 hrow.2.2.1 (by decide)
  have h41tail := ffba_five_six_word_of_head (Q 41).tail 6 hfive.2.2.1 (by decide)
  have h41whole : Q 41=10::6::C :=
    h41head.trans (congrArg (List.cons 10) h41tail)
  have h43tail := ffba_five_six_word_of_head (Q 43).tail 5 hk5 (by decide)
  have h43whole : Q 43=6::5::L :=
    h43word.trans (congrArg (List.cons 6) h43tail)
  obtain ⟨T,R,X,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hXdef,hX,
    h39,hXf,hXr,h40word,hrest⟩ := hkeep.2.2.1
  obtain ⟨hb40,hb41,hmap40,hrest40⟩ := hkeep.2.2.2.1
  obtain ⟨hEdges,U0,hb42,hb43,hb44,hb45,h41f,h42word,hmap42,hrest42⟩ :=
    hkeep.2.2.2.2.1
  have h40base : Q 40=N152CarrySeparation.NeutralRunInverse.aligned (11::6::A) 0 1 :=
    h40word.trans (congrArg
      (fun V : List Nat => N152CarrySeparation.NeutralRunInverse.aligned V 0 1)
      (h39.symm.trans h39whole))
  have h40shape : Q 40=2::13::B := by
    apply h40base.trans
    simp only [aligned_cons,B,List.reverse_cons,exit_append,exitCarry,hAr,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have h42base : Q 42=N152CarrySeparation.NeutralRunInverse.aligned (10::6::C) 1 1 :=
    h42word.trans (congrArg
      (fun V : List Nat => N152CarrySeparation.NeutralRunInverse.aligned V 1 1)
      h41whole)
  have h42shape : Q 42=1::13::N := by
    apply h42base.trans
    simp only [aligned_cons,N,List.reverse_cons,exit_append,exitCarry,hCr,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hB : bounded B := by
    intro a ha
    apply hb40 a
    rw [h40shape]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 13 ha)
  have hC : bounded C := by
    intro a ha
    apply hb41 a
    rw [h41whole]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 6 ha)
  have hN : bounded N := by
    intro a ha
    apply hb42 a
    rw [h42shape]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 13 ha)
  have hm40 : phase40Prefix (2::13::B)=(10::6::C)++[10] :=
    (congrArg phase40Prefix h40shape).symm.trans
      (hmap40.trans (congrArg (fun V : List Nat => V++[10]) h41whole))
  have hm42 : phase42Prefix (1::13::N)=(6::5::L)++[4] :=
    (congrArg phase42Prefix h42shape).symm.trans
      (hmap42.trans (congrArg (fun V : List Nat => V++[4]) h43whole))
  obtain ⟨U,h45,hU,hUne,hUr,hUf,hsource⟩ := hcap.2.2.2.2 hk5 hnext0
  have hsourceSaved := hsource
  obtain ⟨N44,W,hN44word,hN44,hN44ne,hN44bound,hL,hL8,hLf,hLr,
    hUword,hW,hWne,hWf,hWr,hfull44⟩ := hsource
  have hopen := phase40_phase42_five_zero_opening_rows
    B C N L hB hC hN hCr rfl hm40 hm42 hL8
  have h44res : fiveResidual
      (N152CarrySeparation.NeutralRunInverse.aligned L 0 0)=W++[16] := by
    simpa only [hN44word] using hfull44
  obtain ⟨_,_,_,U1,h45p,hU1,hUne1,hUr1,hUf1,h46p,h47p,hportRest⟩ :=
    hcap.2.2.1
  have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2
  subst U1
  obtain ⟨hLaterEdges,Uold,h45old,hUold,hUoldne,hUoldr,h45r,h46old,
    hb46,hb47,hb48,hb49,hb50,hmap46,h47f,h47r,h48word,hmap48,
    h49f,h49r,h50word,hmap50⟩ := hkeep.2.2.2.2.2.1
  have hV : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1) := by
    intro a ha
    apply hb46 a
    rw [h46p,hUword]
    exact List.mem_append_left _ ha
  have h47four : Q 47=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1) :=
    h47p.trans (congrArg
      (fun V : List Nat => phase46Prefix
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 1)) hUword)
  have hlateHeads := phase46_phase48_four_source_heads W (Q 47) (Q 48) (Q 49)
    hV hb47 hb48 hWr h47four h48word hmap48
  obtain ⟨_,_,_,_,_,h49four,_⟩ := hcap.2.1
  exact ⟨B,C,N,U,W,rfl,rfl,hB,hC,hN,hCr,
    h40shape,h41whole,h42shape,h43whole,hm40,hm42,
    hopen.1,hopen.2.1,hopen.2.2,h45,hsourceSaved,hUword,hW,hWne,hWf,hWr,
    h44res,h46p,h47p,h48word,hmap48,hlateHeads.1,hlateHeads.2,h49four⟩

/-- The original phase12 terminal2 and actual phase33 second9 remain
explicit. The complete prior continuation is returned without reselection. -/
theorem returning_phase12_two_second9_five_zero_refinement
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineContinuationTrace Q ∧ FiveZeroRefinedTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase39_five_six_phase43_five_zero_refinement Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1⟩

#print axioms phase40_thirteen_source_head_lower
#print axioms phase40_phase42_five_zero_opening_rows
#print axioms phase46_phase48_four_source_heads
#print axioms returning_phase39_five_six_phase43_five_zero_refinement
#print axioms returning_phase12_two_second9_five_zero_refinement
end PhaseFortyThreeFiveZeroRefinement
end UniformCapLeftTailDynamics
