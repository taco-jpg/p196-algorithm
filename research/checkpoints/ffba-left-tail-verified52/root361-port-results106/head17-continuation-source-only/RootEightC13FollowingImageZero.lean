import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenThirteenNine
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyThreeEightFutureRows

/-! The SAME C53 head13 chain cannot have a zero reverse outlet on the
following phase60 image. Its literal state4 source would force K61
head16 with following head17 or18; full62 then conflicts with the
existing future row's zero following reverse outlet at R63 head11.
All original words and records are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenHeadSeventeenCollar
open PhaseFiftyThreeSeventeenThirteenNine
open PhaseSixtyThreeEightFutureRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenThirteenPositiveSixty

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem state_four_zero_image_head
    (U : List Nat) (hU : bounded U)
    (hUr : exitCarry U.reverse 1=0)
    (hState : Terminal16State (U++[10,13]) 4)
    (hImageZero : exitCarry (aligned U 1 1).reverse 0=0) :
    8≤(aligned U 1 1).headD 0 ∧ (aligned U 1 1).headD 0≤9 := by
  have hUne : U≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hUr
    omega
  obtain ⟨u,V,hUWord⟩ := List.exists_cons_of_ne_nil hUne
  have hV : bounded V := fun x hx => hU x
    (by rw [hUWord]; exact List.mem_cons_of_mem u hx)
  let v := exitCarry V.reverse 1
  have hv : v≤1 := reverse_bit V 1 hV (by decide)
  have hPort : (u+v)/10=0 := by
    simpa only [hUWord,List.reverse_cons,exit_append,exitCarry,v] using hUr
  have hu9 : u≤9 := by omega
  have hu3 : 3≤u := by
    have hh := (terminal16_head_bounds (U++[10,13]) 4 hState).1
    simp only [hUWord,List.cons_append,List.headD_cons] at hh
    omega
  have hNot : ¬(u=3 ∧ v=0) := by
    rintro ⟨hu,hv0⟩
    have hSuffix : exitCarry (V++[10,13]).reverse 1=0 := by
      have hVZero : exitCarry V.reverse 1=0 := hv0
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hVZero
    exact terminal16_deficit_reverse_zero_impossible (V++[10,13]) 4
      (by decide)
      (by simpa only [hUWord,hu,List.cons_append,Nat.reduceSub] using hState)
      hSuffix
  let g := (u+1)%10+(u+v)%10
  let H := aligned V ((u+1)/10) 1
  have hImage : aligned U 1 1=g::H := by
    rw [hUWord,aligned_cons] <;> rfl
  have hgPort : (g+exitCarry H.reverse 0)/10=0 := by
    simpa only [hImage,List.reverse_cons,exit_append,exitCarry] using hImageZero
  have hg9 : g≤9 := by omega
  have hg8 : 8≤g := by
    by_cases hu8 : u≤8
    · have hFirst : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
      have hSecond : (u+v)%10=u+v := Nat.mod_eq_of_lt (by omega)
      have hgLinear : g=2*u+1+v := by
        simp only [g,hFirst,hSecond]
        omega
      omega
    · have hu : u=9 := by omega
      have hv0 : v=0 := by omega
      have hgEq : g=9 := by
        simp only [g,hu,hv0,Nat.reduceAdd,Nat.reduceMod]
      omega
  simpa only [hImage,List.headD_cons] using And.intro hg8 hg9

private theorem phase60_zero_image_impossible
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenThirteenNineData Q C D E F K R A B)
    (hZero : exitCarry (aligned F.tail 1 1).reverse 0=0) : False := by
  have hBase := h.earlier.earlier.earlier
  have hCollar := h.earlier.earlier
  have hFuture := phase63_eight_existing_future_rows Q R A B
    hCollar.later65_69 hCollar.word63
  let I := aligned F.tail 1 1
  have hIZero : exitCarry I.reverse 0=0 := hZero
  have hFTail : bounded F.tail := fun x hx => hBase.third_bounded x
    (by rw [h.word59_tail]; exact List.mem_cons_of_mem 9 hx)
  have hBounds : 8≤I.headD 0 ∧ I.headD 0≤9 :=
    state_four_zero_image_head F.tail hFTail h.reverse59_following
      h.state59_following hZero
  have hIne : I≠[] := by
    intro hn
    have hh := hBounds.1
    simp only [hn,List.headD_nil] at hh
    omega
  obtain ⟨g,H,hIWord⟩ := List.exists_cons_of_ne_nil hIne
  have hg8 : 8≤g := by simpa only [hIWord,List.headD_cons] using hBounds.1
  have hg9 : g≤9 := by simpa only [hIWord,List.headD_cons] using hBounds.2
  have hImageF : aligned F 1 1=9::I := by
    calc
      aligned F 1 1=aligned (9::F.tail) 1 1 :=
        congrArg (fun W : List Nat => aligned W 1 1) h.word59_tail
      _=9::I := by
        rw [aligned_cons,h.reverse59_following] <;> rfl
  have hExitF : exitCarry (aligned F 1 1).reverse 0=0 := by
    rw [hImageF,List.reverse_cons,exit_append]
    change (9+exitCarry I.reverse 0)/10=0
    have hh : exitCarry I.reverse 0=0 := hZero
    simp only [hh,Nat.reduceAdd,Nat.reduceDiv]
  let J := paddedScan I 0 0 9 2
  have hKWord : K=16::J := by
    have hh := hBase.residual60
    change paddedScan (aligned F 1 1) 0 0
      (7+exitCarry (aligned F 1 1).reverse 0) 2=K at hh
    rw [hExitF,hImageF,padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hIZero] using hh.symm
  have hJ : bounded J := fun x hx => hBase.final_bounded x
    (by rw [hKWord]; exact List.mem_cons_of_mem 16 hx)
  have hJne : J≠[] := by
    intro hn
    have hh := padded_scan_length I 0 0 9 2
    change J.length=I.length+1 at hh
    simp only [hn,List.length_nil] at hh
    omega
  obtain ⟨b,V,hJWord⟩ := List.exists_cons_of_ne_nil hJne
  have hV : bounded V := fun x hx => hJ x
    (by rw [hJWord]; exact List.mem_cons_of_mem b hx)
  have hb : b=g+9 := by
    have hh : J.headD 0=(paddedScan I 0 0 9 2).headD 0 := rfl
    rw [hJWord,hIWord,padded_scan_cons] at hh
    have hMod : g%10=g := Nat.mod_eq_of_lt (by omega)
    simpa only [List.headD_cons,Nat.add_zero,hMod] using hh
  have hbCases : b=17 ∨ b=18 := by omega
  let t := exitCarry V.reverse 0
  have ht : t≤1 := reverse_bit V 0 hV (by decide)
  have hJReverse : exitCarry J.reverse 0=1 := by
    rw [hJWord,List.reverse_cons,exit_append]
    change (b+t)/10=1
    omega
  let I2 := aligned J 1 0
  have hKImage : aligned K 1 0=14::I2 := by
    rw [hKWord,aligned_cons,hJReverse] <;> rfl
  have hI2 : bounded I2 := fun x hx => hCollar.bounded61_image x
    (by rw [hKImage]; exact List.mem_cons_of_mem 14 hx)
  let z := (b+1)%10+(b+t)%10
  let H2 := aligned V ((b+1)/10) 0
  have hI2Word : I2=z::H2 := by
    simp only [I2,hJWord,aligned_cons,z,H2,t]
  have hH2 : bounded H2 := fun x hx => hI2 x
    (by rw [hI2Word]; exact List.mem_cons_of_mem z hx)
  have hz : 15≤z ∧ z≤18 := by
    have htCases : t=0 ∨ t=1 := by omega
    rcases hbCases with rfl|rfl <;>
      rcases htCases with rfl|rfl <;>
      simp only [z,Nat.reduceAdd,Nat.reduceMod] <;> decide
  have hH2Bit : exitCarry H2.reverse 0≤1 :=
    reverse_bit H2 0 hH2 (by decide)
  have hI2Reverse : exitCarry I2.reverse 0=1 := by
    rw [hI2Word,List.reverse_cons,exit_append]
    change (z+exitCarry H2.reverse 0)/10=1
    omega
  have hKImageReverse : exitCarry (aligned K 1 0).reverse 0=1 := by
    rw [hKImage,List.reverse_cons,exit_append,hI2Reverse] <;> rfl
  have hCut : 11::paddedScan I2 1 0 5 8=R++[16] := by
    have hh := hCollar.residual62
    rw [hKImageReverse,hKImage,padded_scan_cons,hI2Reverse] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  obtain ⟨r,T,hRWord⟩ := List.exists_cons_of_ne_nil hCollar.nonempty63_tail
  have hr : r=11 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut
    simpa only [hRWord,List.cons_append,List.headD_cons] using hh.symm
  subst r
  have hTZero : exitCarry T.reverse 1=0 := by
    have hh := hFuture.rows63_65_67
    simp only [hRWord,List.headD_cons,List.tail_cons] at hh
    rcases hh with h1|h2|h3|h4|h5|h6|h7|h8|h9 <;> omega
  have hRest : paddedScan I2 1 0 5 8=T++[16] := by
    have hh := congrArg (fun W : List Nat => W.tail) hCut
    simpa only [hRWord,List.cons_append,List.tail_cons] using hh
  have hTne : T≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hTZero
    omega
  obtain ⟨w,S,hTWord⟩ := List.exists_cons_of_ne_nil hTne
  have hw9 : w≤9 := by
    have hh : (w+exitCarry S.reverse 1)/10=0 := by
      simpa only [hTWord,List.reverse_cons,exit_append,exitCarry] using hTZero
    omega
  have hCell : (z+1)%10+5=w := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hRest
    rw [hI2Word,padded_scan_cons] at hh
    simpa only [hTWord,List.cons_append,List.headD_cons] using hh
  have hzCases : z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by omega
  rcases hzCases with rfl|rfl|rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hCell <;> omega

theorem phase53_head17_thirteen_phase60_image_positive
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenThirteenNineData Q C D E F K R A B) :
    exitCarry (aligned F.tail 1 1).reverse 0=1 := by
  have hBase := h.earlier.earlier.earlier
  have hImageF : aligned F 1 1=9::aligned F.tail 1 1 := by
    calc
      aligned F 1 1=aligned (9::F.tail) 1 1 :=
        congrArg (fun W : List Nat => aligned W 1 1) h.word59_tail
      _=9::aligned F.tail 1 1 := by
        rw [aligned_cons,h.reverse59_following] <;> rfl
  have hI : bounded (aligned F.tail 1 1) := fun x hx => hBase.image60_bounded x
    (by rw [hImageF]; exact List.mem_cons_of_mem 9 hx)
  have hBit : exitCarry (aligned F.tail 1 1).reverse 0≤1 :=
    reverse_bit (aligned F.tail 1 1) 0 hI (by decide)
  by_cases hZero : exitCarry (aligned F.tail 1 1).reverse 0=0
  · exact False.elim (phase60_zero_image_impossible Q C D E F K R A B h hZero)
  · omega

#print axioms phase53_head17_thirteen_phase60_image_positive
end PhaseFiftyThreeSeventeenThirteenPositiveSixty
end UniformCapLeftTailDynamics
