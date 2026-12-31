import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyOneFifteenSixteenCut
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtySevenTenSourceEleven

/-! SAME phase33/35 witnesses in the phase37 head10 / source11 branch.
The complete earlier and later records remain hypotheses and outputs.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open B581DPhaseThirtyOneFifteenSixteenCut
open B581DPhaseThirtySevenTenSourceEleven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadTenSourceElevenEarlierCut

private theorem head_word (L : List Nat) (n : Nat)
    (hL : L≠[]) (hn : L.headD 0=n) : L=n::L.tail := by
  cases L with
  | nil => exact False.elim (hL rfl)
  | cons x A => exact congrArg (fun k : Nat => k::A) hn

private theorem phase34_decimal (x b q : Nat)
    (hx0 : 5≤x) (hx8 : x≤8) (hb : b≤1) (hq : q≤1) :
    x%10+(x+b)%10=2*x+b ∧ x/10=0 ∧
    (2*x+b+q)/10=1 ∧
    (2*x+b+1)%10+6=2*x+b-3 ∧
    7≤2*x+b-3 ∧ 2*x+b-3≤14 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem positive_phase35_lower (x b r : Nat)
    (hx0 : 5≤x) (hx8 : x≤8) (hb : b≤1) (hr : r≤1)
    (hPositive : (2*x+b-3+r)/10=1) :
    6≤x ∧ 9≤2*x+b-3 := by
  constructor <;> omega

private theorem phase36_ten_decimal (b q : Nat) (hb : b≤1) (hq : q≤1) :
    (10+1)%10+(10+b)%10=1+b ∧
    (1+b+q)/10=0 ∧ (1+b)%10+4=5+b := by
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem phase38_small_decimal (b e q : Nat)
    (hb : b≤1) (he : e≤1) (hq : q≤1) :
    (5+b+e)/10=0 ∧
    (5+b+1)%10+(5+b+e)%10=11+2*b+e ∧
    (5+b+1)/10=0 ∧
    (11+2*b+e+q)/10=1 ∧
    (11+2*b+e)%10+2=3+2*b+e := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem small_target_reverse (b e q : Nat)
    (hb : b≤1) (he : e≤1) (hq : q≤1) :
    (3+2*b+e+q)/10=0 := by
  omega

private theorem phase35_ten_impossible
    (W V P Z U T S L : List Nat) (a : Nat)
    (hEarly : FifteenSixteenSourceData W V P Z)
    (hLate : HeadTenSourceElevenData Z U T S L a)
    (hPReverse : exitCarry P.tail.reverse 1=1)
    (hPNe : P.tail≠[]) (hPTen : P.tail.headD 0=10) : False := by
  have hPWord : P.tail=10::P.tail.tail :=
    head_word P.tail 10 hPNe hPTen
  have hBTail : bounded P.tail.tail := fun x hx =>
    hEarly.earlier.tail35_bounded x
      (by rw [hPWord]; exact List.mem_cons_of_mem 10 hx)
  let b := exitCarry P.tail.tail.reverse 1
  have hb : b≤1 := exit_bound P.tail.tail.reverse 1 (by decide)
    (fun x hx => hBTail x (List.mem_reverse.mp hx))
  let G := aligned P.tail.tail 1 1
  have hFirst36 := (phase36_ten_decimal b 0 hb (by decide)).1
  have hImage36 : aligned P.tail 1 1=(1+b)::G := by
    rw [hPWord,aligned_cons]
    change ((10+1)%10+(10+b)%10)::G=(1+b)::G
    rw [hFirst36]
  have hG : bounded G := fun x hx => hEarly.earlier.image36_tail_bounded x
    (by rw [hImage36]; exact List.mem_cons_of_mem (1+b) hx)
  let q := exitCarry G.reverse 0
  have hq : q≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  obtain ⟨_,hImageDiv,hTargetHead⟩ := phase36_ten_decimal b q hb hq
  have hImageReverse : exitCarry (aligned P.tail 1 1).reverse 0=0 := by
    simpa only [hImage36,List.reverse_cons,exit_append,exitCarry,q] using hImageDiv
  have hFull36 :
      (5+b)::paddedScan G ((1+b)/10) 0 ((1+b+q)%10) 2=Z.tail++[4] := by
    have hh := hEarly.earlier.phase36_tail_map
    rw [hEarly.target33_reverse,hPReverse,hImageReverse,hImage36,
      padded_scan_cons] at hh
    change ((1+b)%10+4)::paddedScan G ((1+b)/10) 0
      ((1+b+q)%10) 2=Z.tail++[4] at hh
    simpa only [hTargetHead] using hh
  have hENe : Z.tail≠[] := by
    intro hNil
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull36
    have hBad : 5+b=4 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    omega
  have hEBase : Z.tail=Z.tail.headD 0::Z.tail.tail :=
    head_word Z.tail (Z.tail.headD 0) hENe rfl
  have hEHead : Z.tail.headD 0=5+b := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull36
    rw [hEBase,List.cons_append] at hh
    simpa only [List.headD_cons] using hh.symm
  have hEWord : Z.tail=(5+b)::Z.tail.tail :=
    head_word Z.tail (5+b) hENe hEHead
  have hETail : bounded Z.tail.tail := fun x hx =>
    hEarly.earlier.tail37_bounded x
      (by rw [hEWord]; exact List.mem_cons_of_mem (5+b) hx)
  let e := exitCarry Z.tail.tail.reverse 0
  have he : e≤1 := exit_bound Z.tail.tail.reverse 0 (by decide)
    (fun x hx => hETail x (List.mem_reverse.mp hx))
  obtain ⟨hEZero,hImageHead,hImageForward,_,_⟩ :=
    phase38_small_decimal b e 0 hb he (by decide)
  have hEReverse : exitCarry Z.tail.reverse 0=0 := by
    rw [hEWord,List.reverse_cons,exit_append]
    exact hEZero
  let N := aligned Z.tail.tail 0 0
  have hImage38 : aligned Z.tail 1 0=(11+2*b+e)::N := by
    rw [hEWord,aligned_cons]
    change ((5+b+1)%10+(5+b+e)%10)::
      aligned Z.tail.tail ((5+b+1)/10) 0=(11+2*b+e)::N
    rw [hImageHead,hImageForward]
  obtain ⟨s,r,v,c,k,hsDef,hrDef,hvDef,hcDef,hkDef,hsBound,hrBound,
    hvBound,hcBound,hkBound,hPositive,hCases,hZWord,hUWord,hTWord,hSWord,
    hImageZ,hImageZR,hImageU,hImageUR,hImage42,hMap38,hMap40,hMap42,
    hState41,hTailState41⟩ := hLate.literal_cut
  have hImageTail : bounded (aligned Z.tail 1 0) := fun x hx =>
    hLate.full_data.image38_bounded x
      (by rw [hImageZ]; exact List.mem_cons_of_mem (1+s) hx)
  have hN : bounded N := fun x hx => hImageTail x
    (by rw [hImage38]; exact List.mem_cons_of_mem (11+2*b+e) hx)
  let z := exitCarry N.reverse 0
  have hz : z≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  obtain ⟨_,_,_,hDiv38,hHead38⟩ := phase38_small_decimal b e z hb he hz
  have hImageReverse38 : exitCarry (aligned Z.tail 1 0).reverse 0=1 := by
    simpa only [hImage38,List.reverse_cons,exit_append,exitCarry,z] using hDiv38
  have hs0 : s=0 := hsDef.trans hEReverse
  have hv1 : v=1 := hvDef.trans hImageReverse38
  let R := phase38Scan N ((11+2*b+e)/10) ((11+2*b+e+z)%10)
  have hFull38 : (3+2*b+e)::R=U.tail := by
    have hh := hMap38
    rw [hs0,hv1,hImage38,phase38_scan_cons] at hh
    change ((11+2*b+e)%10+2)::R=U.tail at hh
    simpa only [hHead38] using hh
  have hUTail : bounded U.tail := fun x hx => hLate.full_data.bounded39 x
    (by rw [hUWord]; exact List.mem_cons_of_mem (4+s) hx)
  have hR : bounded R := fun x hx => hUTail x
    (by rw [←hFull38]; exact List.mem_cons_of_mem (3+2*b+e) hx)
  let ro := exitCarry R.reverse 1
  have hro : ro≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hOutputZero : exitCarry U.tail.reverse 1=0 := by
    rw [←hFull38]
    simpa only [List.reverse_cons,exit_append,exitCarry,ro] using
      small_target_reverse b e ro hb he hro
  have hr0 : r=0 := hrDef.trans hOutputZero
  have hBad : (1 : Nat)≤0 := by
    simpa only [hs0,hr0,Nat.add_zero] using hPositive
  exact (by decide : ¬(1 : Nat)≤0) hBad

structure EarlierHeadTenSourceElevenData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : FifteenSixteenSourceData W V P Z
  later : HeadTenSourceElevenData Z U T S L a
  phase35_tail_reverse : exitCarry P.tail.reverse 1=1
  phase33_tail_bounds : 6≤V.tail.headD 0 ∧ V.tail.headD 0≤8
  phase35_tail_nonempty : P.tail≠[]
  phase35_tail_bounds : 9≤P.tail.headD 0 ∧ P.tail.headD 0≤14
  phase35_tail_not_ten : P.tail.headD 0≠10
  exact_phase34_head :
    P.tail.headD 0=2*V.tail.headD 0+exitCarry V.tail.tail.reverse 1-3

theorem phase37_ten_source_eleven_earlier_restriction
    (W V P Z U T S L : List Nat) (a : Nat)
    (hEarly : FifteenSixteenSourceData W V P Z)
    (hLate : HeadTenSourceElevenData Z U T S L a) :
    EarlierHeadTenSourceElevenData W V P Z U T S L a := by
  have hPReverse : exitCarry P.tail.reverse 1=1 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hEarly.word37
    have hEquation : 10=9+exitCarry P.tail.reverse 1 := by
      simpa only [hLate.source37_head,List.headD_cons] using hh
    omega
  have hJNe : V.tail≠[] := by
    intro hNil
    have hBad : (5 : Nat)≤0 := by
      simpa only [hNil,List.headD_nil] using hEarly.target33_bounds.1
    exact (by decide : ¬(5 : Nat)≤0) hBad
  have hBNe : P.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hEarly.earlier.phase34_tail_map
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    have hLen : V.tail.length=0 := by
      simp only [hNil,List.length_append,List.length_cons,List.length_nil] at hh
      omega
    exact hJNe (List.length_eq_zero.mp hLen)
  let x := V.tail.headD 0
  have hx0 : 5≤x := hEarly.target33_bounds.1
  have hx8 : x≤8 := hEarly.target33_bounds.2
  have hJWord : V.tail=x::V.tail.tail := head_word V.tail x hJNe rfl
  have hJTail : bounded V.tail.tail := fun y hy =>
    hEarly.earlier.tail33_bounded y
      (by rw [hJWord]; exact List.mem_cons_of_mem x hy)
  let b := exitCarry V.tail.tail.reverse 1
  have hb : b≤1 := exit_bound V.tail.tail.reverse 1 (by decide)
    (fun y hy => hJTail y (List.mem_reverse.mp hy))
  let G := aligned V.tail.tail 0 1
  obtain ⟨hFirst,hForward,_,_,_,_⟩ :=
    phase34_decimal x b 0 hx0 hx8 hb (by decide)
  have hImage34 : aligned V.tail 0 1=(2*x+b)::G := by
    rw [hJWord,aligned_cons]
    change (x%10+(x+b)%10)::aligned V.tail.tail (x/10) 1=(2*x+b)::G
    rw [hFirst,hForward]
  have hG : bounded G := fun y hy =>
    hEarly.earlier.image34_tail_bounded y
      (by rw [hImage34]; exact List.mem_cons_of_mem (2*x+b) hy)
  let q := exitCarry G.reverse 1
  have hq : q≤1 := exit_bound G.reverse 1 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  obtain ⟨_,_,hImageDiv,hTargetHead,hyLower,hyUpper⟩ :=
    phase34_decimal x b q hx0 hx8 hb hq
  have hImageReverse : exitCarry (aligned V.tail 0 1).reverse 1=1 := by
    simpa only [hImage34,List.reverse_cons,exit_append,exitCarry,q] using hImageDiv
  have hPBase : P.tail=P.tail.headD 0::P.tail.tail :=
    head_word P.tail (P.tail.headD 0) hBNe rfl
  have hPHead : P.tail.headD 0=2*x+b-3 := by
    have hh := hEarly.earlier.phase34_tail_map
    rw [hEarly.target33_reverse,hImageReverse,hImage34,padded_scan_cons] at hh
    have heq := congrArg (fun A : List Nat => A.headD 0) hh
    rw [hPBase,List.cons_append] at heq
    change (2*x+b+1)%10+6=P.tail.headD 0 at heq
    exact heq.symm.trans hTargetHead
  have hPWord : P.tail=(2*x+b-3)::P.tail.tail :=
    head_word P.tail (2*x+b-3) hBNe hPHead
  have hPTail : bounded P.tail.tail := fun y hy =>
    hEarly.earlier.tail35_bounded y
      (by rw [hPWord]; exact List.mem_cons_of_mem (2*x+b-3) hy)
  let r := exitCarry P.tail.tail.reverse 1
  have hr : r≤1 := exit_bound P.tail.tail.reverse 1 (by decide)
    (fun y hy => hPTail y (List.mem_reverse.mp hy))
  have hPositive : (2*x+b-3+r)/10=1 := by
    have hh := hPReverse
    rw [hPWord,List.reverse_cons,exit_append] at hh
    exact hh
  obtain ⟨hxLower,hyPositive⟩ := positive_phase35_lower x b r hx0 hx8 hb hr hPositive
  have hNotTen : P.tail.headD 0≠10 := by
    intro hTen
    exact phase35_ten_impossible W V P Z U T S L a
      hEarly hLate hPReverse hBNe hTen
  refine ⟨hEarly,hLate,hPReverse,⟨hxLower,hx8⟩,hBNe,?_,hNotTen,?_⟩
  · constructor
    · exact hPHead.symm ▸ hyPositive
    · exact hPHead.symm ▸ hyUpper
  · exact hPHead

end B581DHeadTenSourceElevenEarlierCut
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DHeadTenSourceElevenEarlierCut.phase37_ten_source_eleven_earlier_restriction
