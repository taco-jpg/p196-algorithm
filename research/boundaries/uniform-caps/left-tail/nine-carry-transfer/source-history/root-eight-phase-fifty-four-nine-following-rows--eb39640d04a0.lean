import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact following rows of the SAME complete phase54/56/58 maps.
The source state2 and the actual reverse outlets are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace PhaseFiftyFourNineFollowingRows

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem scalar_rows
    (c cr ci d dr di e er ei : Nat)
    (hc : c≤12) (hcr : cr≤1) (hci : ci≤1)
    (hdr : dr≤1) (hdi : di≤1) (her : er≤1) (hei : ei≤1)
    (hC : (c+cr)/10=1)
    (hD : (d+dr)/10=0)
    (hE : (e+er)/10=0)
    (h54 : ((c+1)%10+(c+cr)%10)%10+
      (((c+1)%10+(c+cr)%10+ci)/10)=d)
    (h56 : ((d%10+(d+dr)%10)+1)%10+2+
      ((d%10+(d+dr)%10+di)/10)=e)
    (h58 : ((e+1)%10+(e+er)%10)%10+3+
      (((e+1)%10+(e+er)%10+ei)/10)=12) :
    (c=9 ∧ cr=1 ∧ d=0 ∧ dr=1 ∧ e=4 ∧ er=0) ∨
    (c=10 ∧ cr=1 ∧ d=2 ∧ dr=1 ∧ e=8 ∧ er=1) ∨
    (c=11 ∧ cr=0 ∧ d=3 ∧ dr=0 ∧ e=9 ∧ er=0) ∨
    (c=12 ∧ cr=0 ∧ d=5 ∧ dr=0 ∧ e=4 ∧ er=0) := by
  have hcCases : c=9 ∨ c=10 ∨ c=11 ∨ c=12 := by omega
  have hcrCases : cr=0 ∨ cr=1 := by omega
  have hciCases : ci=0 ∨ ci=1 := by omega
  have hdrCases : dr=0 ∨ dr=1 := by omega
  have hdiCases : di=0 ∨ di=1 := by omega
  have herCases : er=0 ∨ er=1 := by omega
  have heiCases : ei=0 ∨ ei=1 := by omega
  rcases hcCases with h9|h10|h11|h12
  · subst c
    apply Or.inl
    rcases hcrCases with rfl|rfl <;> rcases hciCases with rfl|rfl <;>
      rcases hdrCases with rfl|rfl <;> rcases hdiCases with rfl|rfl <;>
      rcases herCases with rfl|rfl <;> rcases heiCases with rfl|rfl <;>
      refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> omega
  · subst c
    apply Or.inr
    apply Or.inl
    rcases hcrCases with rfl|rfl <;> rcases hciCases with rfl|rfl <;>
      rcases hdrCases with rfl|rfl <;> rcases hdiCases with rfl|rfl <;>
      rcases herCases with rfl|rfl <;> rcases heiCases with rfl|rfl <;>
      refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> omega
  · subst c
    apply Or.inr
    apply Or.inr
    apply Or.inl
    rcases hcrCases with rfl|rfl <;> rcases hciCases with rfl|rfl <;>
      rcases hdrCases with rfl|rfl <;> rcases hdiCases with rfl|rfl <;>
      rcases herCases with rfl|rfl <;> rcases heiCases with rfl|rfl <;>
      refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> omega
  · subst c
    apply Or.inr
    apply Or.inr
    apply Or.inr
    rcases hcrCases with rfl|rfl <;> rcases hciCases with rfl|rfl <;>
      rcases hdrCases with rfl|rfl <;> rcases hdiCases with rfl|rfl <;>
      rcases herCases with rfl|rfl <;> rcases heiCases with rfl|rfl <;>
      refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> omega

def NineFollowingRows (C D E : List Nat) : Prop :=
  (C.headD 0=9 ∧ exitCarry C.tail.reverse 1=1 ∧
    D.headD 0=0 ∧ exitCarry D.tail.reverse 0=1 ∧
    E.headD 0=4 ∧ exitCarry E.tail.reverse 1=0) ∨
  (C.headD 0=10 ∧ exitCarry C.tail.reverse 1=1 ∧
    D.headD 0=2 ∧ exitCarry D.tail.reverse 0=1 ∧
    E.headD 0=8 ∧ exitCarry E.tail.reverse 1=1) ∨
  (C.headD 0=11 ∧ exitCarry C.tail.reverse 1=0 ∧
    D.headD 0=3 ∧ exitCarry D.tail.reverse 0=0 ∧
    E.headD 0=9 ∧ exitCarry E.tail.reverse 1=0) ∨
  (C.headD 0=12 ∧ exitCarry C.tail.reverse 1=0 ∧
    D.headD 0=5 ∧ exitCarry D.tail.reverse 0=0 ∧
    E.headD 0=4 ∧ exitCarry E.tail.reverse 1=0)

theorem phase54_56_58_nine_following_rows (C D E V : List Nat)
    (hC : bounded C) (hD : bounded D) (hE : bounded E)
    (hCI : bounded (aligned C 1 1))
    (hDI : bounded (aligned D 0 0))
    (hEI : bounded (aligned E 1 1))
    (hState : Terminal16State (C++[10,13]) 2)
    (hCr : exitCarry C.reverse 1=1)
    (hDr : exitCarry D.reverse 0=0)
    (hEr : exitCarry E.reverse 1=0)
    (h54 : paddedScan (aligned C 1 1) 0 0
      (exitCarry (aligned C 1 1).reverse 0) 2=D)
    (h56 : paddedScan (aligned D 0 0) 1 0
      (2+exitCarry (aligned D 0 0).reverse 0) 8=E++[16])
    (h58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=12::(V++[10])) :
    NineFollowingRows C D E := by
  have hCne : C≠[] := by
    intro hn
    have hLiteral : Terminal16State [10,13] 2 := by
      simpa only [hn,List.nil_append] using hState
    have hEight : Terminal16State [13] 8 :=
      terminal16_normal_step [13] 2 10 hLiteral (by decide) (by decide)
    have hFive : Terminal16State [] 5 :=
      terminal16_normal_step [] 8 13 hEight (by decide) (by decide)
    have hBad : (16:Nat)≤15 := by
      simpa only [List.nil_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds [] 5 hFive).2
    omega
  have hDne : D≠[] := by
    intro hn
    have hh := congrArg List.length h54
    simp only [padded_scan_length,aligned_length,hn,List.length_nil] at hh
    omega
  have hEne : E≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hEr
    omega
  obtain ⟨c,C2,hCWord⟩ := List.exists_cons_of_ne_nil hCne
  obtain ⟨d,D2,hDWord⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨e,E2,hEWord⟩ := List.exists_cons_of_ne_nil hEne
  have hC2 : bounded C2 := fun x hx => hC x
    (by rw [hCWord]; exact List.mem_cons_of_mem c hx)
  have hD2 : bounded D2 := fun x hx => hD x
    (by rw [hDWord]; exact List.mem_cons_of_mem d hx)
  have hE2 : bounded E2 := fun x hx => hE x
    (by rw [hEWord]; exact List.mem_cons_of_mem e hx)
  have hcr := reverse_bit C2 1 hC2 (by decide)
  have hdr := reverse_bit D2 0 hD2 (by decide)
  have her := reverse_bit E2 1 hE2 (by decide)
  have hc12 : c≤12 := by
    simpa only [hCWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (C++[10,13]) 2 hState).2
  have hCQ : (c+exitCarry C2.reverse 1)/10=1 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry] using hCr
  have hDQ : (d+exitCarry D2.reverse 0)/10=0 := by
    simpa only [hDWord,List.reverse_cons,exit_append,exitCarry] using hDr
  have hEQ : (e+exitCarry E2.reverse 1)/10=0 := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry] using hEr
  let gc := (c+1)%10+(c+exitCarry C2.reverse 1)%10
  let Gc := aligned C2 ((c+1)/10) 1
  let gd := d%10+(d+exitCarry D2.reverse 0)%10
  let Gd := aligned D2 (d/10) 0
  let ge := (e+1)%10+(e+exitCarry E2.reverse 1)%10
  let Ge := aligned E2 ((e+1)/10) 1
  have hCImage : aligned C 1 1=gc::Gc := by
    simp only [hCWord,aligned_cons,gc,Gc]
  have hDImage : aligned D 0 0=gd::Gd := by
    simp only [hDWord,aligned_cons,Nat.add_zero,gd,Gd]
  have hEImage : aligned E 1 1=ge::Ge := by
    simp only [hEWord,aligned_cons,ge,Ge]
  have hGc : bounded Gc := fun x hx => hCI x
    (by rw [hCImage]; exact List.mem_cons_of_mem gc hx)
  have hGd : bounded Gd := fun x hx => hDI x
    (by rw [hDImage]; exact List.mem_cons_of_mem gd hx)
  have hGe : bounded Ge := fun x hx => hEI x
    (by rw [hEImage]; exact List.mem_cons_of_mem ge hx)
  have hci := reverse_bit Gc 0 hGc (by decide)
  have hdi := reverse_bit Gd 0 hGd (by decide)
  have hei := reverse_bit Ge 1 hGe (by decide)
  have hCPort : exitCarry (aligned C 1 1).reverse 0=
      (gc+exitCarry Gc.reverse 0)/10 := by
    rw [hCImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hDPort : exitCarry (aligned D 0 0).reverse 0=
      (gd+exitCarry Gd.reverse 0)/10 := by
    rw [hDImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hEPort : exitCarry (aligned E 1 1).reverse 1=
      (ge+exitCarry Ge.reverse 1)/10 := by
    rw [hEImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hCell54 : gc%10+(gc+exitCarry Gc.reverse 0)/10=d := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h54
    rw [hCPort,hCImage,padded_scan_cons] at hh
    simpa only [hDWord,List.headD_cons,Nat.add_zero] using hh
  have hCell56 : (gd+1)%10+2+(gd+exitCarry Gd.reverse 0)/10=e := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h56
    rw [hDPort,hDImage,padded_scan_cons] at hh
    simpa only [hEWord,List.cons_append,List.headD_cons,Nat.add_assoc] using hh
  have hCell58 : ge%10+3+(ge+exitCarry Ge.reverse 1)/10=12 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h58
    rw [hEPort,hEImage,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hRows := scalar_rows c (exitCarry C2.reverse 1)
    (exitCarry Gc.reverse 0) d (exitCarry D2.reverse 0)
    (exitCarry Gd.reverse 0) e (exitCarry E2.reverse 1)
    (exitCarry Ge.reverse 1) hc12 hcr hci hdr hdi her hei hCQ hDQ hEQ
    (by simpa only [gc] using hCell54)
    (by simpa only [gd] using hCell56)
    (by simpa only [ge] using hCell58)
  simpa only [NineFollowingRows,hCWord,hDWord,hEWord,
    List.headD_cons,List.tail_cons] using hRows

#print axioms phase54_56_58_nine_following_rows
end PhaseFiftyFourNineFollowingRows
end UniformCapLeftTailDynamics
