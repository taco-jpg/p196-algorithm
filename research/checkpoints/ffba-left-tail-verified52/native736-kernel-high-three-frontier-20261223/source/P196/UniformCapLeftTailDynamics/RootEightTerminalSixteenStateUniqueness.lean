import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge

/-! Uniqueness of the natural terminal16 balance on one complete word.
The appended terminal coefficient is retained. The output word need not
be assumed bounded: its tail is bounded by the state witness itself.
No inverse, finite checker, census, or native evaluation is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open Agent2Exterior
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TerminalSixteenStateUniqueness

theorem phase38_scan_alternating_mod_eleven
    (F : List Nat) (i p : Nat) :
    alternatingSum (phase38Scan F i p) % 11 =
      ((p : Int)+(i : Int)-(exitCarry F.reverse 0 : Int)+
        8*paritySign F.length) % 11 := by
  induction F generalizing i p with
  | nil =>
    change ((8+i+p : Nat) : Int) % 11 =
      ((p : Int)+(i : Int)-(0 : Int)+8*(1 : Int)) % 11
    omega
  | cons a A ih =>
    have hTail := ih ((a+i)/10) ((a+exitCarry A.reverse 0)%10)
    have hForward := Nat.mod_add_div (a+i) 10
    have hReflected := Nat.mod_add_div (a+exitCarry A.reverse 0) 10
    have hReverse :
        exitCarry (a::A).reverse 0=(a+exitCarry A.reverse 0)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    rw [phase38_scan_cons]
    simp only [alternatingSum,List.length_cons,paritySign,hReverse,
      Int.ofNat_add]
    omega

theorem phase38_scan_bounded_of_pad
    (F : List Nat) (i p : Nat)
    (hF : bounded F) (hi : i≤1) (hp : p≤9) :
    bounded (phase38Scan F i p) := by
  induction F generalizing i p with
  | nil =>
    change bounded [8+i+p]
    intro x hx
    have he : x=8+i+p := List.mem_singleton.mp hx
    omega
  | cons a A ih =>
    have ha : a≤18 := hF a List.mem_cons_self
    have hA : bounded A := fun x hx => hF x (List.mem_cons_of_mem a hx)
    have hiNext : (a+i)/10≤1 := by omega
    have hMod : (a+exitCarry A.reverse 0)%10<10 :=
      Nat.mod_lt _ (by decide)
    have hPadNext : (a+exitCarry A.reverse 0)%10≤9 := by omega
    have hTail := ih ((a+i)/10) ((a+exitCarry A.reverse 0)%10)
      hA hiNext hPadNext
    rw [phase38_scan_cons]
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · have hd : (a+i)%10<10 := Nat.mod_lt _ (by decide)
      omega
    · exact hTail x hx

theorem terminal16_tail_bounded
    (U : List Nat) (b : Nat) (hState : Terminal16State U b) :
    bounded U.tail := by
  obtain ⟨F,i,p,hF,hi,_,hMap⟩ := hState
  cases U with
  | nil =>
    intro x hx
    cases hx
  | cons y U =>
    cases F with
    | nil =>
      have hLength := congrArg List.length hMap
      simp only [List.cons_append,List.length_cons,List.length_append,
        List.length_nil,phase38Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left] at hLength
      omega
    | cons a A =>
      have ha : a≤18 := hF a List.mem_cons_self
      have hA : bounded A := fun x hx => hF x (List.mem_cons_of_mem a hx)
      have hiNext : (a+i)/10≤1 := by omega
      have hMod : (a+exitCarry A.reverse 0)%10<10 :=
        Nat.mod_lt _ (by decide)
      have hTailBound := phase38_scan_bounded_of_pad A ((a+i)/10)
        ((a+exitCarry A.reverse 0)%10) hA hiNext (by omega)
      have hTail : U++[16]=phase38Scan A ((a+i)/10)
          ((a+exitCarry A.reverse 0)%10) := by
        have he := congrArg List.tail hMap
        simpa only [List.cons_append,phase38_scan_cons,List.tail_cons] using he
      intro x hx
      have hMem : x∈U := by simpa only [List.tail_cons] using hx
      apply hTailBound x
      rw [←hTail]
      exact List.mem_append_left [16] hMem

theorem terminal16_state_mod_eleven
    (U : List Nat) (b : Nat) (hState : Terminal16State U b) :
    ((b : Int)+8*paritySign U.length) % 11 =
      alternatingSum (U++[16]) % 11 := by
  obtain ⟨F,i,p,_,_,hBalance,hMap⟩ := hState
  have hScanLength : (phase38Scan F i p).length=F.length+1 :=
    padded_scan_length F i 0 p 8
  have hLength : F.length=U.length := by
    have he := congrArg List.length hMap
    rw [hScanLength] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hMod := phase38_scan_alternating_mod_eleven F i p
  rw [←hMap,hLength] at hMod
  omega

theorem terminal16_empty_iff (b : Nat) :
    Terminal16State [] b ↔ b=8 := by
  constructor
  · intro hState
    have hMod := terminal16_state_mod_eleven [] b hState
    have hHead := terminal16_head_bounds [] b hState
    change ((b : Int)+8) % 11=(16 : Int) % 11 at hMod
    change b≤16+1 ∧ 16≤b+10 at hHead
    omega
  · intro hb
    subst b
    refine ⟨[],0,8,?_,by decide,by decide,?_⟩
    · intro x hx
      cases hx
    · rfl

theorem terminal16_eleven_apart_impossible
    (U : List Nat) (b : Nat)
    (hLow : Terminal16State U b)
    (hHigh : Terminal16State U (b+11)) : False := by
  cases U with
  | nil =>
    have hLowEight := (terminal16_empty_iff b).mp hLow
    have hHighEight := (terminal16_empty_iff (b+11)).mp hHigh
    omega
  | cons y A =>
    have hA : bounded A := by
      simpa only [List.tail_cons] using terminal16_tail_bounded (y::A) b hLow
    have hUpper : y≤b+10 := by
      simpa only [List.cons_append,List.headD_cons] using
        (terminal16_head_bounds (y::A) b hLow).2
    have hLower : b+11≤y+1 := by
      simpa only [List.cons_append,List.headD_cons] using
        (terminal16_head_bounds (y::A) (b+11) hHigh).1
    have hCell : y=b+10 := by omega
    have hDeficitCell : (b+11)-1=y := by omega
    have hExcess : Terminal16State ((b+10)::A) b := by
      simpa only [hCell] using hLow
    have hDeficit : Terminal16State (((b+11)-1)::A) (b+11) := by
      simpa only [hDeficitCell] using hHigh
    have hReverseBit : exitCarry A.reverse 1≤1 :=
      exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    by_cases hZero : exitCarry A.reverse 1=0
    · exact terminal16_deficit_reverse_zero_impossible A (b+11)
        (by omega) hDeficit hZero
    · have hOne : exitCarry A.reverse 1=1 := by omega
      exact terminal16_excess_reverse_impossible A b hExcess hA hOne

theorem terminal16_state_unique
    (U : List Nat) (b c : Nat)
    (hB : Terminal16State U b) (hC : Terminal16State U c) : b=c := by
  have hModB := terminal16_state_mod_eleven U b hB
  have hModC := terminal16_state_mod_eleven U c hC
  have hHeadB := terminal16_head_bounds U b hB
  have hHeadC := terminal16_head_bounds U c hC
  have hCases : b=c ∨ b+11=c ∨ c+11=b := by omega
  rcases hCases with hEqual|hBC|hCB
  · exact hEqual
  · exact False.elim (terminal16_eleven_apart_impossible U b hB
      (by simpa only [hBC] using hC))
  · exact False.elim (terminal16_eleven_apart_impossible U c hC
      (by simpa only [hCB] using hB))

#print axioms phase38_scan_alternating_mod_eleven
#print axioms phase38_scan_bounded_of_pad
#print axioms terminal16_tail_bounded
#print axioms terminal16_state_mod_eleven
#print axioms terminal16_empty_iff
#print axioms terminal16_eleven_apart_impossible
#print axioms terminal16_state_unique
end TerminalSixteenStateUniqueness
end UniformCapLeftTailDynamics
