import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME complete phase58 map with target prefix6,12 excludes source
head15 using its literal terminal state8. It forces source head11 with
reverse following port0 and retains the complete following map.
SOURCE_ONLY_NOT_COMPILED. No whole head13 or P196 exclusion is claimed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyEightSixTwelveEleven

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem six_first_rows (e a b : Nat)
    (he : e≤18) (ha : a≤1) (hb : b≤1)
    (hr : (e+a)/10=1)
    (hf : ((e+1)%10+(e+a)%10)%10+3+
      (((e+1)%10+(e+a)%10+b)/10)=6) :
    (e=11 ∧ a=0) ∨ (e=15 ∧ a=1) := by
  have heCases : e=9 ∨ e=10 ∨ e=11 ∨ e=12 ∨ e=13 ∨
      e=14 ∨ e=15 ∨ e=16 ∨ e=17 ∨ e=18 := by omega
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases heCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases haCases with rfl|rfl <;> rcases hbCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr hf <;> omega

private theorem fifteen_twelve_rows_impossible (x a b : Nat)
    (hx : x≤17) (ha : a≤1) (hb : b≤1)
    (hr : (x+a)/10=1)
    (hf : (((x+1)%10+(x+a)%10)+1)%10+2+
      (((x+1)%10+(x+a)%10+b)/10)=12) : False := by
  have hxCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨
      x=14 ∨ x=15 ∨ x=16 ∨ x=17 := by omega
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases haCases with rfl|rfl <;> rcases hbCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr hf <;> omega

private theorem fifteen_following_impossible (T V : List Nat)
    (hT : bounded T) (hI : bounded (aligned T 1 1))
    (hState : Terminal16State (T++[16,16]) 7)
    (hTr : exitCarry T.reverse 1=1)
    (hMap : paddedScan (aligned T 1 1) 1 1
      (2+exitCarry (aligned T 1 1).reverse 1) 4=12::(V++[10])) : False := by
  have hTne : T≠[] := by
    intro hn
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,hn,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  obtain ⟨x,A,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hA : bounded A := fun z hz => hT z
    (by rw [hTword]; exact List.mem_cons_of_mem x hz)
  have ha := reverse_bit A 1 hA (by decide)
  have hx : x≤17 := by
    simpa only [hTword,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (T++[16,16]) 7 hState).2
  have hr : (x+exitCarry A.reverse 1)/10=1 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hTr
  let g := (x+1)%10+(x+exitCarry A.reverse 1)%10
  let G := aligned A ((x+1)/10) 1
  have hIword : aligned T 1 1=g::G := by
    simp only [hTword,aligned_cons,g,G]
  have hG : bounded G := fun z hz => hI z
    (by rw [hIword]; exact List.mem_cons_of_mem g hz)
  have hb := reverse_bit G 1 hG (by decide)
  have hPort : exitCarry (aligned T 1 1).reverse 1=
      (g+exitCarry G.reverse 1)/10 := by
    rw [hIword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : (g+1)%10+2+(g+exitCarry G.reverse 1)/10=12 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hPort,hIword,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  exact fifteen_twelve_rows_impossible x (exitCarry A.reverse 1)
    (exitCarry G.reverse 1) hx ha hb hr (by simpa only [g] using hFirst)

theorem phase58_six_twelve_earlier_eleven (E V : List Nat)
    (hE : bounded E) (hEI : bounded (aligned E 1 1))
    (hState : Terminal16State (E++[16,16]) 8)
    (hEr : exitCarry E.reverse 1=1)
    (h58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=6::12::(V++[10])) :
    ∃ T, E=11::T ∧ bounded T ∧ bounded (aligned T 1 1) ∧
      exitCarry T.reverse 1=0 ∧
      Terminal16State (T++[16,16]) 3 ∧
      paddedScan (aligned T 1 1) 0 1
        (3+exitCarry (aligned T 1 1).reverse 1) 4=12::(V++[10]) := by
  have hEne : E≠[] := by
    intro hn
    have hh := congrArg List.length h58
    simp only [padded_scan_length,aligned_length,hn,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  obtain ⟨e,T,hEword⟩ := List.exists_cons_of_ne_nil hEne
  have he : e≤18 := hE e
    (by rw [hEword]; exact List.mem_cons_self)
  have hT : bounded T := fun z hz => hE z
    (by rw [hEword]; exact List.mem_cons_of_mem e hz)
  have ha := reverse_bit T 1 hT (by decide)
  have hErq : (e+exitCarry T.reverse 1)/10=1 := by
    simpa only [hEword,List.reverse_cons,exit_append,exitCarry] using hEr
  let g := (e+1)%10+(e+exitCarry T.reverse 1)%10
  let I := aligned T ((e+1)/10) 1
  have hEIword : aligned E 1 1=g::I := by
    simp only [hEword,aligned_cons,g,I]
  have hI : bounded I := fun z hz => hEI z
    (by rw [hEIword]; exact List.mem_cons_of_mem g hz)
  have hb := reverse_bit I 1 hI (by decide)
  have hPort : exitCarry (aligned E 1 1).reverse 1=
      (g+exitCarry I.reverse 1)/10 := by
    rw [hEIword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : g%10+3+(g+exitCarry I.reverse 1)/10=6 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h58
    rw [hPort,hEIword,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hRows := six_first_rows e (exitCarry T.reverse 1)
    (exitCarry I.reverse 1) he ha hb hErq (by simpa only [g] using hFirst)
  rcases hRows with h11|h15
  · have hE11 : E=11::T := by simpa only [h11.1] using hEword
    have hIdef : I=aligned T 1 1 := by
      simp only [I,h11.1,Nat.reduceAdd,Nat.reduceDiv]
    have hTI : bounded (aligned T 1 1) := by simpa only [hIdef] using hI
    have hs := reverse_bit (aligned T 1 1) 1 hTI (by decide)
    have hImage : aligned E 1 1=3::aligned T 1 1 := by
      rw [hE11,aligned_cons,h11.2] <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hZero : exitCarry (aligned E 1 1).reverse 1=0 := by
      rw [hImage,List.reverse_cons,exit_append]
      simp only [exitCarry]
      omega
    have hMod : (3+exitCarry (aligned T 1 1).reverse 1)%10=
        3+exitCarry (aligned T 1 1).reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hCut : paddedScan (aligned T 1 1) 0 1
        (3+exitCarry (aligned T 1 1).reverse 1) 4=12::(V++[10]) := by
      have hh := h58
      rw [hZero,hImage,padded_scan_cons] at hh
      have ht := (List.cons.inj hh).2
      simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using ht
    have hTstate : Terminal16State (T++[16,16]) 3 :=
      terminal16_normal_step (T++[16,16]) 8 11
        (by simpa only [hE11,List.cons_append] using hState)
        (by decide) (by decide)
    exact ⟨T,hE11,hT,hTI,h11.2,hTstate,hCut⟩
  · have hE15 : E=15::T := by simpa only [h15.1] using hEword
    have hIdef : I=aligned T 1 1 := by
      simp only [I,h15.1,Nat.reduceAdd,Nat.reduceDiv]
    have hTI : bounded (aligned T 1 1) := by simpa only [hIdef] using hI
    have hs := reverse_bit (aligned T 1 1) 1 hTI (by decide)
    have hImage : aligned E 1 1=12::aligned T 1 1 := by
      rw [hE15,aligned_cons,h15.2] <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hOne : exitCarry (aligned E 1 1).reverse 1=1 := by
      rw [hImage,List.reverse_cons,exit_append]
      simp only [exitCarry]
      omega
    have hMod : (12+exitCarry (aligned T 1 1).reverse 1)%10=
        2+exitCarry (aligned T 1 1).reverse 1 := by omega
    have hCut : paddedScan (aligned T 1 1) 1 1
        (2+exitCarry (aligned T 1 1).reverse 1) 4=12::(V++[10]) := by
      have hh := h58
      rw [hOne,hImage,padded_scan_cons] at hh
      have ht := (List.cons.inj hh).2
      simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using ht
    have hTstate : Terminal16State (T++[16,16]) 7 :=
      terminal16_normal_step (T++[16,16]) 8 15
        (by simpa only [hE15,List.cons_append] using hState)
        (by decide) (by decide)
    exact False.elim
      (fifteen_following_impossible T V hT hTI hTstate h15.2 hCut)

#print axioms phase58_six_twelve_earlier_eleven
end PhaseFiftyEightSixTwelveEleven
end UniformCapLeftTailDynamics
