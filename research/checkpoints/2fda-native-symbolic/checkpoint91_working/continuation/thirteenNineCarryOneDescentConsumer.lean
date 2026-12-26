import P196.NeutralNineCap.EightBulkThirteenFourteenNineCarryOne
import P196.NeutralNineCap.EightBulkThirteenNineCarryOneDescent

/-! Preserve the complete original F18 profile while exposing the genuine
nine predecessor's carry-zero alternative or its next carry-one descent. -/
namespace NeutralNineCap.EightBulkThirteenFourteenNineDescent
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

def DescentOptions (R : Nat → List Nat) (T : List Nat) : Prop :=
  exitCarry T 1=0 ∨
    ∃ S D : List Nat, T=S++[9] ∧ exitCarry S 1=1 ∧
      word 3++R 3=D++[9,18,10,1,1,9,14,10,5,2,5,5] ∧ exitCarry D 0=0

def RootProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenNineCarryOne.RootProfile R Q ∧
    ∃ T : List Nat, Q=T++[9] ∧ DescentOptions R T

theorem returning_full_fourteen_fourteen_nine_descent
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ RootProfile R Q := by
  obtain ⟨Q,hP,hprofile⟩ :=
    EightBulkThirteenFourteenNineCarryOne.returning_full_fourteen_fourteen_nine_carry_one
      k R hk h P hroot hzero
  have hbase : EightBulkThirteenFourteenEightCarryProfile.RootProfile R Q := hprofile.1.1
  have hcorrelated : EightBulkThirteenFourteenZeroLateProfile.CorrelatedProfile R Q := hbase.1.1
  obtain ⟨T,hQsplit⟩ := hprofile.1.2
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hOpen : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hfullQ : word 0++R 0=Q++[13,14,14,13,6,11,10,5,5,5,1,4] := by
    simpa only [hP,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hQb : bounded Q := fun a ha => hOpen.source_bounded 0 (by decide) a (by
    rw [hfullQ]
    exact List.mem_append_left _ ha)
  have hTb : bounded T := fun a ha => hQb a (by rw [hQsplit]; exact List.mem_append_left [9] ha)
  have hcT : exitCarry T 1≤1 := exit_bound T 1 (by decide) hTb
  have hoptions : DescentOptions R T := by
    rcases bit (exitCarry T 1) hcT with h0|h1
    · exact Or.inl h0
    · obtain ⟨W,Y,N,_Q7,hWindow,hWzero,hAligned,hYzero,hNwindow,_hNcarry,
        _hrow1,_hrow2,hrow3,_hrow7,_hcarry7⟩ := hcorrelated.1
      have hWindow9 : W=window (T++[9]) 1 1 [3+exitCarry (T++[9]) 1] [9] [] := by
        simpa only [hQsplit] using hWindow
      obtain ⟨_N0,_Q70,_Q8,_P9,_P15,_P70,_P80,_V90,_c0,
        _h30,_hc30,_h70,_hc70,_h80,_h90,_hc90,_hcrop,hprefix,
        _h150,_hc150,_hlate,_h9late,_hc0,_hcb0,_hQ70,_hQ80,_hcrop0,_hP90,_hcb90,_hcases⟩ :=
        hcorrelated.2
      obtain ⟨P5,_P6,_P7,_P8,_V9,_c,_hc,_hcb,hrow5,hzero5,
        _h6,_h7,_hQ7,_hQ8,_hcrop7,_h9,_hP9⟩ := hprefix
      obtain ⟨S,D,hTsplit,hSone,hNsplit,hDzero⟩ :=
        EightBulkThirteenNineCarryOneDescent.thirteen_nine_carry_one_descent
          X C (fun _ => 9) hOpen (by rfl) T W Y N P5 hTb h1 hWindow9
          hWzero hAligned hYzero hNwindow hrow3 hrow5 hzero5
      refine Or.inr ⟨S,D,hTsplit,hSone,?_,hDzero⟩
      simpa only [hNsplit,List.append_assoc,List.cons_append,List.nil_append] using hrow3
  exact ⟨Q,hP,hprofile,T,hQsplit,hoptions⟩

theorem returning_cap_fourteen_fourteen_nine_descent
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ RootProfile R Q := by
  exact returning_full_fourteen_fourteen_nine_descent k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms returning_full_fourteen_fourteen_nine_descent
#print axioms returning_cap_fourteen_fourteen_nine_descent
end NeutralNineCap.EightBulkThirteenFourteenNineDescent
