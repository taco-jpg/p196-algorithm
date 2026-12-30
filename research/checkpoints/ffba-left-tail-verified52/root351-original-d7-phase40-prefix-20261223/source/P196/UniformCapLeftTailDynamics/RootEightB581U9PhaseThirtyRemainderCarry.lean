import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Couple the first cell of the SAME phase30 remainder to the phase31
reverse0 port. The fixed seven-cell prefix is not expanded here.
The tail T may be empty; its reverse1 inlet and the independent image
reverse0 inlet remain literal in the complete padded map.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseThirtyRemainderCarry

theorem phase30_remainder_carry_complement
    (R T S : List Nat) (s : Nat) (hs : s≤1)
    (hRWord : R=4::(8+s)::T)
    (hR : bounded R) (hS : bounded S)
    (hImage : bounded (aligned R 0 1))
    (hMap : paddedScan (aligned R 0 1) 1 0
      (2+exitCarry (aligned R 0 1).reverse 0) 2=S) :
    exitCarry S.reverse 0+(8+s+exitCarry T.reverse 1)/10=1 := by
  let A := (8+s)::T
  have hR4 : R=4::A := hRWord
  have hT : bounded T := fun z hz => hR z
    (by rw [hRWord]
        exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem (8+s) hz))
  let v := exitCarry T.reverse 1
  have hv : v≤1 := exit_bound T.reverse 1 (by decide)
    (fun z hz => hT z (List.mem_reverse.mp hz))
  let w := (8+s+v)/10
  have hw : w≤1 := by dsimp only [w]; omega
  have hAReverse : exitCarry A.reverse 1=w := by
    simp only [A,List.reverse_cons,exit_append,exitCarry,w,v]
  let G := aligned A 0 1
  have hMod : (4+w)%10=4+w := by omega
  have hHead : 4+(4+w)=8+w := by omega
  have hForm : aligned R 0 1=(8+w)::G := by
    rw [hR4]
    simpa only [hAReverse,hMod,hHead,G,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using aligned_cons 4 A 0 1
  have hG : bounded G := fun z hz => hImage z
    (by rw [hForm]; exact List.mem_cons_of_mem (8+w) hz)
  let b := exitCarry G.reverse 0
  have hb : b≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hImageReverse : exitCarry (aligned R 0 1).reverse 0=(8+w+b)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,b]
  let y := (8+w+1)%10+(2+(8+w+b)/10)
  let H := paddedScan G ((8+w+1)/10) 0 ((8+w+b)%10) 2
  have hSWord : S=y::H := by
    have hh := hMap
    rw [hImageReverse,hForm,padded_scan_cons] at hh
    simpa only [y,H,b] using hh.symm
  have hH : bounded H := fun z hz => hS z
    (by rw [hSWord]; exact List.mem_cons_of_mem y hz)
  let c := exitCarry H.reverse 0
  have hc : c≤1 := exit_bound H.reverse 0 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hTarget : exitCarry S.reverse 0=(y+c)/10 := by
    simp only [hSWord,List.reverse_cons,exit_append,exitCarry,c]
  have hwCases : w=0 ∨ w=1 := by omega
  have hResult : exitCarry S.reverse 0+w=1 := by
    rcases hwCases with hw0|hw1
    · have hy : y=11 := by dsimp only [y]; omega
      rw [hTarget]
      omega
    · have hy : y≤3 := by dsimp only [y]; omega
      rw [hTarget]
      omega
  exact hResult

theorem phase30_phase28_carry_correlation
    (R T S : List Nat) (q s : Nat) (hs : s≤1)
    (hRWord : R=4::(8+s)::T)
    (hR : bounded R) (hS : bounded S)
    (hImage : bounded (aligned R 0 1))
    (hMap : paddedScan (aligned R 0 1) 1 0
      (2+exitCarry (aligned R 0 1).reverse 0) 2=S)
    (hCorrelation :
      (q=0 ∧ exitCarry T.reverse 1=s) ∨
      (q=1 ∧ exitCarry T.reverse 1+s=1)) :
    (q=0 ∧ exitCarry S.reverse 0+s=1) ∨
    (q=1 ∧ exitCarry S.reverse 0=1) := by
  have hComplement := phase30_remainder_carry_complement
    R T S s hs hRWord hR hS hImage hMap
  rcases hCorrelation with ⟨hq0,hvs⟩|⟨hq1,hSum⟩
  · left
    refine ⟨hq0,?_⟩
    have hsCases : s=0 ∨ s=1 := by omega
    rcases hsCases with hs0|hs1 <;> omega
  · right
    exact ⟨hq1,by omega⟩

#print axioms phase30_remainder_carry_complement
#print axioms phase30_phase28_carry_correlation
end B581U9PhaseThirtyRemainderCarry
end UniformCapLeftTailDynamics
