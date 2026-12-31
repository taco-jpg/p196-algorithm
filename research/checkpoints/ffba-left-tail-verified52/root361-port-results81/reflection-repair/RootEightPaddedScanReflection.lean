import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact reflection of the complete aligned and padded scans.
The outgoing carry is retained in the reflected boundary coefficient.
The terminal-state consequence keeps the complete reflected output
and its literal final marker, including empty words.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PaddedScanReflection

private theorem reverse_zip_add
    (A B : List Nat) (hLength : A.length=B.length) :
    (List.zipWith (·+·) A B).reverse=
      List.zipWith (·+·) A.reverse B.reverse := by
  induction A generalizing B with
  | nil =>
    have hB : B=[] := List.eq_nil_of_length_eq_zero (by simpa only [List.length_nil] using hLength.symm)
    subst B
    rfl
  | cons a A ih =>
    cases B with
    | nil =>
      simp only [List.length_cons,List.length_nil] at hLength
      omega
    | cons b B =>
      have hTail : A.length=B.length := by
        simpa only [List.length_cons,Nat.succ.injEq] using hLength
      have hReverseLength : A.reverse.length=B.reverse.length := by
        simpa only [List.length_reverse] using hTail
      simp only [List.zipWith_cons_cons,List.reverse_cons]
      calc
        (List.zipWith (·+·) A B).reverse++[a+b]=
            List.zipWith (·+·) A.reverse B.reverse++[a+b] :=
          congrArg (fun W : List Nat => W++[a+b]) (ih B hTail)
        _=List.zipWith (·+·) (A.reverse++[a]) (B.reverse++[b]) :=
          (List.zipWith_append (f := Nat.add)
            (l₁ := A.reverse) (l₁' := [a])
            (l₂ := B.reverse) (l₂' := [b]) hReverseLength).symm

theorem aligned_reverse_exact (A : List Nat) (l h : Nat) :
    (aligned A l h).reverse=aligned A.reverse h l := by
  have hLength : (digits A l).length=((digits A.reverse h).reverse).length := by
    simp only [List.length_reverse,digits_length]
  have hReverse := reverse_zip_add (digits A l) (digits A.reverse h).reverse hLength
  calc
    (aligned A l h).reverse=
        List.zipWith (·+·) (digits A l).reverse (digits A.reverse h) := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
        List.reverse_reverse] using hReverse
    _=aligned A.reverse h l := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
        List.reverse_reverse] using
        (List.zipWith_comm_of_comm (f:=Nat.add) Nat.add_comm
          (l:=(digits A l).reverse) (l':=digits A.reverse h))

theorem padded_scan_reverse_carry_shift
    (G : List Nat) (i j b t : Nat) :
    (paddedScan G i j (b+exitCarry G.reverse j) t).reverse=
      paddedScan G.reverse j i (t+exitCarry G i) b := by
  have hLength :
      (digits G i++[t+exitCarry G i]).length=
      ((b+exitCarry G.reverse j)::(digits G.reverse j).reverse).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,
      List.length_reverse,digits_length]
  have hReverse := reverse_zip_add
    (digits G i++[t+exitCarry G i])
    ((b+exitCarry G.reverse j)::(digits G.reverse j).reverse) hLength
  calc
    (paddedScan G i j (b+exitCarry G.reverse j) t).reverse=
        List.zipWith (·+·)
          ((t+exitCarry G i)::(digits G i).reverse)
          (digits G.reverse j++[b+exitCarry G.reverse j]) := by
      simpa only [paddedScan,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.reverse_reverse,List.nil_append,List.singleton_append] using hReverse
    _=paddedScan G.reverse j i (t+exitCarry G i) b := by
      simpa only [paddedScan,List.reverse_reverse] using
        (List.zipWith_comm_of_comm (f:=Nat.add) Nat.add_comm
          (l:=(t+exitCarry G i)::(digits G i).reverse)
          (l':=digits G.reverse j++[b+exitCarry G.reverse j]))

theorem padded_scan_reflected_terminal_state
    (G X : List Nat) (i j b t : Nat)
    (hG : bounded G) (hi : i≤1) (hj : j≤1) (hb : b≤8)
    (hMap : paddedScan G i j (b+exitCarry G.reverse j) t=X) :
    Terminal16State (X.reverse++[8+i+b]) (t+j) := by
  have hReverse : X.reverse=
      paddedScan G.reverse j i (t+exitCarry G i) b := by
    rw [← hMap]
    exact padded_scan_reverse_carry_shift G i j b t
  have hGReverse : bounded G.reverse :=
    fun x hx => hG x (List.mem_reverse.mp hx)
  apply padded_terminal16_state G.reverse X.reverse j i
    (t+exitCarry G i) b (t+j) hGReverse hj hi hb
  · simp only [List.reverse_reverse]
    omega
  · exact hReverse

#print axioms aligned_reverse_exact
#print axioms padded_scan_reverse_carry_shift
#print axioms padded_scan_reflected_terminal_state
end PaddedScanReflection
end UniformCapLeftTailDynamics
