import P196.NeutralNineCap.EightBulkTwoNinesPrefixBoundary
import P196.NeutralNineCap.EightBulkTail

/-! SOURCE ONLY. The eight-cell root suffix cannot be deleted cap-wise
throughout an actual return while keeping every original frame. The proof
uses the true closing prefix, the shortened family's own closing edge,
and its width equality derived from all actual edges.

No root-width lower bound is assumed, and the complete fixed bulk remains
inside every shortened row. This refutes this specific suffix-removal map;
it does not exclude the original family or a deeper boundary modification.
-/
namespace NeutralNineCap.EightBulkTwoNinesEightTailPeelBarrier

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

/-- Reuse the accepted all-cut width theorem after the explicit cut-zero
clock conversion. The family and every modular target remain unchanged. -/
private theorem full_row_width
    (k : Nat) (S : Nat → List Nat)
    (hS : EightBulkMass.ReturningRightCaps (304*k) S)
    (t : Nat) (ht : t<304*k) :
    (word t++S t).length=(word 0++S 0).length := by
  have hcut : ReturningRightCapsAt (304*k) 0 S := by
    intro j hj
    have he := hS j hj
    rw [existingEightTailWordNext] at he
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using he
  have hw := EightBulkWidth.returning_right_caps_width
    (304*k) 0 S hcut t ht
  have htlen : (word t).length=8 := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      using EightBulkWidth.wordAt_length 0 t
  have h0len : (word 0).length=8 := by rfl
  simp only [List.length_append,htlen,h0len,hw]

/-- The shortened family's genuine closing equation rules out an empty
free root. The accepted terminal theorem then fixes4 and its closing exit0. -/
private theorem returning_terminal_and_closing_exit
    (k : Nat) (S : Nat → List Nat) (hk : 0<k)
    (hS : EightBulkMass.ReturningRightCaps (304*k) S) :
    ∃ P, word 0++S 0=P++[4] ∧
      exitCarry (word (304*k-1)++S (304*k-1)) 0=0 := by
  let W := word (304*k-1)++S (304*k-1)
  obtain ⟨_hX,hW,_hL,_he,ho⟩ := existingClosingActualWindows k S hk hS
  change bounded W at hW
  have hb : exitCarry W 0≤1 := exit_bound W 0 (by decide) hW
  have hraw : NeutralRunInverse.aligned W 0 0++[2+exitCarry W 0+2]=
      [9]++(word 0++S 0) := by
    change window W 0 0 [2+exitCarry W 0] [] [2]=
      [9]++(word 0++S 0) at ho
    rw [odd_window] at ho
    simpa only [List.zipWith_cons_cons,List.zipWith_nil_left] using ho
  have hne : S 0≠[] := by
    intro hn
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hraw
    simp only [List.getLastD_concat,hn,List.append_nil] at hlast
    change 2+exitCarry W 0+2=9 at hlast
    omega
  rcases List.eq_nil_or_concat (S 0) with hn|⟨P,a,hP⟩
  · exact False.elim (hne hn)
  · rw [List.concat_eq_append] at hP
    have ha := (EightBulkTail.returning_right_cap_root_terminal_four
      k S hk hS P a hP).1
    have hroot : word 0++S 0=(word 0++P)++[4] := by
      simp only [hP,ha,List.append_assoc]
    have hcat : NeutralRunInverse.aligned W 0 0++[2+exitCarry W 0+2]=
        ([9]++word 0++P)++[4] := by
      simpa only [hroot,List.append_assoc] using hraw
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hcat
    simp only [List.getLastD_concat] at hlast
    exact ⟨word 0++P,hroot,by change exitCarry W 0=0; omega⟩

/-- Equal preserved full-prefix lengths identify the actual prefix of U.
The split is inside the full physical row, not an assumed free-cap cell. -/
private theorem middle_extends_shortened
    (U W T : List Nat)
    (he : U++[9,13,4,4,12,12,0]=W++T)
    (hl : U.length=W.length+1) :
    ∃ u, U=W++[u] := by
  rcases List.eq_nil_or_concat U with hn|⟨V,u,hV⟩
  · simp only [hn,List.length_nil] at hl
    omega
  · rw [List.concat_eq_append] at hV
    have hvl : V.length=W.length := by
      rw [hV,List.length_append] at hl
      simp only [List.length_cons,List.length_nil] at hl
      omega
    have hcat : V++([u]++[9,13,4,4,12,12,0])=W++T := by
      simpa only [hV,List.append_assoc] using he
    have hVW : V=W := List.append_inj_left hcat hvl
    exact ⟨u,by simpa only [hVW] using hV⟩

/-- Deleting the entire root zero-seven/eight-cell suffix at every phase
cannot yield another actual return in the unchanged frames. The real
closing prefix would need an even terminal4 from an odd last-cell sum. -/
theorem no_zero_seven_eight_tail_returning_suffix_deletion
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (S T : Nat → List Nat)
    (hdelete : ∀ t, t<304*k → R t=S t++T t)
    (hzero : T 0=[0,7,9,9,5,5,1,4]) :
    ¬EightBulkMass.ReturningRightCaps (304*k) S := by
  intro hS
  let z := 304*k-1
  let W := word z++S z
  have hz : z<304*k := by dsimp only [z]; omega
  have hdel0 : R 0=S 0++[0,7,9,9,5,5,1,4] := by
    simpa only [hzero] using hdelete 0 (by omega)
  have hroot :
      word 0++R 0=(word 0++S 0)++[0,7,9,9,5,5,1,4] := by
    simp only [hdel0,List.append_assoc]
  obtain ⟨_Q,U,_P1,_a,_hX,hY,_h1,_ha,hU,_hc1,_hQU,halign,hlenU,_hlenQ,_hlen1⟩ :=
    EightBulkTwoNinesPrefixBoundary.returning_zero_seven_prefix_boundary
      k R hk h (word 0++S 0) hroot
  have hwidth : W.length=(word 0++S 0).length :=
    full_row_width k S hS z hz
  have hlen : U.length=W.length+1 := by omega
  have hcat : U++[9,13,4,4,12,12,0]=W++T z := by
    calc
      U++[9,13,4,4,12,12,0]=word z++R z := hY.symm
      _=W++T z := by simp only [W,hdelete z hz,List.append_assoc]
  obtain ⟨u,hUW⟩ := middle_extends_shortened U W (T z) hcat hlen
  obtain ⟨P,hSroot,hW0⟩ := returning_terminal_and_closing_exit k S hk hS
  change exitCarry W 0=0 at hW0
  obtain ⟨_hXb,hYb,_hbound,_hwe,_hwo⟩ := existingClosingActualWindows k R hk h
  have hYbound : bounded (word z++R z) := hYb
  have hu : u≤18 := hYbound u (by
    change u∈word (304*k-1)++R (304*k-1)
    rw [hY,hUW]
    simp)
  have huq : u/10=1 := by
    have hh := hU
    rw [hUW,exit_append,hW0] at hh
    simpa only [exitCarry,Nat.add_zero] using hh
  have hlast_align : NeutralRunInverse.aligned U 0 1=
      NeutralRunInverse.aligned W 0 ((u+1)/10)++
        [u%10+(u+1)%10] := by
    rw [hUW,aligned_append,hW0]
    rfl
  have hfinal :
      NeutralRunInverse.aligned W 0 ((u+1)/10)++[u%10+(u+1)%10]=
        ([9]++P)++[4] := by
    simpa only [hlast_align,hSroot,List.append_assoc] using halign
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hfinal
  simp only [List.getLastD_concat] at hlast
  have hr : u%10=u-10 := by omega
  have hs : (u+1)%10=u-9 := by omega
  omega

#print axioms no_zero_seven_eight_tail_returning_suffix_deletion
end NeutralNineCap.EightBulkTwoNinesEightTailPeelBarrier
