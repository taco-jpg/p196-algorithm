import P196.N228RootSuffixObstruction.Bridge

/-! A genuine zero-carry aligned prefix forces carry one through the
following low-nine, high-zero window. The opposite boundary is arbitrary. -/
namespace NeutralNineCap.EightBulkAlignedZeroNineWindowCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem aligned_zero_positive (a c : Nat)
    (hzero : (a+c)/10=0) :
    1≤(a+c)%10+(a+1)%10 := by
  have hsmall : a+c<10 := by omega
  have hmod : (a+c)%10=a+c := Nat.mod_eq_of_lt hsmall
  rw [hmod]
  by_cases heq : a=9
  · have hc : c=0 := by omega
    simp only [heq,hc,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
    omega
  · have ha : a+1<10 := by omega
    rw [Nat.mod_eq_of_lt ha]
    omega

private theorem aligned_last (U : List Nat) (a : Nat) :
    aligned (U++[a]) 0 1=
      aligned U 0 ((a+1)/10)++[(a+exitCarry U 0)%10+(a+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem zero_aligned_last_positive (X Y : List Nat)
    (hX : exitCarry X 0=0) (hY : Y=aligned X 0 1)
    (hYzero : exitCarry Y 1=0) :
    ∃ U : List Nat, ∃ y : Nat, Y=U++[y] ∧ 1≤y ∧ y≤9 := by
  rcases List.eq_nil_or_concat X with hx|⟨V,a,hXsplit⟩
  · have hh := hYzero
    rw [hY,hx] at hh
    change (1:Nat)=0 at hh
    exact False.elim ((by decide : (1:Nat)≠0) hh)
  rw [List.concat_eq_append] at hXsplit
  let U := aligned V 0 ((a+1)/10)
  let y := (a+exitCarry V 0)%10+(a+1)%10
  have hYsplit : Y=U++[y] := by
    rw [hY,hXsplit,aligned_last]
  have hzero : (a+exitCarry V 0)/10=0 := by
    simpa only [hXsplit,exit_append,exitCarry] using hX
  have hypos : 1≤y := aligned_zero_positive a (exitCarry V 0) hzero
  have hsmall : (y+exitCarry U 1)/10=0 := by
    have hh := hYzero
    rw [hYsplit,exit_append] at hh
    exact hh
  have hy9 : y≤9 := by omega
  exact ⟨U,y,hYsplit,hypos,hy9⟩

/-- Both zero carries refer to the actual source and aligned prefix.
The next window has high inlet zero; its low pad is exactly nine. -/
theorem aligned_zero_nine_window_exit_one (X Y N : List Nat) (J : Nat)
    (hX : exitCarry X 0=0) (hY : Y=aligned X 0 1)
    (hYzero : exitCarry Y 1=0)
    (hN : N=window Y 1 0 [9] [J] []) (hNb : bounded N) :
    exitCarry N 0=1 := by
  obtain ⟨U,y,hYsplit,hy1,hy9⟩ :=
    zero_aligned_last_positive X Y hX hY hYzero
  let V := window U 1 (y/10) [(y+exitCarry U 1)%10] [J] []
  have hysmall : y<10 := by omega
  have hNsplit : N=V++[9+y] := by
    rw [hN,hYsplit,padded_window_append]
    simp only [Nat.add_zero,Nat.mod_eq_of_lt hysmall,V]
  have hNcarry : exitCarry N 0=(9+y+exitCarry V 0)/10 := by
    simp only [hNsplit,exit_append,exitCarry]
  have hupper : exitCarry N 0≤1 := exit_bound N 0 (by decide) hNb
  rw [hNcarry] at hupper ⊢
  omega

#print axioms aligned_zero_nine_window_exit_one
end NeutralNineCap.EightBulkAlignedZeroNineWindowCarry
