import P196.NeutralNineCap.EightBulkSevenTail

/-! Exact final coefficient of the zero-pad opening prefix.
This supplies the predecessor restriction for the exceptional
[9,10,1,4] opening corridor. No returned-family premise is weakened. -/
namespace NeutralNineCap.EightBulkZeroPadEighteen
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem zero_pad_window_split (Q : List Nat) (a l J : Nat) :
    ∃ V, window (Q++[a]) l 1 [0] [J] []=V++[(a+1)%10] := by
  let D := digits (Q++[a]) l
  let H := [J]++(digits Q.reverse ((a+1)/10)).reverse
  let V := List.zipWith (fun x y : Nat => x+y) D H
  have hlen : D.length=H.length := by
    simp [D,H,digits_length,Nat.add_comm]
  have hhi : (digits (Q++[a]).reverse 1).reverse=
      (digits Q.reverse ((a+1)/10)).reverse++[(a+1)%10] := by
    simp [List.reverse_append,digits]
  have hw : window (Q++[a]) l 1 [0] [J] []=
      List.zipWith (fun x y : Nat => x+y) (D++[0]) (H++[(a+1)%10]) := by
    simp only [window,List.append_nil,hhi,D,H,List.append_assoc]
  refine ⟨V,?_⟩
  rw [hw]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := D) (l₂ := H) (l₁' := [0]) (l₂' := [(a+1)%10]) hlen
  simpa only [V,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.zero_add] using hz

/-- If both the original prefix and its exact zero-pad opening successor
emit carry1, the original prefix has final coefficient18. The decimal
high pad excludes an empty source prefix. -/
theorem zero_pad_exit_one_last_eighteen (P : List Nat) (J : Nat)
    (hP : bounded P) (hsource : exitCarry P 1=1) (hJ : J≤9)
    (hW : bounded (window P 1 1 [0] [J] []))
    (htarget : exitCarry (window P 1 1 [0] [J] []) 0=1) :
    ∃ Q, P=Q++[18] := by
  rcases List.eq_nil_or_concat P with hz|⟨Q,a,hPa⟩
  · have hJ0 : J/10=0 := Nat.div_eq_of_lt (by omega)
    simp [hz,window,digits,exitCarry,hJ0] at htarget
  · rw [List.concat_eq_append] at hPa
    have ha : a≤18 := hP a (by rw [hPa]; simp)
    have hQ : bounded Q := by
      intro z hz
      apply hP z
      rw [hPa]
      exact List.mem_append_left [a] hz
    have hc : exitCarry Q 1≤1 := exit_bound Q 1 (by decide) hQ
    have hsource' : (a+exitCarry Q 1)/10=1 := by
      simpa only [hPa,exit_append,exitCarry] using hsource
    have halow : 9≤a := by omega
    obtain ⟨V,hV⟩ := zero_pad_window_split Q a 1 J
    have hw : window P 1 1 [0] [J] []=V++[(a+1)%10] := by
      simpa only [hPa] using hV
    have hVb : bounded V := by
      intro z hz
      apply hW z
      rw [hw]
      exact List.mem_append_left [(a+1)%10] hz
    have hv : exitCarry V 0≤1 := exit_bound V 0 (by decide) hVb
    have htarget' : ((a+1)%10+exitCarry V 0)/10=1 := by
      simpa only [hw,exit_append,exitCarry] using htarget
    have ha18 : a=18 := by omega
    refine ⟨Q,?_⟩
    simpa only [ha18] using hPa

#print axioms zero_pad_exit_one_last_eighteen
end NeutralNineCap.EightBulkZeroPadEighteen
