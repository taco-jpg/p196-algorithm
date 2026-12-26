import P196.N228RootSuffixObstruction.Bridge

/-! A carry restriction for a genuine aligned image with reverse inlet0.
It is used only after identifying the same physical source and image. -/
namespace NeutralNineCap.EightBulkAlignedZeroClosingCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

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

private theorem aligned_last (U : List Nat) (m : Nat) :
    aligned (U++[m]) 0 0=
      aligned U 0 (m/10)++[(m+exitCarry U 0)%10+m%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem aligned_last_bound (m d p : Nat) (hm : m≤18) (hd : d≤1)
    (hq : (m+d)/10=1) (hp : p=(m+d)%10+m%10) : p≤17 := by
  by_cases hs : m≤9
  · have hm9 : m=9 := by omega
    have hd1 : d=1 := by omega
    rw [hm9,hd1] at hp
    omega
  · have hm1 : (m+d)%10=m+d-10 := by omega
    have hm2 : m%10=m-10 := by omega
    rw [hm1,hm2] at hp
    omega

private theorem carry_one_lower (p c : Nat) (hc : c≤1)
    (h : (p+c)/10=1) : 9≤p := by omega

private theorem final_digit_small (p : Nat) (hlo : 9≤p) (hhi : p≤17) :
    (p+1)%10≤8 := by
  have hm : (p+1)%10=p-9 := by omega
  rw [hm]
  omega

private theorem small_exit_zero (d c : Nat) (hd : d≤8) (hc : c≤1) :
    (d+c)/10=0 := Nat.div_eq_of_lt (by omega)

/-- If a genuine source has exit1, its aligned image at reverse inlet0,
after deleting its actual first cell, cannot produce exit1 through the
zero-padded reverse-inlet1 window while that image itself has exit1. -/
theorem aligned_zero_one_window_exit_zero
    (M P : List Nat) (head J : Nat)
    (hM : bounded M) (hMone : exitCarry M 0=1)
    (haligned : aligned M 0 0=[head]++P)
    (hP : bounded P) (hPone : exitCarry P 1=1) (hJ : J≤9)
    (hW : bounded (window P 1 1 [0] [J] [])) :
    exitCarry (window P 1 1 [0] [J] []) 0=0 := by
  rcases List.eq_nil_or_concat P with hp0|⟨Q,p,hPsplit⟩
  · have hJdiv : J/10=0 := Nat.div_eq_of_lt (by omega)
    simp only [hp0,window,digits,List.reverse_nil,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,
      Nat.zero_add,Nat.add_zero,exitCarry,hJdiv]
  · rw [List.concat_eq_append] at hPsplit
    have hQ : bounded Q := by
      intro x hx
      apply hP x
      rw [hPsplit]
      exact List.mem_append_left [p] hx
    have hcQ : exitCarry Q 1≤1 := exit_bound Q 1 (by decide) hQ
    have hpquot : (p+exitCarry Q 1)/10=1 := by
      have hh := hPone
      rw [hPsplit,exit_append] at hh
      exact hh
    have hp9 : 9≤p := carry_one_lower p (exitCarry Q 1) hcQ hpquot
    have hp17 : p≤17 := by
      rcases List.eq_nil_or_concat M with hm0|⟨U,m,hMsplit⟩
      · have hbad : (0 : Nat)=1 := by simpa only [hm0,exitCarry] using hMone
        exact False.elim ((by decide : (0 : Nat)≠1) hbad)
      · rw [List.concat_eq_append] at hMsplit
        have hU : bounded U := by
          intro x hx
          apply hM x
          rw [hMsplit]
          exact List.mem_append_left [m] hx
        have hm18 : m≤18 := hM m (by rw [hMsplit]; simp)
        have hd : exitCarry U 0≤1 := exit_bound U 0 (by decide) hU
        have hq : (m+exitCarry U 0)/10=1 := by
          have hh := hMone
          rw [hMsplit,exit_append] at hh
          exact hh
        have hs : aligned U 0 (m/10)++[(m+exitCarry U 0)%10+m%10]=
            ([head]++Q)++[p] := by
          have hh := haligned
          rw [hMsplit,aligned_last,hPsplit] at hh
          simpa only [List.append_assoc] using hh
        have hp := last_cell_eq (aligned U 0 (m/10)) ([head]++Q)
          ((m+exitCarry U 0)%10+m%10) p hs
        exact aligned_last_bound m (exitCarry U 0) p hm18 hd hq hp.symm
    have hsmall : (p+1)%10≤8 := final_digit_small p hp9 hp17
    let N := window Q 1 ((p+1)/10) [(p+exitCarry Q 1)%10] [J] []
    have hw : window P 1 1 [0] [J] []=N++[(p+1)%10] := by
      simpa only [hPsplit,N,Nat.zero_add] using padded_window_append Q p 1 0 J
    have hN : bounded N := by
      intro x hx
      apply hW x
      rw [hw]
      exact List.mem_append_left [(p+1)%10] hx
    have hcN : exitCarry N 0≤1 := exit_bound N 0 (by decide) hN
    rw [hw,exit_append]
    exact small_exit_zero ((p+1)%10) (exitCarry N 0) hsmall hcN

#print axioms aligned_zero_one_window_exit_zero
end NeutralNineCap.EightBulkAlignedZeroClosingCarry
