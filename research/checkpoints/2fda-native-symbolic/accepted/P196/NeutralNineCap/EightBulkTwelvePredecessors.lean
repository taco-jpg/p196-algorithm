import P196.NeutralNineCap.EightBulkDoubleElevenCorridor

/-! One more actual predecessor before the forced phase5 twelve.
Both carry comparisons belong to the displayed complete physical rows.
The true first crop remains in the reused corridor theorem. -/
namespace NeutralNineCap.EightBulkTwelvePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkCorridorRefinement
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem odd_five (d c : Nat) (hq : (d+c)/10=0) :
    oddTail [d,12,11,11,6] c 5=
      [(d+c)%10+(d+1)%10,5,4,3,13,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_six (u e : Nat) (hu : u≤18) (he : e≤1) :
    evenTail [u,5,4,3,13] e 1 0=
      [5+(u+e)/10+u%10,9,7,7,5] := by
  have hq : (u+e)/10≤1 := by omega
  have hm : (5+(u+e)/10)%10=5+(u+e)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (5+(u+e)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem scalar_options (d c u e : Nat)
    (hd : d≤18) (hc : c≤1) (hu : u≤18) (he : e≤1)
    (hq : (d+c)/10=0) (hu_eq : u=(d+c)%10+(d+1)%10)
    (hF : 5+(u+e)/10+u%10≤9) :
    d=0 ∨ d=1 ∨ (d=4 ∧ c=1) ∨ d=5 ∨ (d=6 ∧ c=0) := by
  have hd9 : d≤9 := by omega
  have hdc : (d+c)%10=d+c := Nat.mod_eq_of_lt (by omega)
  have hd_ne9 : d≠9 := by
    intro h9
    have hc0 : c=0 := by omega
    have hu9 : u=9 := by simpa only [h9,hc0,Nat.reduceAdd,Nat.reduceMod] using hu_eq
    have hum : u%10=9 := by rw [hu9]
    omega
  have hd8 : d≤8 := by omega
  have hdm : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
  have hu_lin : u=2*d+c+1 := by omega
  have hu_ne9 : u≠9 := by
    intro h9
    have hum : u%10=9 := by rw [h9]
    omega
  by_cases hul : u<10
  · have hu8 : u≤8 := by omega
    have hum : u%10=u := Nat.mod_eq_of_lt hul
    have hud : (u+e)/10=0 := Nat.div_eq_of_lt (by omega)
    omega
  · have hum : u%10=u-10 := by omega
    have hud : (u+e)/10=1 := by omega
    omega

/-- The coefficient before phase5[12,11,11,6] is constrained by
the same phase5 source carry and the same phase7 target-prefix carry.
All ten physical edges5 through14, including crop7, remain premises. -/
theorem phase_five_twelve_predecessor_options
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (d : Nat)
    (hroot : wordAt r 5++R 5=P++[d,12,11,11,6])
    (hsteps : ∀ t, 5≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    exitCarry (P++[d]) (lowInAt r 5)=0 ∧
      (d=0 ∨ d=1 ∨ (d=4 ∧ exitCarry P (lowInAt r 5)=1) ∨
       d=5 ∨ (d=6 ∧ exitCarry P (lowInAt r 5)=0)) := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have hd : d≤18 := h5.1 d (by rw [hroot]; simp)
  let c := exitCarry P (lowInAt r 5)
  have hc : c≤1 := exit_bound P (lowInAt r 5) (lowInAt_le r 5) (by
    intro a ha
    apply h5.1 a
    rw [hroot]
    exact List.mem_append_left [d,12,11,11,6] ha)
  have h12 : wordAt r 5++R 5=(P++[d])++[12,11,11,6] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hopts := EightBulkDoubleElevenCorridor.phase_five_double_eleven_options
    r R (P++[d]) 12 h12 hsteps
  have hc12 : exitCarry (P++[d]) (lowInAt r 5)=0 := by
    rcases hopts with h11|h11|h12|h15|h16|h16 <;> omega
  have hq : (d+c)/10=0 := by
    rw [exit_append] at hc12
    simpa only [exitCarry,c] using hc12
  have hs5 : wordAt r 5++R 5=(P++[d,12,11])++[11,6] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨_,_,_,_,Q7,_,_,_,_,_,hQ7,hcQ7,_,_,_⟩ :=
    first_crop_corridor_refined r (R 5) (R 6) (R 7) (R 8) (R 9)
      (R 10) (R 11) (R 12) (R 13) (P++[d,12,11]) hs5 h5 h6 h7
      (hsteps 8 (by decide) (by decide)) (hsteps 9 (by decide) (by decide))
      (hsteps 10 (by decide) (by decide)) (hsteps 11 (by decide) (by decide))
      (hsteps 12 (by decide) (by decide))
  let u := (d+c)%10+(d+1)%10
  have hw5 := existingCorridorRefinementWindow5 r
    (wordAt r 5++R 5) (wordAt r 6++R 6) h5
  rw [hroot] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P [d,12,11,11,6] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[u,5,4,3,13] := by
    have ht := hP6.symm.trans hw5
    change P6++oddTail [d,12,11,11,6] c 5=(wordAt r 6++R 6)++[10] at ht
    rw [odd_five d c hq] at ht
    have hh : (P6++[u,5,4,3,13])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using ht
    exact (List.append_cancel_right hh).symm
  have hu : u≤18 := h6.1 u (by rw [hs6]; simp)
  let e := exitCarry P6 (lowInAt r 6)
  have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro a ha
    apply h6.1 a
    rw [hs6]
    exact List.mem_append_left [u,5,4,3,13] ha)
  let F := 5+(u+e)/10+u%10
  have hw6 := existingCorridorRefinementWindow6 r
    (wordAt r 6++R 6) (wordAt r 7++R 7) h6
  rw [hs6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [5,4,3,13] u
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[F,9,7,7] := by
    have ht := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [u,5,4,3,13] e 1 0=(wordAt r 7++R 7)++[5] at ht
    rw [even_six u e hu he] at ht
    have hh : (P7++[F,9,7,7])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using ht
    exact (List.append_cancel_right hh).symm
  have hp7 : Q7=P7++[F,9] := by
    have ht : Q7++[7,7]=(P7++[F,9])++[7,7] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ7.symm.trans hs7
    exact List.append_cancel_right ht
  have hcarry7 : (9+(F+exitCarry P7 (lowInAt r 7))/10)/10=0 := by
    rw [hp7,exit_append] at hcQ7
    simpa only [exitCarry] using hcQ7
  have hF : F≤9 := by omega
  exact ⟨hc12,scalar_options d c u e hd hc hu he hq rfl hF⟩

#print axioms phase_five_twelve_predecessor_options
end NeutralNineCap.EightBulkTwelvePredecessors
