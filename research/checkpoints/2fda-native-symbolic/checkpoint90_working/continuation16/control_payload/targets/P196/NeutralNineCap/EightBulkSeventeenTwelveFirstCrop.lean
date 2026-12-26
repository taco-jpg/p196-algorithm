import P196.NeutralNineCap.EightBulkSeventeenTwelveSixth
import P196.NeutralNineCap.EightBulkFirstCropFive
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! Retain the same actual phase5 prefix in the x17 sixth-coefficient
route. The first moving crop reduces the earlier interval9..15 to five
correlated coefficient/carry pairs. Every edge uses its original clock;
the complete returned family is retained by the two root consumers. -/
namespace NeutralNineCap.EightBulkSeventeenTwelveFirstCrop

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkSeventeenTwelveSixth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def CorridorCases (H c a d : Nat) : Prop :=
  (H=10 ∧ c=0 ∧ a=2 ∧ d=0) ∨
  (H=11 ∧ c=0 ∧ a=4 ∧ d=1) ∨
  (H=12 ∧ c=0 ∧ a=6 ∧ d=1) ∨
  (H=14 ∧ c=1 ∧ a=2 ∧ d=0) ∨
  (H=15 ∧ c=1 ∧ a=4 ∧ d=1)

private theorem odd_ten_six (H c : Nat) (hq : (H+c)/10=1) :
    oddTail [H,10,6] c 5=
      [(H+c)%10+(H+1)%10,1,13,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_one_thirteen (u e : Nat) (hu : u≤18) (he : e≤1) :
    evenTail [u,1,13] e 1 0=[1+(u+e)/10+u%10,5,5] := by
  have hq : (u+e)/10≤1 := by omega
  have hd : (1+(u+e)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(u+e)/10)%10=1+(u+e)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem odd_image_bound (H c : Nat)
    (hHlo : 9≤H) (hHhi : H≤15) (hc : c≤1) (hq : (H+c)/10=1) :
    (H+c)%10+(H+1)%10≤12 := by
  by_cases h9 : H=9
  · have hc1 : c=1 := by omega
    simpa only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] using (show (0 : Nat)≤12 by decide)
  · have hH10 : 10≤H := by omega
    have hm : (H+c)%10=H+c-10 := by omega
    have hm1 : (H+1)%10=H-9 := by omega
    omega

private theorem even_image_inverse (u e a : Nat)
    (hu : u≤12) (he : e≤1)
    (ha : a=1+(u+e)/10+u%10)
    (hopts : a=2 ∨ a=4 ∨ a=6) :
    (u=1 ∧ a=2) ∨ (u=3 ∧ a=4) ∨ (u=5 ∧ a=6) ∨
    (u=10 ∧ a=2) ∨ (u=12 ∧ a=4) := by
  by_cases hlo : u≤8
  · have hd : (u+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : u%10=u := Nat.mod_eq_of_lt (by omega)
    rcases hopts with h2|h4|h6 <;> omega
  · by_cases h9 : u=9
    · have hd : (u+e)/10≤1 := by omega
      have hm : u%10=9 := by omega
      rcases hopts with h2|h4|h6 <;> omega
    · have hd : (u+e)/10=1 := by omega
      have hm : u%10=u-10 := by omega
      rcases hopts with h2|h4|h6 <;> omega

private theorem odd_image_inverse (H c u : Nat)
    (hHlo : 9≤H) (hHhi : H≤15) (hc : c≤1) (hq : (H+c)/10=1)
    (hu : u=(H+c)%10+(H+1)%10)
    (hopts : u=1 ∨ u=3 ∨ u=5 ∨ u=10 ∨ u=12) :
    (H=10 ∧ c=0 ∧ u=1) ∨ (H=11 ∧ c=0 ∧ u=3) ∨
    (H=12 ∧ c=0 ∧ u=5) ∨ (H=14 ∧ c=1 ∧ u=10) ∨
    (H=15 ∧ c=1 ∧ u=12) := by
  by_cases h9 : H=9
  · have hc1 : c=1 := by omega
    have hu0 : u=0 := by
      simpa only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] using hu
    rcases hopts with h1|h3|h5|h10|h12 <;> omega
  · have hH10 : 10≤H := by omega
    have hm : (H+c)%10=H+c-10 := by omega
    have hm1 : (H+1)%10=H-9 := by omega
    have hlin : 2*H+c=u+19 := by omega
    rcases hopts with h1|h3|h5|h10|h12 <;> omega

private theorem combine_image_cases (H c u a d : Nat)
    (hodd : (H=10 ∧ c=0 ∧ u=1) ∨ (H=11 ∧ c=0 ∧ u=3) ∨
      (H=12 ∧ c=0 ∧ u=5) ∨ (H=14 ∧ c=1 ∧ u=10) ∨
      (H=15 ∧ c=1 ∧ u=12))
    (hinv : (u=1 ∧ a=2) ∨ (u=3 ∧ a=4) ∨ (u=5 ∧ a=6) ∨
      (u=10 ∧ a=2) ∨ (u=12 ∧ a=4))
    (hcrop : (a=2 ∧ d=0) ∨ (a=4 ∧ d=1) ∨ (a=6 ∧ d=1)) :
    CorridorCases H c a d := by
  unfold CorridorCases
  rcases hodd with h10|h11|h12|h14|h15
  all_goals rcases hinv with h1|h3|h5|h10|h12
  all_goals rcases hcrop with h2|h4|h6 <;> omega

private theorem correlated_cases (H c e u a d : Nat)
    (hHlo : 9≤H) (hHhi : H≤15) (hc : c≤1) (he : e≤1)
    (hq : (H+c)/10=1) (hu : u=(H+c)%10+(H+1)%10)
    (ha : a=1+(u+e)/10+u%10)
    (hcrop : (a=2 ∧ d=0) ∨ (a=4 ∧ d=1) ∨ (a=6 ∧ d=1)) :
    CorridorCases H c a d := by
  have hu12 : u≤12 := by
    rw [hu]
    exact odd_image_bound H c hHlo hHhi hc hq
  have ha246 : a=2 ∨ a=4 ∨ a=6 := by
    rcases hcrop with h2|h4|h6
    · exact Or.inl h2.1
    · exact Or.inr (Or.inl h4.1)
    · exact Or.inr (Or.inr h6.1)
  have hinv := even_image_inverse u e a hu12 he ha ha246
  have huopts : u=1 ∨ u=3 ∨ u=5 ∨ u=10 ∨ u=12 := by
    rcases hinv with h1|h3|h5|h10|h12
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl h3.1)
    · exact Or.inr (Or.inr (Or.inl h5.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h10.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h12.1)))
  have hodd := odd_image_inverse H c u hHlo hHhi hc hq hu huopts
  exact combine_image_cases H c u a d hodd hinv hcrop

/-- Eight actual edges5..12, including the true moving crop7. The two
reported prefix carries are those of the same physical rows5 and7. -/
theorem phase5_ten_six_first_crop (r : Nat) (R : Nat → List Nat)
    (P5 : List Nat) (H : Nat) (hHlo : 9≤H) (hHhi : H≤15)
    (hroot : wordAt r 5++R 5=P5++[H,10,6])
    (hcarry : exitCarry (P5++[H]) (lowInAt r 5)=1)
    (hsteps : ∀ t, 5≤t → t<13 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    ∃ P6 P7 a,
      wordAt r 6++R 6=P6++[
        (H+exitCarry P5 (lowInAt r 5))%10+(H+1)%10,1,13] ∧
      wordAt r 7++R 7=P7++[a,5] ∧
      CorridorCases H (exitCarry P5 (lowInAt r 5)) a
        (exitCarry P7 (lowInAt r 7)) := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  let c := exitCarry P5 (lowInAt r 5)
  have hc : c≤1 := exit_bound P5 (lowInAt r 5) (lowInAt_le r 5) (by
    intro x hx
    apply h5.1 x
    rw [hroot]
    exact List.mem_append_left _ hx)
  have hq : (H+c)/10=1 := by
    rw [exit_append] at hcarry
    exact hcarry
  let u := (H+c)%10+(H+1)%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [H,10,6] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[u,1,13] := by
    have he := hw5.symm.trans (by
      simpa only [hroot] using existingCorridorRefinementWindow5 r _ _ h5)
    change P6++oddTail [H,10,6] c 5=(wordAt r 6++R 6)++[10] at he
    rw [odd_ten_six H c hq] at he
    have hh : (P6++[u,1,13])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hu : u≤18 := h6.1 u (by rw [hs6]; simp)
  let e := exitCarry P6 (lowInAt r 6)
  have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro x hx
    apply h6.1 x
    rw [hs6]
    exact List.mem_append_left _ hx)
  let a := 1+(u+e)/10+u%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [1,13] u
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[a,5] := by
    have hh := hw6.symm.trans (by
      simpa only [hs6,Nat.zero_add] using existingCorridorRefinementWindow6 r _ _ h6)
    change P7++evenTail [u,1,13] e 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [even_one_thirteen u e hu he] at hh
    have hh' : (P7++[a,5])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hshort : wordAt r 7++R 7=(P7++[a])++[5] := by
    simpa only [List.append_assoc,List.singleton_append] using hs7
  obtain ⟨Q7,b,_,_,_,_,_,hQ7,hcrop,_,_,_,_⟩ :=
    EightBulkFirstCropFive.first_crop_five_extension r
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (P7++[a])
      hshort (hsteps 7 (by decide) (by decide))
      (hsteps 8 (by decide) (by decide)) (hsteps 9 (by decide) (by decide))
      (hsteps 10 (by decide) (by decide)) (hsteps 11 (by decide) (by decide))
      (hsteps 12 (by decide) (by decide))
  have hp : Q7++[b]=P7++[a] := by
    have hh : (Q7++[b])++[5]=(P7++[a])++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ7.symm.trans hs7
    exact List.append_cancel_right hh
  have hb : b=a := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hh
  have hP : Q7=P7 := by
    rw [hb] at hp
    exact List.append_cancel_right hp
  have hcrop' : (a=2 ∧ exitCarry P7 (lowInAt r 7)=0) ∨
      (a=4 ∧ exitCarry P7 (lowInAt r 7)=1) ∨
      (a=6 ∧ exitCarry P7 (lowInAt r 7)=1) := by
    simpa only [hb,hP] using hcrop
  exact ⟨P6,P7,a,hs6,hs7,
    correlated_cases H c e u a (exitCarry P7 (lowInAt r 7))
      hHlo hHhi hc he hq rfl rfl hcrop'⟩

/-- The original sixth-coefficient route supplies the phase5 entry;
the subsequent first-crop constraint belongs to the same returned family. -/
theorem returning_full_seventeen_twelve_first_crop
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat)
    (hroot : word 0++R 0=P0++[v,10,17,12,1,4]) :
    ∃ P5 H P6 P7 a,
      word 5++R 5=P5++[H,10,6] ∧ exitCarry (P5++[H]) 0=1 ∧
      word 6++R 6=P6++[(H+exitCarry P5 0)%10+(H+1)%10,1,13] ∧
      word 7++R 7=P7++[a,5] ∧ CorridorCases H (exitCarry P5 0) a (exitCarry P7 0) := by
  have hop := (returning_full_seventeen_twelve_sixth_options k R hk h P0 v hroot).2.1
  unfold OpeningProfile at hop
  obtain ⟨_,_,_,_,P5,_,_,_,_,H,_,_,_,_,_,_,_,h5,hcarry,hHlo,hHhi⟩ := hop
  change word 5++R 5=P5++[H,10,6] at h5
  change exitCarry (P5++[H]) 0=1 at hcarry
  have h5low : lowInAt 0 5=0 := by rfl
  have h7low : lowInAt 0 7=0 := by rfl
  have hsteps : ∀ t, 5≤t → t<13 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ ht
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (Nat.lt_trans ht (by decide : 13<19)))
  obtain ⟨P6,P7,a,h6,h7,hcases⟩ := phase5_ten_six_first_crop 0 R P5 H hHlo hHhi
    (by simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h5)
    (by simpa only [h5low] using hcarry) hsteps
  refine ⟨P5,H,P6,P7,a,h5,hcarry,?_,?_,?_⟩
  · simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,h5low] using h6
  · simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  · simpa only [h5low,h7low] using hcases

theorem returning_cap_seventeen_twelve_first_crop
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat) (hroot : R 0=P0++[v,10,17,12,1,4]) :
    ∃ P5 H P6 P7 a,
      word 5++R 5=P5++[H,10,6] ∧ exitCarry (P5++[H]) 0=1 ∧
      word 6++R 6=P6++[(H+exitCarry P5 0)%10+(H+1)%10,1,13] ∧
      word 7++R 7=P7++[a,5] ∧ CorridorCases H (exitCarry P5 0) a (exitCarry P7 0) := by
  apply returning_full_seventeen_twelve_first_crop k R hk h (word 0++P0) v
  simp only [hroot,List.append_assoc]

#print axioms phase5_ten_six_first_crop
#print axioms returning_full_seventeen_twelve_first_crop
#print axioms returning_cap_seventeen_twelve_first_crop
end NeutralNineCap.EightBulkSeventeenTwelveFirstCrop
