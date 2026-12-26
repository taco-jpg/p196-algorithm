import P196.W20ScalarT240.Terminal20TwelveForwardPrefix
import P196.W20ScalarT240.Terminal27N12Phase31Support

namespace W20ScalarT240.Terminal20TwelvePhase31Profile
open ExceptionalPrefix PrefixWindow45 JointChargeSupport PrefixTreeMembership
open Terminal20ThreeFiveFourteenLowCoreSupport Terminal22N12Phase27Support Terminal27N12Phase31Support
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem caps_phase22_twelve_phase31_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw10 : 10≤width)
    (V K : Nat) (hVlo : 5≤V) (hVhi : V≤16) (hK : K≤1)
    (h22 : (rows.getD (b+22) []).take 10=
      [18,11,6,13,16,15,9,7,5+(V+K)/10,(V+1)%10+(V+K)%10])
    (h27 : (rows.getD (b+27) []).getD 6 0≠10) :
    (rows.getD (b+23) []).getD 6 0=5 ∧
    (rows.getD (b+25) []).take 5=[8,12,10,5,11] ∧
    (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2] ∧
    (rows.getD (b+31) []).take 8∈at31 ∧
    (rows.getD (b+31) []).take 5=[8,10,10,9,13] ∧
    (rows.getD (b+31) []).getD 5 0≤3 := by
  let Q (s : Nat) := rows.getD (b+s) []
  change (Q 22).take 10=_ at h22
  change (Q 27).getD 6 0≠10 at h27
  have reach22 : (Q 22).take 10∈at22 := by
    rw [h22]
    exact contains_mem _ tree22
      (seedCover ⟨V,by omega⟩ ⟨K,by omega⟩ hVlo hVhi)
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (by rcases hb with rfl | rfl | rfl <;> omega)).source_length
  have crop (s k j : Nat) (hs : s≤31) (hk : k≤width) (hj : j<k) :
      ((Q s).take k).getD j 0=(Q s).getD j 0 :=
    (retainedLowTenth% getD_take_before) (Q s) k j
      (by rw [hlen s hs]; exact hk) hj
  have guard27 : targetGuard 27 ((Q 27).take 9)=true := by
    change decide (((Q 27).take 9).getD 6 0≠10)=true
    rw [(retainedLowTenth% getD_take_before) (Q 27) 9 6
      (by rw [hlen 27 (by decide)]; omega) (by decide)]
    simpa using h27
  have reach23 : (Q 23).take 10∈at23 := by
    exact caps_tree_forward_mem width rows hc b hb 22 (by decide)
      10 (by decide) hw10 at22 tree23 (targetGuard 23)
      reach22 rfl phase22
  have reach24 : (Q 24).take 10∈at24 := by
    exact caps_tree_forward_mem width rows hc b hb 23 (by decide)
      10 (by decide) hw10 at23 tree24 (targetGuard 24)
      reach23 rfl phase23
  have reach25 : (Q 25).take 9∈at25 := by
    exact caps_tree_forward_mem width rows hc b hb 24 (by decide)
      10 (by decide) hw10 at24 tree25 (targetGuard 25)
      reach24 rfl phase24
  have reach26 : (Q 26).take 9∈at26 := by
    exact caps_tree_forward_mem width rows hc b hb 25 (by decide)
      9 (by decide) (by omega) at25 tree26 (targetGuard 26)
      reach25 rfl phase25
  have reach27 : (Q 27).take 9∈at27 := by
    exact caps_tree_forward_mem width rows hc b hb 26 (by decide)
      9 (by decide) (by omega) at26 tree27 (targetGuard 27)
      reach26 guard27 phase26
  have p27 : (Q 27).take 7=[14,13,6,4,6,5,2] := by
    simpa only [List.take_take] using
      of_decide_eq_true (List.all_eq_true.mp prefix27 _ reach27)
  have p23 : (Q 23).take 7=[16,11,8,10,11,13,5] := by
    simpa only [List.take_take] using
      of_decide_eq_true (List.all_eq_true.mp prefix23 _ reach23)
  have digit23 : (Q 23).getD 6 0=5 := by
    have x := congrArg (fun q : List Nat => q.getD 6 0) p23
    change ((Q 23).take 7).getD 6 0=5 at x
    rw [crop 23 7 6 (by decide) (by omega) (by decide)] at x
    exact x
  have p25 : (Q 25).take 5=[8,12,10,5,11] := by
    simpa only [List.take_take] using
      of_decide_eq_true (List.all_eq_true.mp prefix25 _ reach25)
  have reach28 : (Q 28).take 9∈at28 := by
    exact caps_tree_forward_mem width rows hc b hb 27 (by decide)
      9 (by decide) (by omega) at27 tree28 (fun _ => true)
      reach27 rfl phase27
  have reach29 : (Q 29).take 8∈at29 := by
    exact caps_tree_forward_mem width rows hc b hb 28 (by decide)
      9 (by decide) (by omega) at28 tree29 (fun _ => true)
      reach28 rfl phase28
  have reach30 : (Q 30).take 8∈at30 := by
    exact caps_tree_forward_mem width rows hc b hb 29 (by decide)
      8 (by decide) (by omega) at29 tree30 (fun _ => true)
      reach29 rfl phase29
  have reach31 : (Q 31).take 8∈at31 := by
    exact caps_tree_forward_mem width rows hc b hb 30 (by decide)
      8 (by decide) (by omega) at30 tree31 (fun _ => true)
      reach30 rfl phase30
  have finalProfile := of_decide_eq_true (List.all_eq_true.mp profile31 _ reach31)
  have p31 : (Q 31).take 5=[8,10,10,9,13] := by
    simpa only [List.take_take] using finalProfile.1
  have bound31 : (Q 31).getD 5 0≤3 := by
    have h := finalProfile.2
    rw [crop 31 8 5 (by decide) (by omega) (by decide)] at h
    exact h
  exact ⟨digit23,p25,p27,reach31,p31,bound31⟩

theorem caps_phase20_low_twelve_phase31_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16)
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0=15)
    (h21 : (rows.getD (b+21) []).getD 8 0=12)
    (h27 : (rows.getD (b+27) []).getD 6 0≠10) :
    (rows.getD (b+23) []).getD 6 0=5 ∧
    (rows.getD (b+25) []).take 5=[8,12,10,5,11] ∧
    (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2] ∧
    (rows.getD (b+31) []).take 8∈at31 ∧
    (rows.getD (b+31) []).take 5=[8,10,10,9,13] ∧
    (rows.getD (b+31) []).getD 5 0≤3 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let V := (Q 21).getD 9 0
  let K := highCarry (b+21) (Q 21) 10
  have forward := Terminal20TwelveForwardPrefix.caps_phase20_low_twelve_forward_tenth
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21
  rcases forward with ⟨_,_,_,hK,_,p22,domain,_⟩
  change K≤1 at hK
  change (Q 22).take 10=[18,11,6,13,16,15,9,7,5+(V+K)/10,
    (V+1)%10+(V+K)%10] at p22
  change (((Q 20).getD 9 0=6 ∧ 6≤V ∧ V≤16 ∧ (V=16→K=0)) ∨
    ((Q 20).getD 9 0=15 ∧ 5≤V ∧ V≤15 ∧ (V=5→K=1))) at domain
  have range : 5≤V ∧ V≤16 := by
    rcases domain with ⟨_,lo,hi,_⟩ | ⟨_,lo,hi,_⟩ <;> omega
  exact caps_phase22_twelve_phase31_profile width rows hc b hb (by omega)
    V K range.1 range.2 hK p22 h27

#print axioms caps_phase22_twelve_phase31_profile
#print axioms caps_phase20_low_twelve_phase31_profile
end W20ScalarT240.Terminal20TwelvePhase31Profile
