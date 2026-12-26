import P196.Boundaries.Scalar240.FourthColumn.FourthFinite
import P196.Boundaries.Scalar240.FourthColumn.FourthPhysical
import P196.Boundaries.Scalar240.ThirdColumn.ThirdGraph

/-! Every actual 240-row closed walk survives the checked fourth-column
pruning. Only the arithmetic clock is reduced modulo twelve. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

attribute [local irreducible] fourthStages fourthDomain fourthPrune

private theorem fourthCode_y (y z x : Nat) (hy : y < 19) :
    fourthCode y z x % 19 = y := by
  unfold fourthCode
  omega

private theorem fourthCode_z (y z x : Nat) (hy : y < 19) (hz : z < 19) :
    fourthCode y z x / 19 % 19 = z := by
  unfold fourthCode
  omega

private theorem fourthCode_x (y z x : Nat) (hy : y < 19) (hz : z < 19) :
    fourthCode y z x / 361 = x := by
  unfold fourthCode
  omega

private theorem fourthCode_pair (y z x : Nat) (hy : y < 19) :
    fourthCode y z x / 19 = pairCode z x := by
  unfold fourthCode pairCode
  omega

theorem fourthStep_mod12 (t y z x yy zz xx : Nat)
    (h : FourthStep t y z x yy zz xx) :
    FourthStep (t%12) y z x yy zz xx := by
  have h2 : t%12%2=t%2 := by omega
  have h4 : t%12%4=t%4 := by omega
  have h6 : t%12%6=t%6 := by omega
  have hn : ((t%12+1)%240)%6=((t+1)%240)%6 := by omega
  simpa only [FourthStep,scalarCarry,scalar,h2,h4,h6,hn] using h

theorem fourth_closed_domains (X : Nat → Nat)
    (hb : ∀ t, t<240 → X t∈fourthDomain 0 (t%12))
    (he : ∀ t, t<240 →
      fourthPairB (t%12) (X t) (X ((t+1)%240))=true) :
    ∀ k, k≤8 → ∀ t, t<240 → X t∈fourthDomain k (t%12) := by
  intro k
  induction k with
  | zero =>
      intro hk t ht
      exact hb t ht
  | succ k ih =>
      intro hk t ht
      have hkm : k<8 := by omega
      have hp : (t+239)%240<240 := by omega
      have hn : (t+1)%240<240 := by omega
      have hpn : ((t+239)%240+1)%240=t := by omega
      have hpm : ((t+239)%240)%12=(t%12+11)%12 := by omega
      have hnm : ((t+1)%240)%12=(t%12+1)%12 := by omega
      rw [fourth_prune_checked ⟨k,hkm⟩ ⟨t%12,by omega⟩]
      unfold fourthPrune
      apply List.mem_filter.mpr
      refine ⟨ih (by omega) t ht,?_⟩
      simp only [Bool.and_eq_true]
      constructor
      · apply List.any_eq_true.mpr
        refine ⟨X ((t+239)%240),?_,?_⟩
        · simpa only [hpm] using ih (by omega) ((t+239)%240) hp
        · simpa only [hpm,hpn] using he ((t+239)%240) hp
      · apply List.any_eq_true.mpr
        refine ⟨X ((t+1)%240),?_,he t ht⟩
        simpa only [hnm] using ih (by omega) ((t+1)%240) hn

theorem caps_fourth_domains (width : Nat) (rows : List (List Nat))
    (hw : 4≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    fourthCode (fourthDigit width (rows.getD t []))
      (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))∈fourthDomain 8 (t%12) := by
  apply fourth_closed_domains (fun s =>
    fourthCode (fourthDigit width (rows.getD s []))
      (thirdDigit width (rows.getD s [])) (penultDigit width (rows.getD s [])))
    ?_ ?_ 8 (by decide) t ht
  · intro s hs
    have hstep := caps_fourth_step width rows hw h s hs
    have hy : fourthDigit width (rows.getD s [])<19 := by
      have hb := hstep.1
      omega
    rw [fourth_initial_checked ⟨s%12,by omega⟩]
    apply List.mem_flatMap.mpr
    refine ⟨pairCode (thirdDigit width (rows.getD s []))
      (penultDigit width (rows.getD s [])),
      caps_third_domains width rows h s hs,?_⟩
    apply List.mem_map.mpr
    refine ⟨fourthDigit width (rows.getD s []),List.mem_range.mpr hy,?_⟩
    dsimp only [fourthCode,pairCode]
    omega
  · intro s hs
    have hstep := caps_fourth_step width rows hw h s hs
    have hnstep := caps_fourth_step width rows hw h ((s+1)%240) (by omega)
    have hy : fourthDigit width (rows.getD s [])<19 := by
      have hb := hstep.1
      omega
    have hz : thirdDigit width (rows.getD s [])<19 := by
      have hb := hstep.2.1
      omega
    have hny : fourthDigit width (rows.getD ((s+1)%240) [])<19 := by
      have hb := hnstep.1
      omega
    have hnz : thirdDigit width (rows.getD ((s+1)%240) [])<19 := by
      have hb := hnstep.2.1
      omega
    dsimp only [fourthPairB]
    rw [fourthCode_y _ _ _ hy, fourthCode_z _ _ _ hy hz,
      fourthCode_x _ _ _ hy hz, fourthCode_y _ _ _ hny,
      fourthCode_z _ _ _ hny hnz, fourthCode_x _ _ _ hny hnz]
    exact fourthB_of_step _ _ _ _ _ _ _
      (fourthStep_mod12 _ _ _ _ _ _ _ hstep)

theorem caps_fourth_projected_pairs (width : Nat) (rows : List (List Nat))
    (hw : 4≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    pairCode (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))∈
        (fourthDomain 8 (t%12)).map (fun a => a/19) := by
  apply List.mem_map.mpr
  refine ⟨fourthCode (fourthDigit width (rows.getD t []))
    (thirdDigit width (rows.getD t [])) (penultDigit width (rows.getD t [])),
    caps_fourth_domains width rows hw h t ht,?_⟩
  apply fourthCode_pair
  have hb := (caps_fourth_step width rows hw h t ht).1
  omega

#print axioms fourthStep_mod12
#print axioms fourth_closed_domains
#print axioms caps_fourth_domains
#print axioms caps_fourth_projected_pairs
end W20ScalarT240
