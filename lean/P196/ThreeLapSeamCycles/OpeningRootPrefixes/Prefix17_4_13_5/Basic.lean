import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_14.Opening
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix17_4.FiveResidual

namespace N228RootPrefix174135
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def prefixes0 : List (List Nat) := [[17,4,13,5,0],[17,4,13,5,1]]

def prefixes1 : List (List Nat) := [[12,12,8,9,5],[12,12,8,9,6]]

def prefixes2 : List (List Nat) := [[6,5,17,18,10],[6,5,17,18,11],[6,5,17,18,12],[6,5,17,18,13]]

def prefixes3 : List (List Nat) := [[10,11,13,17,10],[10,11,13,17,11],[10,11,13,17,12],[10,11,13,17,13]]

def prefixes4 : List (List Nat) := [[2,4,8,16,1],[2,4,8,16,2],[2,4,8,16,3],[2,4,8,16,4],[2,4,8,16,5],[2,4,8,16,6],[2,4,8,16,7],[2,4,8,16,8]]

def two0 : List (List Nat) := [[17,4,13,5,2]]


theorem checked0 : stepCheck (tableFrame 0) prefixes0 prefixes1 = true := by
  decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  transfer (tableFrame 0) prefixes0 prefixes1 Q Z
    (by decide) (by decide) (by decide) checked0 hp hE


theorem checked1 : stepCheck (tableFrame 1) prefixes1 prefixes2 = true := by
  decide +kernel

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  transfer (tableFrame 1) prefixes1 prefixes2 Q Z
    (by decide) (by decide) (by decide) checked1 hp hE


theorem checked2 : stepCheck (tableFrame 2) prefixes2 prefixes3 = true := by
  decide +kernel

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) prefixes2 prefixes3 Q Z
    (by decide) (by decide) (by decide) checked2 hp hE


theorem checked3 : stepCheck (tableFrame 3) prefixes3 prefixes4 = true := by
  decide +kernel

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  transfer (tableFrame 3) prefixes3 prefixes4 Q Z
    (by decide) (by decide) (by decide) checked3 hp hE


theorem checked4 : stepCheck (tableFrame 4) prefixes4 N228RootPrefix174133.prefixes5 = true := by
  decide +kernel

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix N228RootPrefix174133.prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 N228RootPrefix174133.prefixes5 Q Z
    (by decide) (by decide) (by decide) checked4 hp hE


theorem two_checked0 : stepCheck (tableFrame 0) two0
    N228RootPrefix1741314.low1 = true := by
  decide +kernel

theorem two_step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix two0 Q) : HasPrefix N228RootPrefix1741314.low1 Z :=
  transfer (tableFrame 0) two0 N228RootPrefix1741314.low1 Q Z
    (by decide) (by decide) (by decide) two_checked0 hp hE

/-- The suffix chain acts on the same actual intermediate word and suffix. -/
theorem no_literal_from_phase5 (Q : Nat → List Nat)
    (h5 : HasPrefix N228RootPrefix174133.prefixes5 (Q 5))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h6 := N228RootPrefix174133.step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := N228RootPrefix174133.step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := N228RootPrefix174133.step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := N228RootPrefix174133.step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := N228RootPrefix174133.step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := N228RootPrefix174133.step10 (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := N228RootPrefix174133.step11 (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h12old : HasPrefix N228RootPrefix174132.prefixes12 (Q 12) := by
    simpa only [N228RootPrefix174133.prefixes12_eq_old] using h12
  have h13 := N228RootPrefix174132.step12 (Q 12) (Q 13) (hE 12 (by decide)) h12old
  have h14 := N228RootPrefix174132.step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := N228RootPrefix174132.step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := N228RootPrefix174132.step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := N228RootPrefix174132.step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := N228RootPrefix174132.step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := N228RootPrefix174132.step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := N228RootPrefix174132.step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := N228RootPrefix174132.step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS


theorem no_literal_low (Q : Nat → List Nat)
    (h0 : HasPrefix prefixes0 (Q 0))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  exact no_literal_from_phase5 Q h5 hE

theorem no_literal_two (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0=[17,4,13,5,2]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix two0 (Q 0) := ⟨[17,4,13,5,2],by decide,T,hroot⟩
  have h1 := two_step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := N228RootPrefix1741314.low1_transfer (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := N228RootPrefix1741314.low2_transfer (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := N228RootPrefix1741314.low3_transfer (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := N228RootPrefix1741314.low4_transfer (Q 4) (Q 5) (hE 4 (by decide)) h4
  exact no_literal_from_phase5 Q h5 hE

theorem no_literal_allowed (Q : Nat → List Nat) (w : Nat) (T : List Nat)
    (hw : w≤2) (hroot : Q 0=[17,4,13,5,w]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have hc : w=0 ∨ w=1 ∨ w=2 := by omega
  rcases hc with rfl|rfl|rfl
  · exact no_literal_low Q ⟨[17,4,13,5,0],by decide,T,hroot⟩ hE
  · exact no_literal_low Q ⟨[17,4,13,5,1],by decide,T,hroot⟩ hE
  · exact no_literal_two Q T hroot hE

theorem first228_no_allowed_fifth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w : Nat) (T : List Nat)
    (hw : w≤2) : Q (76*k.val) ≠ [17,4,13,5,w]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_allowed (fun i => Q (76*k.val+i)) w T hw
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

/-- Whole fourth5 exclusion, with arbitrary suffix and independently indexed lap roots. -/
theorem first228_no_prefix174135 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,5]++T := by
  intro hroot
  obtain ⟨w,u,U,rfl,hw⟩ :=
    N228ClosingPrefix174.first228_prefix174135_residual_shape Q h k T hroot
  exact first228_no_allowed_fifth Q h k w (u::U) hw (by simpa using hroot)


#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
#print axioms checked4
#print axioms two_checked0
#print axioms no_literal_from_phase5
#print axioms no_literal_low
#print axioms no_literal_two
#print axioms no_literal_allowed
#print axioms first228_no_allowed_fifth
#print axioms first228_no_prefix174135
end N228RootPrefix174135
