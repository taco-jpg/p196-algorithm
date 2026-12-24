import P196.NeutralNineForwardSearch.Box

/-! Transfer the already checked deterministic return consumer to each
independent row whose original frame phase is zero. No shorter row period
is asserted. -/
namespace NeutralNineForwardSearch
open NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem returns228_at_frame_zero (P : Nat → List Nat)
    (hw : ∀ s, s<228 → (P s).length=20) (hL : LeftCaps228 P)
    (t : Nat) (hphase : t%76=0) :
    returns228 (P (t%228))=true := by
  unfold returns228
  have hf := follows_of_cap P hw hL 228 t
  rw [hphase] at hf
  rw [hf,Bool.true_and]
  apply decide_eq_true
  have ha := advance_of_cap P hw hL 228 t
  have hm : (t+228)%228=t%228 := by omega
  simpa only [hphase,hm] using ha

theorem no_cap_of_boxRejected_at_frame_zero (Ds : List (List Nat))
    (hreject : boxRejected Ds=true) (P : Nat → List Nat)
    (hw : ∀ s, s<228 → (P s).length=20) (hL : LeftCaps228 P)
    (t : Nat) (hphase : t%76=0) (hbox : FitsBox (P (t%228)) Ds) : False := by
  have hm : P (t%228)∈boxWords Ds := (mem_boxWords (P (t%228)) Ds).mpr hbox
  have hb : (!(returns228 (P (t%228))))=true :=
    (List.all_eq_true.mp hreject) (P (t%228)) hm
  have ht := returns228_at_frame_zero P hw hL t hphase
  rw [ht] at hb
  cases hb

#print axioms returns228_at_frame_zero
#print axioms no_cap_of_boxRejected_at_frame_zero
end NeutralNineForwardSearch
