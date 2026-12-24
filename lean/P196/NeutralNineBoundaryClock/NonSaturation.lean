import P196.NeutralNineOddAbsorption.Route

/-! The complete neutral LEFT20 cycle never has a saturated free-nine row.
The checked charge table leaves ten literal starting phases. The finite
obligation follows only the single explicit all-nine word, for at most
five original edges, retaining every physical guard and crop. -/
namespace NeutralNineBoundaryClock.NonSaturation

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private def nextFree (t : Nat) (P : List Nat) : List Nat :=
  ((frameWindow (leftFrameAt t (leftCarry P t)) (P++[9,9])).drop
    (tableFrame (t%76)).targetLeft.length).take 20

private def checkEdge (t : Nat) (P : List Nat) : Bool :=
  @decide
    (Accept (leftFrameAt t (leftCarry P t)) (P++[9,9])
      (nextFree t P++[9,9]))
    (by unfold Accept bounded; infer_instance)

private def follows : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n+1, t, P => checkEdge t P && follows n ((t+1)%76) (nextFree t P)

private theorem accepted_next (t : Nat) (P P' : List Nat)
    (hw : P'.length=20)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    nextFree t P=P' := by
  have he := h.2.2.1
  change frameWindow (leftFrameAt t (leftCarry P t)) (P++[9,9])=
    (tableFrame (t%76)).targetLeft++(P'++[9,9])++
      List.replicate (tableFrame (t%76)).targetRight.length 9 at he
  unfold nextFree
  rw [he,List.append_assoc,List.drop_left]
  rw [← hw]
  simpa only [List.append_assoc] using
    (@List.take_left Nat P' ([9,9]++List.replicate (tableFrame (t%76)).targetRight.length 9))

private def row (P : Nat → List Nat) (t : Nat) : List Nat := P (t%228)

private theorem caps_at (P : Nat → List Nat) (hL : LeftCaps228 P) (t : Nat) :
    Accept (leftFrameAt (t%76) (leftCarry (row P t) (t%76)))
      (row P t++[9,9]) (row P (t+1)++[9,9]) := by
  have h := hL (t%228) (Nat.mod_lt _ (by decide))
  have hm : (t%228)%76=t%76 := Nat.mod_mod_of_dvd t (by decide : 76∣228)
  simpa only [row,leftFrameAt,leftCarry,Nat.mod_mod,Nat.mod_add_mod,hm] using h

private theorem actual_follows (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (n t : Nat) : follows n (t%76) (row P t)=true := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have h := caps_at P hL t
    have hn := accepted_next (t%76) (row P t) (row P (t+1))
      (hw _ (Nat.mod_lt _ (by decide))) h
    have hok : checkEdge (t%76) (row P t)=true := by
      letI : Decidable (Accept
        (leftFrameAt (t%76) (leftCarry (row P t) (t%76)))
        (row P t++[9,9]) (nextFree (t%76) (row P t)++[9,9])) := by
          unfold Accept bounded
          infer_instance
      unfold checkEdge
      apply decide_eq_true
      rw [hn]
      exact h
    rw [follows,hok,Bool.true_and,hn]
    simpa only [Nat.mod_add_mod] using ih (t+1)

private theorem closed_nine_paths : ∀ t : Fin 76,
    rho t.val=0 →
      follows 5 t.val (List.replicate 20 9)=false := by
  decide +kernel

/-- No independent row of an actual returning neutral LEFT20 cap is
entirely nine. No carry pattern or shorter word period is assumed. -/
theorem no_nine_row (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) : P t≠List.replicate 20 9 := by
  intro hall
  have hcharge := left20_charge_rows P hw hL t ht
  rw [hall] at hcharge
  rw [all_nine_charge] at hcharge
  have hzero : rho t=0 := by omega
  have hphase : rho (t%76)=0 := by
    simpa only [rho,Nat.mod_mod] using hzero
  have hdead := closed_nine_paths ⟨t%76,Nat.mod_lt _ (by decide)⟩ hphase
  have htrace := actual_follows P hw hL 5 t
  have hr : row P t=P t := by simp only [row,Nat.mod_eq_of_lt ht]
  rw [hr,hall] at htrace
  rw [htrace] at hdead
  cases hdead

/-- Every free row has a non-nine boundary before imposing any additional
condition on the transmitted carry stream. -/
theorem tail_at_most_nineteen (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) : tailNines (P t)≤19 := by
  have hb : tailNines (P t)≤20 := by
    simpa only [hw t ht] using tailNines_bound (P t)
  by_cases he : tailNines (P t)=20
  · have hl : tailNines (P t)=(P t).length := by rw [he,hw t ht]
    have hall : P t=List.replicate 20 9 := by
      simpa only [hw t ht] using (tailNines_eq_length (P t)).mp hl
    exact False.elim (no_nine_row P hw hL t ht hall)
  · omega

#print axioms no_nine_row
#print axioms tail_at_most_nineteen
end NeutralNineBoundaryClock.NonSaturation
