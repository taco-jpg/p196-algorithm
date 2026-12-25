import P196.PeriodicCapReturn.Full684RetainedPrefix
namespace PeriodicCapReturn.Full684QuadCertificate
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def fixedPrefix (s t : Nat) : List Nat :=
  (rightFrameAt t s).targetLeft ++ word (t+1) s
def trialPrefix (s t : Nat) (A : List Nat) (d e : Nat) : List Nat :=
  prefixFrame (rightFrameAt t s) ((word t s ++ A) ++ [d]) e
def candidate (s t : Nat) (A : List Nat) (d e : Nat) : List Nat :=
  ((trialPrefix s t A d e).drop (fixedPrefix s t).length).take 4

/-- Test the complete moved prefix, including its possible target-left cell. -/
def successor? (s t : Nat) (A : List Nat) (d e : Nat) : Option (List Nat) :=
  let B := candidate s t A d e
  if B.length = 4 ∧
      (trialPrefix s t A d e).take ((fixedPrefix s t).length+4) =
        fixedPrefix s t ++ B
  then some B else none

theorem successor_complete (s t : Nat) (A B : List Nat)
    (hlen : B.length = 4) (h : Full684RetainedPrefix.Edge s t A B) :
    ∃ d : Fin 19, ∃ e : Fin 2, successor? s t A d.val e.val = some B := by
  rcases h with ⟨d,e,he⟩
  have ht : Full684RetainedPrefix.targetPrefix s t B = fixedPrefix s t ++ B := by
    simp only [Full684RetainedPrefix.targetPrefix,fixedPrefix,List.append_assoc]
  have he' : (trialPrefix s t A d.val e.val).take ((fixedPrefix s t).length+4) =
      fixedPrefix s t ++ B := by
    simpa only [ht,List.length_append,hlen,trialPrefix] using he
  have hB : candidate s t A d.val e.val = B := by
    unfold candidate
    rw [List.take_drop,he',List.drop_left]
  refine ⟨d,e,?_⟩
  dsimp only [successor?]
  rw [hB]
  exact if_pos ⟨hlen,he'⟩

/-- Cover exactly the original19*2 witnesses, not every possible target code. -/
def edgeCheckB (s t : Nat) (A : List Nat) (ok : List Nat → Bool) : Bool :=
  (List.range 19).all (fun d => (List.range 2).all (fun e =>
    match successor? s t A d e with
    | none => true
    | some B => ok B))

theorem edgeCheckB_sound (s t : Nat) (A B : List Nat) (ok : List Nat → Bool)
    (hc : edgeCheckB s t A ok = true) (hlen : B.length = 4)
    (h : Full684RetainedPrefix.Edge s t A B) : ok B = true := by
  obtain ⟨d,e,he⟩ := successor_complete s t A B hlen h
  unfold edgeCheckB at hc
  have hd := (List.all_eq_true.mp hc) d.val (List.mem_range.mpr d.isLt)
  have hh := (List.all_eq_true.mp hd) e.val (List.mem_range.mpr e.isLt)
  simpa only [he] using hh

#print axioms successor_complete
#print axioms edgeCheckB_sound
end PeriodicCapReturn.Full684QuadCertificate
