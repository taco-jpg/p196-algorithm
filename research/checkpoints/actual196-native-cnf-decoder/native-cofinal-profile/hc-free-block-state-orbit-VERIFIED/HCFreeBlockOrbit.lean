import HCTrueSpliceFreeBlocks
import LastEdgeObstruction
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

theorem gcFreeBody_append (as bs : List Bool) :
    gcFreeBody (as++bs)=gcFreeBody as++gcFreeBody bs := by
  induction as with
  | nil => rfl
  | cons b as ih => simp only [List.cons_append,gcFreeBody,ih,List.append_assoc]

/-- Exact state orbit of the two literal block actions, from the
    state reached by input coefficient 4. No action invertibility. -/
def gcBlockOrbit (M : DFA J) (s : Fin J) : Prop :=
  ∃ bs : List Bool, M.run M.start ([4]++gcFreeBody bs)=s

theorem gcBlockOrbit_start (M : DFA J) : gcBlockOrbit M (M.run M.start [4]) :=
  ⟨[],rfl⟩

theorem gcBlockOrbit_closed (M : DFA J) {s : Fin J}
    (hs : gcBlockOrbit M s) (b : Bool) :
    gcBlockOrbit M (M.run s (gcFreeBlock b)) := by
  obtain ⟨bs,he⟩ := hs
  refine ⟨bs++[b],?_⟩
  rw [gcFreeBody_append,gcFreeBody,gcFreeBody,List.append_nil,←List.append_assoc,DFA.run_append,he]

/-- Every state of this nonempty block orbit must deny both exact
    terminal suffixes. This is a constraint on the unknown original
    M's own states, not factorization through an external observer. -/
theorem gcBlockOrbit_reject_suffix (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    {s : Fin J} (h : gcBlockOrbit M s) :
    M.final (M.run s [14]) (some 14)=false ∧
      M.final (M.run s [14,14]) (some 4)=false := by
  obtain ⟨bs,he⟩ := h
  obtain ⟨h8,h3⟩ := gcFreeSource_reject M hc hsafe hs bs
  constructor
  · cases hf : M.final (M.run s [14]) (some 14)
    · rfl
    · apply False.elim (h8 ?_)
      change M.final (M.run M.start (([4]++gcFreeBody bs)++[14])) (some 14)=true
      rw [DFA.run_append,he,hf]
  · cases hf : M.final (M.run s [14,14]) (some 4)
    · rfl
    · apply False.elim (h3 ?_)
      change M.final (M.run M.start (([4]++gcFreeBody bs)++[14,14])) (some 4)=true
      rw [DFA.run_append,he,hf]

theorem gc_actual8_word : actualWord 8=⟨[10,6,14],some 14⟩ := by decide +kernel

/-- Actual t8 imposes an explicit state outside the block orbit.
    Thus every hypothetical original M has a proper nonempty
    invariant subset for the two positively generated actions. -/
theorem gcActual8_outside (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ¬ gcBlockOrbit M (M.run M.start [10,6]) := by
  intro h
  have hr := (gcBlockOrbit_reject_suffix M hc hsafe hs h).1
  have ha := actual_accepts_every M hc hs 8
  rw [gc_actual8_word] at ha
  change M.final (M.run M.start ([10,6]++[14])) (some 14)=true at ha
  rw [DFA.run_append,hr] at ha
  contradiction

/-- Actual t4 shares the source prefix [4]. Its final state after
    coefficient 11 is not the 14-image of ANY block-reachable state. -/
theorem gcActual4_outside_image (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    {s : Fin J} (h : gcBlockOrbit M s) :
    M.run M.start [4,11]≠M.run s [14] := by
  intro he
  have hr := (gcBlockOrbit_reject_suffix M hc hsafe hs h).1
  have ha := actual_accepts_every M hc hs 4
  rw [actual4_word] at ha
  change M.final (M.run M.start [4,11]) (some 14)=true at ha
  rw [he,hr] at ha
  contradiction

/-- Parameter-uniform obstruction to transitivity of the two
    literal block actions on original DFA states. Not an
    unconditional exclusion of arbitrary DFA transition monoids. -/
theorem no_original_block_orbit_transitive (M : DFA J)
    (htrans : ∀ s, gcBlockOrbit M s) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  exact gcActual8_outside M hc hsafe hs (htrans _)

/-- Exact necessary proper invariant state set with actual entrance
    outside, and actual final state outside its 14-image. -/
theorem original_block_orbit_necessary (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    (∃ s, gcBlockOrbit M s) ∧
      (∀ s b, gcBlockOrbit M s → gcBlockOrbit M (M.run s (gcFreeBlock b))) ∧
      (∀ s, gcBlockOrbit M s →
        M.final (M.run s [14]) (some 14)=false ∧
        M.final (M.run s [14,14]) (some 4)=false) ∧
      ¬gcBlockOrbit M (M.run M.start [10,6]) ∧
      (∀ s, gcBlockOrbit M s → M.run M.start [4,11]≠M.run s [14]) :=
  ⟨⟨_,gcBlockOrbit_start M⟩,fun _ b h => gcBlockOrbit_closed M h b,
    fun _ h => gcBlockOrbit_reject_suffix M hc hsafe hs h,
    gcActual8_outside M hc hsafe hs,
    fun _ h => gcActual4_outside_image M hc hsafe hs h⟩

#print axioms gcFreeBody_append
#print axioms gcBlockOrbit
#print axioms gcBlockOrbit_start
#print axioms gcBlockOrbit_closed
#print axioms gcBlockOrbit_reject_suffix
#print axioms gc_actual8_word
#print axioms gcActual8_outside
#print axioms gcActual4_outside_image
#print axioms no_original_block_orbit_transitive
#print axioms original_block_orbit_necessary
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
