import Penult

namespace W20ScalarT240
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Finite relaxation of the physically coupled penultimate relation. -/
def penultB (t x y : Nat) : Bool :=
  (List.range 2).any fun a =>
    if t%2=1 then
      decide ((x+a)/10=scalarCarry t ∧ y=(x+a)%10+(x+scalarCarry t)%10)
    else if t%4=0 then
      decide (y=(scalar t+(x+a)/10)%10+(x+scalarCarry t)%10)
    else
      decide ((scalar t+(x+a)/10)%10+(x+scalarCarry t)%10=scalar ((t+1)%240)) &&
      (List.range 19).any fun z => (List.range 2).any fun b =>
        decide (a=(z+b)/10 ∧ y=(x+a)%10+(z+(x+scalarCarry t)/10)%10)

theorem penultB_of_step (t x y : Nat) (h : PenultStep t x y) :
    penultB t x y=true := by
  rcases h with ⟨_,_,a,ha,h⟩
  apply List.any_eq_true.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  by_cases ho : t%2=1
  · simpa only [ho,↓reduceIte,decide_eq_true_eq] using h
  · by_cases hm : t%4=0
    · simpa only [ho,hm,↓reduceIte,decide_eq_true_eq] using h
    · simp only [ho,hm,↓reduceIte] at h ⊢
      rcases h with ⟨hs,z,b,hz,hb,he,hy⟩
      simp only [Bool.and_eq_true]
      refine ⟨by simpa only [decide_eq_true_eq] using hs,?_⟩
      apply List.any_eq_true.mpr
      refine ⟨z,List.mem_range.mpr (by omega),?_⟩
      apply List.any_eq_true.mpr
      refine ⟨b,List.mem_range.mpr (by omega),?_⟩
      simpa only [decide_eq_true_eq] using And.intro he hy

theorem penultStep_mod12 (t x y : Nat) (h : PenultStep t x y) :
    PenultStep (t%12) x y := by
  have h2 : t%12%2=t%2 := by omega
  have h4 : t%12%4=t%4 := by omega
  have h6 : t%12%6=t%6 := by omega
  have hn : ((t%12+1)%240)%6=((t+1)%240)%6 := by omega
  simpa only [PenultStep,scalarCarry,scalar,h2,h4,h6,hn] using h

def penultStages : List (List (List Nat)) := [
  [
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  ],
  [
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [9,10,11,12,13,14,15,16,17,18],
    [5,14],
    [9,10,11,12,13,14,15],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [2,3,4,5,6,7,8,9],
    [8,17],
    [9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [9,10,11,12,13,14],
    [2,11],
    [1,2,3,4,5,6,7,8,9]
  ],
  [
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [12,16],
    [5,14],
    [9,10,11,12,13,14,15],
    [0,1,2,3,4,5,6,7,10,11,12],
    [4,8],
    [8,17],
    [9,10,11,12,13,14,15,16,17,18],
    [4,5,6,7,8,13,14,15,16,17,18],
    [10],
    [2],
    [1,2,3,4,5,6,7,8,9]
  ],
  [
    [4,8,13,17],
    [12,16],
    [5,14],
    [9,10,11,12,13,14,15],
    [2,6,11],
    [4,8],
    [8,17],
    [11,12,13,16,17,18],
    [5,14],
    [10],
    [2],
    [2,3,4,5,6,7,8,9]
  ],
  [
    [4,8,13,17],
    [12,16],
    [5,14],
    [10,12,15],
    [2,6,11],
    [4,8],
    [8,17],
    [12,16],
    [5,14],
    [10],
    [2],
    [2,4,6,8]
  ]
]

def penultDomain (stage phase : Nat) : List Nat :=
  (penultStages.getD stage []).getD (phase%12) []

def penultPrune (stage phase : Nat) : List Nat :=
  (penultDomain stage phase).filter fun x =>
    (penultDomain stage ((phase+11)%12)).any (fun y => penultB ((phase+11)%12) y x) &&
    (penultDomain stage ((phase+1)%12)).any (fun y => penultB phase x y)

/-- Four exact incoming/outgoing pruning rounds. This is a finite certificate
for the explicit arithmetic relation, not a claim of12-periodic cap words. -/
theorem penult_prune_checked :
    ∀ k : Fin 4, ∀ p : Fin 12,
      penultDomain (k.val+1) p.val=penultPrune k.val p.val := by
  decide +kernel

private theorem penult_initial_checked :
    ∀ p : Fin 12, penultDomain 0 p.val=List.range 19 := by
  decide +kernel

/-- Every complete240-edge walk survives each of the four pruning rounds.
The predecessor is (t+239)%240 and the actual closing edge is retained. -/
theorem penult_closed_domains (X : Nat → Nat)
    (hb : ∀ t, t<240 → X t≤18)
    (he : ∀ t, t<240 → penultB (t%12) (X t) (X ((t+1)%240))=true) :
    ∀ k, k≤4 → ∀ t, t<240 → X t∈penultDomain k (t%12) := by
  intro k
  induction k with
  | zero =>
    intro hk t ht
    rw [penult_initial_checked ⟨t%12,by omega⟩]
    exact List.mem_range.mpr (by have h := hb t ht; omega)
  | succ k ih =>
    intro hk t ht
    have hkm : k<4 := by omega
    have hp : (t+239)%240<240 := by omega
    have hn : (t+1)%240<240 := by omega
    have hpn : ((t+239)%240+1)%240=t := by omega
    have hpm : ((t+239)%240)%12=(t%12+11)%12 := by omega
    have hnm : ((t+1)%240)%12=(t%12+1)%12 := by omega
    rw [penult_prune_checked ⟨k,hkm⟩ ⟨t%12,by omega⟩]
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

#print axioms penultB_of_step
#print axioms penult_prune_checked
#print axioms penult_closed_domains

/-- Exact phase-dependent penultimate domains for an arbitrary accepted
240-row trace. This does not identify rows twelve phases apart. -/
theorem caps_penult_domains (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    penultDigit width (rows.getD t [])∈penultDomain 4 (t%12) := by
  apply penult_closed_domains (fun s => penultDigit width (rows.getD s []))
    ?_ ?_ 4 (by decide) t ht
  · intro s hs
    exact (caps_penult_step width rows hw h s hs).1
  · intro s hs
    exact penultB_of_step (s%12) _ _
      (penultStep_mod12 s _ _ (caps_penult_step width rows hw h s hs))

theorem caps_penult_phase_nine (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240)
    (hp : t%12=9) : penultDigit width (rows.getD t [])=10 := by
  have hd := caps_penult_domains width rows hw h t ht
  rw [hp] at hd
  change penultDigit width (rows.getD t [])∈[10] at hd
  exact List.mem_singleton.mp hd

theorem caps_penult_phase_ten (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240)
    (hp : t%12=10) : penultDigit width (rows.getD t [])=2 := by
  have hd := caps_penult_domains width rows hw h t ht
  rw [hp] at hd
  change penultDigit width (rows.getD t [])∈[2] at hd
  exact List.mem_singleton.mp hd

private theorem penult_no_nine_checked : ∀ p : Fin 12, 9∉penultDomain 4 p.val := by
  decide +kernel

/-- The penultimate column is nonneutral at every phase, so it cannot
transmit an unknown incoming carry through a run of9s. -/
theorem caps_penult_ne_nine (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    penultDigit width (rows.getD t [])≠9 := by
  intro he
  have hd := caps_penult_domains width rows hw h t ht
  rw [he] at hd
  exact penult_no_nine_checked ⟨t%12,by omega⟩ hd

/-- Every binary incoming carry has the same outgoing carry through the
penultimate cell. The coefficient itself may still vary around the cycle. -/
theorem caps_penult_carry_reset (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t c : Nat)
    (ht : t<240) (hc : c≤1) :
    (penultDigit width (rows.getD t [])+c)/10=
      penultDigit width (rows.getD t []) / 10 := by
  have hb := (caps_penult_step width rows hw h t ht).1
  have hn := caps_penult_ne_nine width rows hw h t ht
  omega

/-- This relaxed cycle prevents interpreting the necessary projection as
an all-phase scalar-tail peeling theorem. It is not a physical cap witness. -/
def penultRelaxedCycle : List Nat := [4,12,5,10,2,4,8,12,5,10,2,2]

theorem penult_relaxed_cycle_checked :
    ∀ t : Fin 12, penultB t.val (penultRelaxedCycle.getD t.val 0)
      (penultRelaxedCycle.getD ((t.val+1)%12) 0)=true := by
  decide +kernel

theorem penult_relaxed_cycle_not_scalar : penultRelaxedCycle.getD 0 0≠scalar 0 := by
  decide +kernel

#print axioms caps_penult_domains
#print axioms caps_penult_phase_nine
#print axioms caps_penult_phase_ten
#print axioms caps_penult_ne_nine
#print axioms caps_penult_carry_reset
#print axioms penult_relaxed_cycle_checked
end W20ScalarT240

