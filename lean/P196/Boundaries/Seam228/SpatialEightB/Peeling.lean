import P196.Boundaries.Seam228.SpatialEightB.Caps
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.RightPeel

/-! Conditional physical peeling for the selected spatial-eight collars.
The only head-forcing premise is explicit. No numerical prefix graph is
assumed verified, and no cap existence or exclusion is asserted here.
The existing generic converse to right extension is reused unchanged.
-/
namespace N228SpatialEightB
open N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem peel_lowIn_bound (t s : Nat) : lowIn t s ≤ 1 := by
  have hb := (cell_facts t (s+7)).1
  dsimp only [lowIn]
  omega

private theorem peel_lowIn_succ (t s : Nat) : lowIn t (s+1)=highIn t s := by
  simp only [lowIn,highIn,Nat.add_assoc,show 1+7=8 from rfl,cell_eight]

private theorem peel_lastDigit_succ (t s : Nat) :
    lastDigit t (s+1)=highDigit t s := by
  simp only [lastDigit,highDigit,highIn,Nat.add_assoc,
    show 1+7=8 from rfl,cell_eight]

private theorem peel_low_reset (t s : Nat) :
    (cell t s+lowIn t s)/10=lowIn t (s+1) := by
  have hb := cell_facts t s
  have hc := peel_lowIn_bound t s
  rw [peel_lowIn_succ]
  dsimp only [highIn]
  omega

/-- Move the repeated first cell from the free cap to the left of the
rotated collar. This is a literal list identity, with no dynamics premise. -/
theorem right_peel_word (t s : Nat) (R : List Nat) :
    word t s++(cell t s::R)=cell t s::(word t (s+1)++R) := by
  simp [word,Nat.add_assoc,cell_eight]

/-- A complete accepted edge whose two free heads match the collar heads
can be shortened by one cell, with the spatial cut shifted by one.
The boundary equation is extracted from that same complete acceptance. -/
theorem right_cap_peel (t s : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAt t s)
      (word t s++(cell t s::R))
      (word (t+1) s++(cell (t+1) s::Z))) :
    Accept (rightFrameAt t (s+1))
      (word t (s+1)++R) (word (t+1) (s+1)++Z) := by
  let f := tableFrame (t%76)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hR : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hhigh : exitCarry (word t (s+1)++R).reverse f.highIn=highIn t (s+1) :=
    (tile t (s+1)).right_exit R _ hR hf.highIn
  have hlow := peel_low_reset t s
  have hh : Accept
      (rightFrame f (lowIn t s) (lastDigit t s) (cell (t+1) (s+7)))
      (cell t s::(word t (s+1)++R))
      (cell (t+1) s::(word (t+1) (s+1)++Z)) := by
    simpa only [f,right_frame_formula,right_peel_word] using h
  have hboundary : lowDigit t s+
      (if f.highLeft0.length=0 then highDigit t s else lastDigit t s)=
      (if f.targetLeft.length=0 then cell (t+1) s else cell (t+1) (s+7)) := by
    have hw := hh.2.2.1
    rw [right_window_extend f (word t (s+1)++R) (cell t s)
      (lowIn t (s+1)) (lowIn t s) (highIn t (s+1))
      (lowDigit t s) (highDigit t s) (lastDigit t s)
      (cell (t+1) s) (cell (t+1) (s+7))
      hf.highSum hlow rfl hhigh rfl] at hw
    have hh := congrArg (fun xs : List Nat => xs.headD 0) hw
    by_cases ht : f.targetLeft.length=0
    · simpa [rightFrame,ht] using hh
    · have ht1 : f.targetLeft.length=1 := by
        have hs := hf.targetSum
        change f.targetLeft.length+f.targetRight.length=1 at hs
        omega
      simpa [rightFrame,ht,ht1] using hh
  have he := right_accept_peel f
    (word t (s+1)++R) (word (t+1) (s+1)++Z)
    (cell t s) (lowIn t (s+1)) (lowIn t s) (highIn t (s+1))
    (lowDigit t s) (highDigit t s) (lastDigit t s)
    (cell (t+1) s) (cell (t+1) (s+7))
    hf.highSum hf.targetSum hlow rfl hhigh rfl hboundary hh
  simpa only [f,right_frame_formula,peel_lastDigit_succ,Nat.add_assoc,
    show 1+7=8 from rfl,cell_eight] using he

def BulkHead228 (R : Nat → List Nat) (s : Nat) : Prop :=
  ∀ t, t<228 → R t=cell t s::(R t).tail

def peelRight (R : Nat → List Nat) (t : Nat) : List Nat := (R t).tail

private theorem peel_cell_mod228 (t s : Nat) : cell (t%228) s=cell t s := by
  simp only [cell,Nat.mod_mod]

/-- All actual228 edges survive peeling, including the closing227-to0 edge.
The cap rows remain independent; only their first coefficient is specified. -/
theorem rightCaps228_peel (R : Nat → List Nat) (s : Nat)
    (h : RightCaps228 R s) (hhead : BulkHead228 R s) :
    RightCaps228 (peelRight R) (s+1) := by
  intro t ht
  have hh := h t ht
  have hn := hhead ((t+1)%228) (Nat.mod_lt _ (by decide))
  have hn' : R ((t+1)%228)=cell (t+1) s::(R ((t+1)%228)).tail := by
    simpa only [peel_cell_mod228] using hn
  rw [hhead t ht,hn'] at hh
  exact right_cap_peel t s (R t).tail (R ((t+1)%228)).tail hh

/-- The explicit head premise guarantees a strict one-cell reduction at
every physical phase; empty caps are not silently treated as peelable. -/
theorem peelRight_length (R : Nat → List Nat) (s t : Nat)
    (hhead : BulkHead228 R s) (ht : t<228) :
    (peelRight R t).length+1=(R t).length := by
  have hh := congrArg List.length (hhead t ht)
  simpa only [peelRight,List.length_cons] using hh.symm

/-- The two remaining numerical/physical obligations are explicit:
exclude the short caps and force the bulk head on every longer cap.
Once both are verified at every cut, the existing physical peel proves
the arbitrary-width conclusion by descent on the root row's length. -/
theorem no_right_caps228_of_peeling
    (hshort : ∀ (R : Nat → List Nat) (s : Nat),
      RightCaps228 R s → (R 0).length<8 → False)
    (hforce : ∀ (R : Nat → List Nat) (s : Nat),
      RightCaps228 R s → 8≤(R 0).length → BulkHead228 R s) :
    ∀ (R : Nat → List Nat) (s : Nat), ¬RightCaps228 R s := by
  have hall : ∀ n, ∀ (R : Nat → List Nat) (s : Nat),
      (R 0).length=n → ¬RightCaps228 R s := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro R s hn h
      by_cases hsmall : n<8
      · exact hshort R s h (by omega)
      · have hhead := hforce R s h (by omega)
        have hp := rightCaps228_peel R s h hhead
        have hl := peelRight_length R s 0 hhead (by decide)
        have hlt : (peelRight R 0).length<n := by omega
        exact ih _ hlt (peelRight R) (s+1) rfl hp
  intro R s
  exact hall (R 0).length R s rfl

#print axioms right_cap_peel
#print axioms rightCaps228_peel
#print axioms peelRight_length
#print axioms no_right_caps228_of_peeling
end N228SpatialEightB
