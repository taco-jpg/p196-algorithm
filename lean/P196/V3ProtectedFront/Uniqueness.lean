import P196.V3ProtectedFront.Observation

/-! A captured first defect has a unique absolute position at a fixed phase.
The statement uses the actual pairword, not a chosen finite-graph path. -/
namespace V3ProtectedFront.Uniqueness
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.Observation
open V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem outerPrefix_value (p : Fin 8) (q : Nat) (r : Fin 20)
    (i : Nat) (hlo : 39≤i) (hhi : i<(outerPrefix p q r).length) :
    gv (outerPrefix p q r) i=bulk p (i-39) := by
  have hc := (phase_bounds p).1
  have ht := (phase_bounds p).2.1
  have hne : tile p≠[] := by intro he; simp [he] at ht
  have hlen := prefix_length p q r
  rw [outerPrefix,gv_append_right _ _ _ (by omega),hc]
  by_cases hi : i-39<20*q
  · rw [gv_append_left _ _ _ (by rw [length_rp,ht]; exact hi)]
    rw [gv_rp _ hne q _ (by simpa only [ht] using hi),ht]
    rfl
  · rw [gv_append_right _ _ _ (by rw [length_rp,ht]; omega),length_rp,ht]
    have hj : i-39-20*q<r.val := by omega
    have hm : (i-39)%20=i-39-20*q := by omega
    unfold gv
    rw [List.getElem?_take_of_lt hj]
    simp only [bulk,hm,List.getD_eq_getElem?_getD]

private theorem view_before (N q : Nat) (s : State) (hv : View N q s)
    (i : Nat) (hi : i<(observedPrefix q s).length) :
    gv (sourceWord N) i=gv (observedPrefix q s) i := by
  have hh := congrArg (fun L : List Nat => gv L i) (view_prefix N q s hv)
  simpa only [gv,List.getElem?_take_of_lt hi] using hh

private theorem view_cell (N q : Nat) (s : State) (hv : View N q s)
    (j : Nat) (hj : j<4) :
    gv (sourceWord N) ((observedPrefix q s).length+j)=gv (sourceWindow s) j := by
  obtain ⟨E,he⟩ := hv
  have hh : sourceWord N=observedPrefix q s++
      (sourceWindow s++(E++(observedPrefix q s++sourceWindow s).reverse)) := by
    simpa only [frame,List.append_assoc] using he
  rw [hh,gv_append_right _ _ _ (by omega),Nat.add_sub_cancel_left]
  exact gv_append_left _ _ _ (by simpa only [sourceWindow_length] using hj)

theorem view_value (N q : Nat) (s : State) (hv : View N q s) :
    gv (sourceWord N) (position q s)=s.value := by
  have hh := view_cell N q s hv 2 (by decide)
  simpa [position,sourceWindow,gv] using hh

/-- Every earlier coefficient beyond the cap is the prescribed periodic one. -/
theorem view_clean (N q : Nat) (s : State) (hv : View N q s)
    (i : Nat) (hlo : 39≤i) (hhi : i<position q s) :
    gv (sourceWord N) i=bulk s.phase (i-39) := by
  have hlen : (observedPrefix q s).length=39+20*q+(s.residue+18)%20 := by
    simpa only [observedPrefix,start] using prefix_length s.phase q (start s)
  by_cases hi : i<(observedPrefix q s).length
  · rw [view_before N q s hv i hi]
    exact outerPrefix_value s.phase q (start s) i hlo hi
  · have hcases : i=(observedPrefix q s).length ∨ i=(observedPrefix q s).length+1 := by
      unfold position at hhi
      omega
    rcases hcases with he|he
    · have hh := view_cell N q s hv 0 (by decide)
      have hm : (i-39)%20=(s.residue+18)%20 := by omega
      change gv (sourceWord N) ((observedPrefix q s).length+0)=bulk s.phase (s.residue+18) at hh
      simpa only [Nat.add_zero,←he,bulk,hm] using hh
    · have hh := view_cell N q s hv 1 (by decide)
      have hm : (i-39)%20=(s.residue+19)%20 := by omega
      change gv (sourceWord N) ((observedPrefix q s).length+1)=bulk s.phase (s.residue+19) at hh
      simpa only [←he,bulk,hm] using hh

theorem view_mismatch (N q : Nat) (s : State) (hv : View N q s)
    (hr : s.residue<20) (hm : s.value≠bulk s.phase s.residue) :
    gv (sourceWord N) (position q s)≠bulk s.phase (position q s-39) := by
  rw [view_value N q s hv]
  have he : (position q s-39)%20=s.residue := by
    unfold position observedPrefix
    rw [prefix_length]
    simp only [start]
    omega
  simpa only [bulk,he,Nat.mod_eq_of_lt hr] using hm

/-- Equal actual pairwords at one phase cannot place the first defect at
different absolute indices, regardless of the chosen tile quotient. -/
theorem view_position_unique (N q q' : Nat) (s z : State)
    (hs : View N q s) (hz : View N q' z) (hp : s.phase=z.phase)
    (hsr : s.residue<20) (hsm : s.value≠bulk s.phase s.residue)
    (hzr : z.residue<20) (hzm : z.value≠bulk z.phase z.residue) :
    position q s=position q' z := by
  apply Classical.byContradiction
  intro hn
  have hh : position q s<position q' z ∨ position q' z<position q s := by omega
  rcases hh with hlt|hlt
  · have hc := view_clean N q' z hz (position q s) (by have := position_lower q s; omega) hlt
    rw [←hp] at hc
    exact view_mismatch N q s hs hsr hsm hc
  · have hc := view_clean N q s hs (position q' z) (by have := position_lower q' z; omega) hlt
    rw [hp] at hc
    exact view_mismatch N q' z hz hzr hzm hc

theorem certified_position_unique (N q q' ps pz : Nat) (s z : State)
    (hs : View N q s) (hz : View N q' z) (hp : s.phase=z.phase)
    (cs : Certified s ps) (cz : Certified z pz) :
    position q s=position q' z := by
  have bs := certified_bounds s ps cs
  have bz := certified_bounds z pz cz
  exact view_position_unique N q q' s z hs hz hp bs.1 bs.2.2.2.2 bz.1 bz.2.2.2.2

#print axioms view_value
#print axioms view_clean
#print axioms view_mismatch
#print axioms view_position_unique
#print axioms certified_position_unique
end V3ProtectedFront.Uniqueness
