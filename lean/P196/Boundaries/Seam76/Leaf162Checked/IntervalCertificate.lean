import Std

/-! Checked conditional Leaf162 dependency, recovered from the private ReplayReady
archive. These interval-cover primitives do not establish physical-model projection.
See reports/boundaries/seam-period-76/leaf162-conditional-certificate.md for provenance, scope, and the proof-only repair. -/
namespace N76IntervalCertificate
abbrev Interval := Int × Int

def Covered (z : Int) (rs : List Interval) : Prop :=
  ∃ r ∈ rs, r.1 ≤ z ∧ z ≤ r.2

def shiftOK (a : Int) (old : List Interval) (d : List Int)
    (next : List Interval) : Bool :=
  old.all fun r => d.all fun v => next.any fun s =>
    decide (s.1 ≤ r.1 + a*v ∧ r.2 + a*v ≤ s.2)

theorem shift_sound (a z v : Int) (old : List Interval) (d : List Int)
    (next : List Interval) (h : shiftOK a old d next = true)
    (hz : Covered z old) (hv : v ∈ d) : Covered (z + a*v) next := by
  obtain ⟨r, hr, hl, hu⟩ := hz
  unfold shiftOK at h
  have h1 := List.all_eq_true.mp h r hr
  have h2 := List.all_eq_true.mp h1 v hv
  obtain ⟨s, hs, h3⟩ := List.any_eq_true.mp h2
  have h4 : s.1 ≤ r.1 + a*v ∧ r.2 + a*v ≤ s.2 := of_decide_eq_true h3
  exact ⟨s, hs, by omega, by omega⟩

def restrictOK (a : Int) (d keep : List Int) (rs allowed : List Interval) : Bool :=
  d.all fun v => if v ∈ keep then true else
    rs.all fun r => allowed.all fun s =>
      decide (r.2 + a*v < s.1 ∨ s.2 < r.1 + a*v)

theorem restrict_sound (a z v : Int) (d keep : List Int) (rs allowed : List Interval)
    (h : restrictOK a d keep rs allowed = true) (hv : v ∈ d)
    (hz : Covered z rs) (hw : Covered (z + a*v) allowed) : v ∈ keep := by
  apply Classical.byContradiction
  intro hn
  unfold restrictOK at h
  have h1 := List.all_eq_true.mp h v hv
  simp only [if_neg hn] at h1
  obtain ⟨r, hr, hl, hu⟩ := hz
  obtain ⟨s, hs, sl, su⟩ := hw
  have h2 := List.all_eq_true.mp h1 r hr
  have h3 := List.all_eq_true.mp h2 s hs
  have h4 : r.2 + a*v < s.1 ∨ s.2 < r.1 + a*v := of_decide_eq_true h3
  omega

def disjointOK (rs allowed : List Interval) : Bool :=
  rs.all fun r => allowed.all fun s => decide (r.2 < s.1 ∨ s.2 < r.1)

theorem disjoint_sound (z : Int) (rs allowed : List Interval)
    (h : disjointOK rs allowed = true) (hz : Covered z rs)
    (hw : Covered z allowed) : False := by
  obtain ⟨r, hr, hl, hu⟩ := hz
  obtain ⟨s, hs, sl, su⟩ := hw
  unfold disjointOK at h
  have h1 := List.all_eq_true.mp h r hr
  have h2 := List.all_eq_true.mp h1 s hs
  have h3 : r.2 < s.1 ∨ s.2 < r.1 := of_decide_eq_true h2
  omega

 theorem zero_covered : Covered 0 [(0, 0)] := by
  exact ⟨(0, 0), by simp, by decide, by decide⟩
end N76IntervalCertificate
