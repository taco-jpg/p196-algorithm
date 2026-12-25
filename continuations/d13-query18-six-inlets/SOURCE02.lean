import P196.UniformSixRelaxationProbe.ThirteenSixEighteenSparseInlets

/-! Source-only continuation, native verification pending.
Four depth-two carry arguments reduce the observed inlets from ten to six.
Every argument uses the same fields; no terminal port or hidden return is added. -/
namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem depth_two_eight (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) :
    A 8 2=9 ∧ L 8 2=0 ∧ H 8 2=1 := by
  have w8 : A 8 1=15 := by simpa [word] using values ⟨8,by decide⟩
  have w9 : A 9 1=5 := by simpa [word] using values ⟨9,by decide⟩
  have h8 : H 8 1=1 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨8,by decide⟩
  have bl := (r.bounds 8 (by decide) 1).2.1
  have bz := (r.bounds 8 (by decide) 2).1
  have bl2 := (r.bounds 8 (by decide) 2).2.1
  have low : L 8 1 = (A 8 2 + L 8 2) / 10 := r.low 8 (by decide) 1 (by decide) (by decide)
  have step : A 9 1 = (A 8 1 + L 8 1) % 10 + (A 8 2 + H 8 1) % 10 := r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
  have high : H 8 2 = (A 8 2 + H 8 1) / 10 := r.high 8 (by decide) 2 (by decide) (by decide)
  simp only [w8,w9,h8] at step
  simp only [h8] at high
  omega

private theorem depth_two_fourteen (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) :
    A 14 2=9 ∧ L 14 2=1 ∧ H 14 2=0 := by
  have w14 : A 14 1=5 := by simpa [word] using values ⟨14,by decide⟩
  have w15 : A 15 1=15 := by simpa [word] using values ⟨15,by decide⟩
  have h14 : H 14 1=0 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨14,by decide⟩
  have bl := (r.bounds 14 (by decide) 1).2.1
  have bz := (r.bounds 14 (by decide) 2).1
  have bl2 := (r.bounds 14 (by decide) 2).2.1
  have low : L 14 1 = (A 14 2 + L 14 2) / 10 := r.low 14 (by decide) 1 (by decide) (by decide)
  have step : A 15 1 = (A 14 1 + L 14 1) % 10 + (A 14 2 + H 14 1) % 10 := r.even 14 (by decide) (by decide) 1 (by decide) (by decide)
  have high : H 14 2 = (A 14 2 + H 14 1) / 10 := r.high 14 (by decide) 2 (by decide) (by decide)
  simp only [w14,w15,h14] at step
  simp only [h14] at high
  omega

/-- Rows8..11 force the ninth inlet without an observed inlet premise. -/
theorem inlet_nine_forced (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) : L 9 1=1 := by
  rcases depth_two_eight A L H r values with ⟨z8,l82,h82⟩
  have z9lower : 9≤A 9 2 := by
    have step : A 9 2 = (A 8 2 + L 8 2) % 10 + (A 8 3 + H 8 2) % 10 := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    simp only [z8,l82,h82] at step
    omega
  have w10 : A 10 1=11 := by simpa [word] using values ⟨10,by decide⟩
  have w11 : A 11 1=4 := by simpa [word] using values ⟨11,by decide⟩
  have h10 : H 10 1=1 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨10,by decide⟩
  have z10cases : A 10 2=2 ∨ A 10 2=11 := by
    have bz := (r.bounds 10 (by decide) 2).1
    have bl := (r.bounds 10 (by decide) 1).2.1
    have bl2 := (r.bounds 10 (by decide) 2).2.1
    have low : L 10 1 = (A 10 2 + L 10 2) / 10 := r.low 10 (by decide) 1 (by decide) (by decide)
    have step : A 11 1 = (A 10 1 + L 10 1) % 10 + (A 10 2 + H 10 1) % 10 := r.even 10 (by decide) (by decide) 1 (by decide) (by decide)
    simp only [w10,w11,h10] at step
    omega
  have h9 : H 9 1=0 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨9,by decide⟩
  have bl := (r.bounds 9 (by decide) 1).2.1
  have bl2 := (r.bounds 9 (by decide) 2).2.1
  have low : L 9 1 = (A 9 2 + L 9 2) / 10 := r.low 9 (by decide) 1 (by decide) (by decide)
  have step : A 10 2 = (A 9 2 + L 9 2) % 10 + (A 9 2 + H 9 1) % 10 := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
  simp only [h9] at step
  omega

/-- Rows14..17 force the fifteenth inlet without an observed inlet premise. -/
theorem inlet_fifteen_forced (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) : L 15 1=0 := by
  rcases depth_two_fourteen A L H r values with ⟨z14,l142,h142⟩
  have z15upper : A 15 2≤9 := by
    have step : A 15 2 = (A 14 2 + L 14 2) % 10 + (A 14 3 + H 14 2) % 10 := r.even 14 (by decide) (by decide) 2 (by decide) (by decide)
    simp only [z14,l142,h142] at step
    omega
  have w16 : A 16 1=11 := by simpa [word] using values ⟨16,by decide⟩
  have w17 : A 17 1=6 := by simpa [word] using values ⟨17,by decide⟩
  have h16 : H 16 1=1 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨16,by decide⟩
  have z16cases : A 16 2=4 ∨ A 16 2=13 := by
    have bz := (r.bounds 16 (by decide) 2).1
    have bl := (r.bounds 16 (by decide) 1).2.1
    have bl2 := (r.bounds 16 (by decide) 2).2.1
    have low : L 16 1 = (A 16 2 + L 16 2) / 10 := r.low 16 (by decide) 1 (by decide) (by decide)
    have step : A 17 1 = (A 16 1 + L 16 1) % 10 + (A 16 2 + H 16 1) % 10 := r.even 16 (by decide) (by decide) 1 (by decide) (by decide)
    simp only [w16,w17,h16] at step
    omega
  have h15 : H 15 1=1 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨15,by decide⟩
  have bl := (r.bounds 15 (by decide) 1).2.1
  have bl2 := (r.bounds 15 (by decide) 2).2.1
  have low : L 15 1 = (A 15 2 + L 15 2) / 10 := r.low 15 (by decide) 1 (by decide) (by decide)
  have step : A 16 2 = (A 15 2 + L 15 2) % 10 + (A 15 2 + H 15 1) % 10 := r.odd 15 (by decide) (by decide) 2 (by decide) (by decide)
  simp only [h15] at step
  omega

/-- The sixth zero inlet forces the seventh inlet to one. -/
theorem inlet_seven_of_six_zero (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (h6 : L 6 1=0) : L 7 1=1 := by
  have w6 : A 6 1=0 := by simpa [word] using values ⟨6,by decide⟩
  have w7 : A 7 1=7 := by simpa [word] using values ⟨7,by decide⟩
  have high6 : H 6 1=0 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨6,by decide⟩
  have z6 : A 6 2=7 := by
    have bz := (r.bounds 6 (by decide) 2).1
    have bl2 := (r.bounds 6 (by decide) 2).2.1
    have low : L 6 1 = (A 6 2 + L 6 2) / 10 := r.low 6 (by decide) 1 (by decide) (by decide)
    have step : A 7 1 = (A 6 1 + L 6 1) % 10 + (A 6 2 + H 6 1) % 10 := r.even 6 (by decide) (by decide) 1 (by decide) (by decide)
    simp only [w6,w7,h6,high6] at step
    rw [h6] at low
    omega
  have h62 : H 6 2=0 := by
    have high : H 6 2 = (A 6 2 + H 6 1) / 10 := r.high 6 (by decide) 2 (by decide) (by decide)
    simp only [z6,high6] at high
    omega
  have z7lower : 7≤A 7 2 := by
    have bl2 := (r.bounds 6 (by decide) 2).2.1
    have step : A 7 2 = (A 6 2 + L 6 2) % 10 + (A 6 3 + H 6 2) % 10 := r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    simp only [z6,h62] at step
    omega
  have z8 := (depth_two_eight A L H r values).1
  have high7 : H 7 1=0 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨7,by decide⟩
  have bl := (r.bounds 7 (by decide) 1).2.1
  have bl2 := (r.bounds 7 (by decide) 2).2.1
  have low : L 7 1 = (A 7 2 + L 7 2) / 10 := r.low 7 (by decide) 1 (by decide) (by decide)
  have step : A 8 2 = (A 7 2 + L 7 2) % 10 + (A 7 2 + H 7 1) % 10 := r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
  simp only [z8,high7] at step
  omega

/-- The twelfth one inlet forces the thirteenth inlet to zero. -/
theorem inlet_thirteen_of_twelve_one (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (h12 : L 12 1=1) : L 13 1=0 := by
  have w12 : A 12 1=8 := by simpa [word] using values ⟨12,by decide⟩
  have w13 : A 13 1=12 := by simpa [word] using values ⟨13,by decide⟩
  have high12 : H 12 1=0 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨12,by decide⟩
  have z12 : A 12 2=13 := by
    have bz := (r.bounds 12 (by decide) 2).1
    have bl2 := (r.bounds 12 (by decide) 2).2.1
    have low : L 12 1 = (A 12 2 + L 12 2) / 10 := r.low 12 (by decide) 1 (by decide) (by decide)
    have step : A 13 1 = (A 12 1 + L 12 1) % 10 + (A 12 2 + H 12 1) % 10 := r.even 12 (by decide) (by decide) 1 (by decide) (by decide)
    simp only [w12,w13,h12,high12] at step
    rw [h12] at low
    omega
  have h122 : H 12 2=1 := by
    have high : H 12 2 = (A 12 2 + H 12 1) / 10 := r.high 12 (by decide) 2 (by decide) (by decide)
    simp only [z12,high12] at high
    omega
  have z13upper : A 13 2≤13 := by
    have bl2 := (r.bounds 12 (by decide) 2).2.1
    have step : A 13 2 = (A 12 2 + L 12 2) % 10 + (A 12 3 + H 12 2) % 10 := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    simp only [z12,h122] at step
    omega
  have z14 := (depth_two_fourteen A L H r values).1
  have high13 : H 13 1=1 := by
    simpa [highWord] using (highs_forced A L H r values) ⟨13,by decide⟩
  have bl := (r.bounds 13 (by decide) 1).2.1
  have bl2 := (r.bounds 13 (by decide) 2).2.1
  have low : L 13 1 = (A 13 2 + L 13 2) / 10 := r.low 13 (by decide) 1 (by decide) (by decide)
  have step : A 14 2 = (A 13 2 + L 13 2) % 10 + (A 13 2 + H 13 1) % 10 := r.odd 13 (by decide) (by decide) 2 (by decide) (by decide)
  simp only [z14,high13] at step
  omega

def SixInlets (L : Nat → Nat → Nat) : Prop :=
  L 0 1=0 ∧ L 2 1=0 ∧ L 6 1=0 ∧ L 10 1=0 ∧ L 12 1=1 ∧ L 16 1=1

theorem sparse_of_six (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (six : SixInlets L) : SparseInlets L := by
  rcases six with ⟨h0,h2,h6,h10,h12,h16⟩
  exact ⟨h0,h2,h6,inlet_seven_of_six_zero A L H r values h6,
    inlet_nine_forced A L H r values,h10,h12,
    inlet_thirteen_of_twelve_one A L H r values h12,
    inlet_fifteen_forced A L H r values,h16⟩

theorem inlets_of_six (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (six : SixInlets L) : Inlets L := by
  exact inlets_of_sparse A L H r values (sparse_of_six A L H r values six)

theorem stencil_excluded_six (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (six : SixInlets L) : False := by
  exact stencil_excluded_sparse A L H r values (sparse_of_six A L H r values six)

theorem fields_excluded_six {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)
    (values : Values (fun i d => Fields.column E (t+i) (c-d)))
    (six : SixInlets (fun i d => Fields.inlet E (t+i) (c-d))) : False := by
  exact stencil_excluded_six _ _ _
    (EvenFourSixEighteenTurn.fields_rules E h t c ht hc heven ho) values six

theorem fields_normalized_excluded_six {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d))))
    (six : SixInlets
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))) : False := by
  exact stencil_excluded_six _ _ _
    (EvenFourSixEighteenTurn.fields_normalized_rules E h rotation t c ht hc heven ho)
    values six

#print axioms inlet_nine_forced
#print axioms inlet_fifteen_forced
#print axioms inlet_seven_of_six_zero
#print axioms inlet_thirteen_of_twelve_one
#print axioms sparse_of_six
#print axioms inlets_of_six
#print axioms stencil_excluded_six
#print axioms fields_excluded_six
#print axioms fields_normalized_excluded_six
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn
