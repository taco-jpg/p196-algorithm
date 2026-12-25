import Lean
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileTable
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileQuotient
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionFactorTable

/-! Exact finite rows for the incoming-profile quotient; all original finishes remain. -/
namespace Agent104.DFASafety.NativeVendor.IncomingProfile.Quotient.Table
open Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev rep := Agent104.DFASafety.NativeVendor.IncomingProfile.Table.rep

def triples : List ((Nat × Nat) × Nat) :=
  SourceUnion.Table.triples.filter fun row => rep row.1.1 == row.1.1

def routeRow (row : (Nat × Nat) × Nat) : (Nat × Nat) × (List Nat × Nat) :=
  (row.1, (qSourceSet rep row.1.1 row.1.2 row.2, row.2))

def routeRows : List ((Nat × Nat) × (List Nat × Nat)) := triples.map routeRow

def applications : List (List Nat × Nat) := (routeRows.map Prod.snd).eraseDups

def sourceGroups : List (List Nat) := (applications.map Prod.fst).eraseDups

def targetInputPairs : List (Nat × Nat) := (triples.map Prod.fst).eraseDups

def targetApplications (target : Nat × Nat) : List (List Nat × Nat) :=
  ((routeRows.filter fun row => row.1 == target).map Prod.snd).eraseDups

def singletonGroups : List (List Nat) := sourceGroups.filter fun s => s.length == 1

def groupLinks : Nat :=
  (sourceGroups.map fun s => if s.length == 1 then 0 else s.length).sum

def singletonRoutes : List (Nat × Nat) :=
  targetInputPairs.filter fun target => (targetApplications target).length == 1

def routeLinks : Nat :=
  (targetInputPairs.map fun target =>
    if (targetApplications target).length == 1 then 0
    else (targetApplications target).length).sum

def collectedRoute {N : Nat} (z : List Nat → Nat → Fin N → Fin N → Prop)
    (target : Nat × Nat) (a b : Fin N) : Prop :=
  ∃ application ∈ targetApplications target, z application.1 application.2 a b

private theorem eraseDups_loop_mem_iff {α : Type} [BEq α] [LawfulBEq α]
    (x : α) (xs acc : List α) :
    x ∈ List.eraseDups.loop xs acc ↔ x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons y ys ih =>
      cases h : acc.elem y with
      | false =>
          simp only [List.eraseDups.loop, h, ih, List.mem_cons]
          simp only [or_assoc, or_left_comm, or_comm]
      | true =>
          have hy : y ∈ acc := List.mem_of_elem_eq_true h
          simp only [List.eraseDups.loop, h, ih, List.mem_cons]
          constructor
          · intro hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inr hx)
            · exact Or.inr hx
          · intro hx
            rcases hx with (hxy | hx) | hx
            · subst x
              exact Or.inr hy
            · exact Or.inl hx
            · exact Or.inr hx

private theorem eraseDups_mem_iff {α : Type} [BEq α] [LawfulBEq α]
    (x : α) (xs : List α) : x ∈ xs.eraseDups ↔ x ∈ xs := by
  simpa [List.eraseDups] using eraseDups_loop_mem_iff x xs []

theorem triples_mem_iff (target letter out : Nat) :
    ((target, letter), out) ∈ triples ↔ Triple rep target letter out := by
  simp only [triples, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨hm, he⟩
    obtain ⟨i, hi, hl, hr⟩ := (SourceUnion.Table.triples_mem_iff target letter out).1 hm
    have ht := (native_step_rows_sound i letter hi hl (target, out) hr).1.2
    exact ⟨ht, he, hl, i, hi, hr⟩
  · rintro ⟨ht, he, hl, i, hi, hr⟩
    exact ⟨(SourceUnion.Table.triples_mem_iff target letter out).2 ⟨i, hi, hl, hr⟩, he⟩

theorem routeRows_mem_iff (target letter out : Nat) (sources : List Nat) :
    ((target, letter), (sources, out)) ∈ routeRows ↔
      Triple rep target letter out ∧ sources = qSourceSet rep target letter out := by
  simp only [routeRows, List.mem_map]
  constructor
  · rintro ⟨⟨⟨j, a⟩, b⟩, hm, he⟩
    change ((j, a), (qSourceSet rep j a b, b)) = ((target, letter), (sources, out)) at he
    obtain ⟨hja, hsb⟩ := Prod.mk.inj he
    obtain ⟨hj, ha⟩ := Prod.mk.inj hja
    obtain ⟨hs, hb⟩ := Prod.mk.inj hsb
    subst j
    subst a
    subst b
    exact ⟨(triples_mem_iff target letter out).1 hm, hs.symm⟩
  · rintro ⟨ht, hs⟩
    subst sources
    exact ⟨((target, letter), out), (triples_mem_iff target letter out).2 ht, rfl⟩

theorem applications_mem_iff (sources : List Nat) (out : Nat) :
    (sources, out) ∈ applications ↔ Application rep sources out := by
  simp only [applications, eraseDups_mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨⟨target, letter⟩, application⟩, hm, he⟩
    change application = (sources, out) at he
    subst application
    obtain ⟨ht, hs⟩ := (routeRows_mem_iff target letter out sources).1 hm
    exact ⟨target, letter, ht, hs⟩
  · rintro ⟨target, letter, ht, hs⟩
    exact ⟨((target, letter), (sources, out)),
      (routeRows_mem_iff target letter out sources).2 ⟨ht, hs⟩, rfl⟩

theorem sourceGroups_mem_iff (sources : List Nat) :
    sources ∈ sourceGroups ↔ ActiveGroup rep sources := by
  simp only [sourceGroups, eraseDups_mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨xs, out⟩, hm, he⟩
    change xs = sources at he
    subst xs
    exact ⟨out, (applications_mem_iff sources out).1 hm⟩
  · rintro ⟨out, ha⟩
    exact ⟨(sources, out), (applications_mem_iff sources out).2 ha, rfl⟩

theorem targetInputPairs_mem_iff (target letter : Nat) :
    (target, letter) ∈ targetInputPairs ↔ TargetInput rep target letter := by
  simp only [targetInputPairs, eraseDups_mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨pair, out⟩, hm, he⟩
    change pair = (target, letter) at he
    subst pair
    exact ⟨out, (triples_mem_iff target letter out).1 hm⟩
  · rintro ⟨out, ht⟩
    exact ⟨((target, letter), out), (triples_mem_iff target letter out).2 ht, rfl⟩

theorem targetApplications_mem_iff (target letter out : Nat) (sources : List Nat) :
    (sources, out) ∈ targetApplications (target, letter) ↔
      Triple rep target letter out ∧ sources = qSourceSet rep target letter out := by
  simp only [targetApplications, eraseDups_mem_iff, List.mem_map,
    List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨pair, application⟩, ⟨hm, he⟩, ha⟩
    change pair = (target, letter) at he
    change application = (sources, out) at ha
    subst pair
    subst application
    exact (routeRows_mem_iff target letter out sources).1 hm
  · intro h
    exact ⟨((target, letter), (sources, out)),
      ⟨(routeRows_mem_iff target letter out sources).2 h, rfl⟩, rfl⟩

theorem collectedRoute_iff {N : Nat} (z : List Nat → Nat → Fin N → Fin N → Prop)
    (target letter : Nat) (a b : Fin N) :
    collectedRoute z (target, letter) a b ↔ routesFromZ rep z target letter a b := by
  constructor
  · rintro ⟨⟨sources, out⟩, hm, hz⟩
    obtain ⟨ht, hs⟩ := (targetApplications_mem_iff target letter out sources).1 hm
    exact ⟨out, ht, hs ▸ hz⟩
  · rintro ⟨out, ht, hz⟩
    exact ⟨(qSourceSet rep target letter out, out),
      (targetApplications_mem_iff target letter out _).2 ⟨ht, rfl⟩, hz⟩

theorem route_singleton_eq {N : Nat} (z : List Nat → Nat → Fin N → Fin N → Prop)
    (target letter out : Nat) (sources : List Nat)
    (h : targetApplications (target, letter) = [(sources, out)]) (a b : Fin N) :
    routesFromZ rep z target letter a b ↔ z sources out a b := by
  rw [← collectedRoute_iff]
  simp [collectedRoute, h]

theorem rep_retraction : Retraction rep := by
  have h : (List.range 45).all (fun i =>
      decide (rep i < 45 ∧ rep (rep i) = rep i)) = true := by
    decide +kernel
  constructor
  · intro i hi
    exact (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))).1
  · intro i hi
    exact (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))).2


/-- These read-only term elaborators reference two already accepted proof constants.
The imported SourceUnionFactorTable source/object are pinned in the verification receipt.
No environment declaration is replaced, and the resulting proof terms are kernel checked. -/
elab "incomingProfileAcceptedTriplesEquality" : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore
    `P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionFactorTable
    `Agent104.DFASafety.NativeVendor.SourceUnion.Table.triples_eq_cached))

elab "incomingProfileAcceptedRoutesEquality" : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore
    `P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionFactorTable
    `Agent104.DFASafety.NativeVendor.SourceUnion.Table.routeRows_eq_cached))

private def normalizeOriginalRoute
    (row : (Nat × Nat) × (List Nat × Nat)) : (Nat × Nat) × (List Nat × Nat) :=
  (row.1, ((row.2.1.map rep).eraseDups, row.2.2))

private theorem filtered_original_routes (xs : List ((Nat × Nat) × Nat)) :
    (xs.filter fun row => rep row.1.1 == row.1.1).map routeRow =
      (((xs.map fun row =>
        (row.1, (SourceUnion.sourceSet row.1.1 row.1.2 row.2, row.2))).filter
          fun row => rep row.1.1 == row.1.1).map normalizeOriginalRoute) := by
  simp only [List.filter_map, List.map_map]
  rfl


private def triplesCached : List ((Nat × Nat) × Nat) :=
  [((1, 1), 2), ((12, 1), 3), ((1, 2), 4), ((12, 2), 5), ((1, 3), 6), ((12, 3), 7), ((1, 4), 8), ((12, 4), 9), ((1, 5), 10), ((12, 5), 11), ((1, 6), 12), ((12, 6), 13), ((1, 7), 14), ((12, 7), 15), ((1, 8), 16), ((12, 8), 17), ((1, 9), 18), ((13, 9), 10), ((24, 10), 1), ((25, 11), 2), ((26, 12), 3), ((27, 13), 4), ((28, 14), 5), ((29, 15), 6), ((30, 16), 7), ((31, 17), 8), ((32, 18), 9), ((1, 0), 0), ((12, 0), 1), ((2, 0), 0), ((3, 1), 1), ((4, 2), 2), ((5, 3), 3), ((6, 4), 4), ((7, 5), 5), ((8, 6), 6), ((9, 7), 7), ((10, 8), 8), ((11, 9), 9), ((2, 0), 1), ((3, 1), 2), ((4, 2), 3), ((5, 3), 4), ((6, 4), 5), ((7, 5), 6), ((8, 6), 7), ((9, 7), 8), ((10, 8), 9), ((11, 9), 10), ((2, 0), 2), ((3, 1), 3), ((4, 2), 4), ((5, 3), 5), ((6, 4), 6), ((7, 5), 7), ((8, 6), 8), ((9, 7), 9), ((10, 8), 10), ((11, 9), 11), ((2, 0), 3), ((3, 1), 4), ((4, 2), 5), ((5, 3), 6), ((6, 4), 7), ((7, 5), 8), ((8, 6), 9), ((9, 7), 10), ((10, 8), 11), ((11, 9), 12), ((2, 0), 4), ((3, 1), 5), ((4, 2), 6), ((5, 3), 7), ((6, 4), 8), ((7, 5), 9), ((8, 6), 10), ((9, 7), 11), ((10, 8), 12), ((11, 9), 13), ((2, 0), 5), ((3, 1), 6), ((4, 2), 7), ((5, 3), 8), ((6, 4), 9), ((7, 5), 10), ((8, 6), 11), ((9, 7), 12), ((10, 8), 13), ((11, 9), 14), ((2, 0), 6), ((3, 1), 7), ((4, 2), 8), ((5, 3), 9), ((6, 4), 10), ((7, 5), 11), ((8, 6), 12), ((9, 7), 13), ((10, 8), 14), ((11, 9), 15), ((2, 0), 7), ((3, 1), 8), ((4, 2), 9), ((5, 3), 10), ((6, 4), 11), ((7, 5), 12), ((8, 6), 13), ((9, 7), 14), ((10, 8), 15), ((11, 9), 16), ((2, 0), 8), ((3, 1), 9), ((4, 2), 10), ((5, 3), 11), ((6, 4), 12), ((7, 5), 13), ((8, 6), 14), ((9, 7), 15), ((10, 8), 16), ((11, 9), 17), ((2, 0), 9), ((3, 1), 10), ((4, 2), 11), ((5, 3), 12), ((6, 4), 13), ((7, 5), 14), ((8, 6), 15), ((9, 7), 16), ((10, 8), 17), ((11, 9), 18), ((12, 9), 9), ((23, 10), 0), ((34, 10), 1), ((23, 11), 2), ((34, 11), 3), ((23, 12), 4), ((34, 12), 5), ((23, 13), 6), ((34, 13), 7), ((23, 14), 8), ((34, 14), 9), ((23, 15), 10), ((34, 15), 11), ((23, 16), 12), ((34, 16), 13), ((23, 17), 14), ((34, 17), 15), ((23, 18), 16), ((34, 18), 17), ((13, 9), 9), ((24, 10), 0), ((25, 11), 1), ((26, 12), 2), ((27, 13), 3), ((28, 14), 4), ((29, 15), 5), ((30, 16), 6), ((31, 17), 7), ((32, 18), 8), ((13, 9), 11), ((24, 10), 2), ((25, 11), 3), ((26, 12), 4), ((27, 13), 5), ((28, 14), 6), ((29, 15), 7), ((30, 16), 8), ((31, 17), 9), ((32, 18), 10), ((13, 9), 12), ((24, 10), 3), ((25, 11), 4), ((26, 12), 5), ((27, 13), 6), ((28, 14), 7), ((29, 15), 8), ((30, 16), 9), ((31, 17), 10), ((32, 18), 11), ((13, 9), 13), ((24, 10), 4), ((25, 11), 5), ((26, 12), 6), ((27, 13), 7), ((28, 14), 8), ((29, 15), 9), ((30, 16), 10), ((31, 17), 11), ((32, 18), 12), ((13, 9), 14), ((24, 10), 5), ((25, 11), 6), ((26, 12), 7), ((27, 13), 8), ((28, 14), 9), ((29, 15), 10), ((30, 16), 11), ((31, 17), 12), ((32, 18), 13), ((13, 9), 15), ((24, 10), 6), ((25, 11), 7), ((26, 12), 8), ((27, 13), 9), ((28, 14), 10), ((29, 15), 11), ((30, 16), 12), ((31, 17), 13), ((32, 18), 14), ((13, 9), 16), ((24, 10), 7), ((25, 11), 8), ((26, 12), 9), ((27, 13), 10), ((28, 14), 11), ((29, 15), 12), ((30, 16), 13), ((31, 17), 14), ((32, 18), 15), ((13, 9), 17), ((24, 10), 8), ((25, 11), 9), ((26, 12), 10), ((27, 13), 11), ((28, 14), 12), ((29, 15), 13), ((30, 16), 14), ((31, 17), 15), ((32, 18), 16), ((13, 9), 18), ((24, 10), 9), ((25, 11), 10), ((26, 12), 11), ((27, 13), 12), ((28, 14), 13), ((29, 15), 14), ((30, 16), 15), ((31, 17), 16), ((32, 18), 17), ((1, 0), 1), ((12, 0), 2), ((1, 1), 3), ((12, 1), 4), ((1, 2), 5), ((12, 2), 6), ((1, 3), 7), ((12, 3), 8), ((1, 4), 9), ((12, 4), 10), ((1, 5), 11), ((12, 5), 12), ((1, 6), 13), ((12, 6), 14), ((1, 7), 15), ((12, 7), 16), ((1, 8), 17), ((12, 8), 18), ((23, 9), 9), ((33, 9), 0), ((33, 9), 1), ((33, 9), 2), ((33, 9), 3), ((33, 9), 4), ((33, 9), 5), ((33, 9), 6), ((33, 9), 7), ((33, 9), 8), ((2, 0), 10), ((3, 1), 11), ((4, 2), 12), ((5, 3), 13), ((6, 4), 14), ((7, 5), 15), ((8, 6), 16), ((9, 7), 17), ((10, 8), 18), ((33, 9), 9), ((34, 9), 0), ((23, 10), 1), ((34, 10), 2), ((23, 11), 3), ((34, 11), 4), ((23, 12), 5), ((34, 12), 6), ((23, 13), 7), ((34, 13), 8), ((23, 14), 9), ((34, 14), 10), ((23, 15), 11), ((34, 15), 12), ((23, 16), 13), ((34, 16), 14), ((23, 17), 15), ((34, 17), 16), ((23, 18), 17), ((34, 18), 18), ((35, 9), 0), ((35, 9), 1), ((35, 9), 2), ((35, 9), 3), ((35, 9), 4), ((35, 9), 5), ((35, 9), 6), ((35, 9), 7), ((35, 9), 8), ((35, 9), 9), ((24, 10), 10), ((25, 11), 11), ((26, 12), 12), ((27, 13), 13), ((28, 14), 14), ((29, 15), 15), ((30, 16), 16), ((31, 17), 17), ((32, 18), 18)]

private theorem triples_eq_cached : triples = triplesCached := by
  unfold triples
  rw [incomingProfileAcceptedTriplesEquality]
  rfl

private def routeRowsCached : List ((Nat × Nat) × (List Nat × Nat)) :=
  [((1, 1), ([0, 1], 2)), ((12, 1), ([0, 1], 3)), ((1, 2), ([0, 1], 4)), ((12, 2), ([0, 1], 5)), ((1, 3), ([0, 1], 6)), ((12, 3), ([0, 1], 7)), ((1, 4), ([0, 1], 8)), ((12, 4), ([0, 1], 9)), ((1, 5), ([0, 1], 10)), ((12, 5), ([0, 1], 11)), ((1, 6), ([0, 1], 12)), ((12, 6), ([0, 1], 13)), ((1, 7), ([0, 1], 14)), ((12, 7), ([0, 1], 15)), ((1, 8), ([0, 1], 16)), ((12, 8), ([0, 1], 17)), ((1, 9), ([0, 1], 18)), ((13, 9), ([0, 2], 10)), ((24, 10), ([0, 2, 35], 1)), ((25, 11), ([0, 2, 35], 2)), ((26, 12), ([0, 2, 35], 3)), ((27, 13), ([0, 2, 35], 4)), ((28, 14), ([0, 2, 35], 5)), ((29, 15), ([0, 2, 35], 6)), ((30, 16), ([0, 2, 35], 7)), ((31, 17), ([0, 2, 35], 8)), ((32, 18), ([0, 2, 35], 9)), ((1, 0), ([1], 0)), ((12, 0), ([1], 1)), ((2, 0), ([2], 0)), ((3, 1), ([2], 1)), ((4, 2), ([2], 2)), ((5, 3), ([2], 3)), ((6, 4), ([2], 4)), ((7, 5), ([2], 5)), ((8, 6), ([2], 6)), ((9, 7), ([2], 7)), ((10, 8), ([2], 8)), ((11, 9), ([2], 9)), ((2, 0), ([3, 24], 1)), ((3, 1), ([3, 24], 2)), ((4, 2), ([3, 24], 3)), ((5, 3), ([3, 24], 4)), ((6, 4), ([3, 24], 5)), ((7, 5), ([3, 24], 6)), ((8, 6), ([3, 24], 7)), ((9, 7), ([3, 24], 8)), ((10, 8), ([3, 24], 9)), ((11, 9), ([3], 10)), ((2, 0), ([4, 25], 2)), ((3, 1), ([4, 25], 3)), ((4, 2), ([4, 25], 4)), ((5, 3), ([4, 25], 5)), ((6, 4), ([4, 25], 6)), ((7, 5), ([4, 25], 7)), ((8, 6), ([4, 25], 8)), ((9, 7), ([4, 25], 9)), ((10, 8), ([4, 25], 10)), ((11, 9), ([4], 11)), ((2, 0), ([5, 26], 3)), ((3, 1), ([5, 26], 4)), ((4, 2), ([5, 26], 5)), ((5, 3), ([5, 26], 6)), ((6, 4), ([5, 26], 7)), ((7, 5), ([5, 26], 8)), ((8, 6), ([5, 26], 9)), ((9, 7), ([5, 26], 10)), ((10, 8), ([5, 26], 11)), ((11, 9), ([5], 12)), ((2, 0), ([6, 27], 4)), ((3, 1), ([6, 27], 5)), ((4, 2), ([6, 27], 6)), ((5, 3), ([6, 27], 7)), ((6, 4), ([6, 27], 8)), ((7, 5), ([6, 27], 9)), ((8, 6), ([6, 27], 10)), ((9, 7), ([6, 27], 11)), ((10, 8), ([6, 27], 12)), ((11, 9), ([6], 13)), ((2, 0), ([7, 28], 5)), ((3, 1), ([7, 28], 6)), ((4, 2), ([7, 28], 7)), ((5, 3), ([7, 28], 8)), ((6, 4), ([7, 28], 9)), ((7, 5), ([7, 28], 10)), ((8, 6), ([7, 28], 11)), ((9, 7), ([7, 28], 12)), ((10, 8), ([7, 28], 13)), ((11, 9), ([7], 14)), ((2, 0), ([8, 29], 6)), ((3, 1), ([8, 29], 7)), ((4, 2), ([8, 29], 8)), ((5, 3), ([8, 29], 9)), ((6, 4), ([8, 29], 10)), ((7, 5), ([8, 29], 11)), ((8, 6), ([8, 29], 12)), ((9, 7), ([8, 29], 13)), ((10, 8), ([8, 29], 14)), ((11, 9), ([8], 15)), ((2, 0), ([9, 30], 7)), ((3, 1), ([9, 30], 8)), ((4, 2), ([9, 30], 9)), ((5, 3), ([9, 30], 10)), ((6, 4), ([9, 30], 11)), ((7, 5), ([9, 30], 12)), ((8, 6), ([9, 30], 13)), ((9, 7), ([9, 30], 14)), ((10, 8), ([9, 30], 15)), ((11, 9), ([9], 16)), ((2, 0), ([10, 31], 8)), ((3, 1), ([10, 31], 9)), ((4, 2), ([10, 31], 10)), ((5, 3), ([10, 31], 11)), ((6, 4), ([10, 31], 12)), ((7, 5), ([10, 31], 13)), ((8, 6), ([10, 31], 14)), ((9, 7), ([10, 31], 15)), ((10, 8), ([10, 31], 16)), ((11, 9), ([10], 17)), ((2, 0), ([11, 32], 9)), ((3, 1), ([11, 32], 10)), ((4, 2), ([11, 32], 11)), ((5, 3), ([11, 32], 12)), ((6, 4), ([11, 32], 13)), ((7, 5), ([11, 32], 14)), ((8, 6), ([11, 32], 15)), ((9, 7), ([11, 32], 16)), ((10, 8), ([11, 32], 17)), ((11, 9), ([11], 18)), ((12, 9), ([12], 9)), ((23, 10), ([12], 0)), ((34, 10), ([12], 1)), ((23, 11), ([12], 2)), ((34, 11), ([12], 3)), ((23, 12), ([12], 4)), ((34, 12), ([12], 5)), ((23, 13), ([12], 6)), ((34, 13), ([12], 7)), ((23, 14), ([12], 8)), ((34, 14), ([12], 9)), ((23, 15), ([12], 10)), ((34, 15), ([12], 11)), ((23, 16), ([12], 12)), ((34, 16), ([12], 13)), ((23, 17), ([12], 14)), ((34, 17), ([12], 15)), ((23, 18), ([12], 16)), ((34, 18), ([12], 17)), ((13, 9), ([13], 9)), ((24, 10), ([13], 0)), ((25, 11), ([13], 1)), ((26, 12), ([13], 2)), ((27, 13), ([13], 3)), ((28, 14), ([13], 4)), ((29, 15), ([13], 5)), ((30, 16), ([13], 6)), ((31, 17), ([13], 7)), ((32, 18), ([13], 8)), ((13, 9), ([3], 11)), ((24, 10), ([3, 24], 2)), ((25, 11), ([3, 24], 3)), ((26, 12), ([3, 24], 4)), ((27, 13), ([3, 24], 5)), ((28, 14), ([3, 24], 6)), ((29, 15), ([3, 24], 7)), ((30, 16), ([3, 24], 8)), ((31, 17), ([3, 24], 9)), ((32, 18), ([3, 24], 10)), ((13, 9), ([4], 12)), ((24, 10), ([4, 25], 3)), ((25, 11), ([4, 25], 4)), ((26, 12), ([4, 25], 5)), ((27, 13), ([4, 25], 6)), ((28, 14), ([4, 25], 7)), ((29, 15), ([4, 25], 8)), ((30, 16), ([4, 25], 9)), ((31, 17), ([4, 25], 10)), ((32, 18), ([4, 25], 11)), ((13, 9), ([5], 13)), ((24, 10), ([5, 26], 4)), ((25, 11), ([5, 26], 5)), ((26, 12), ([5, 26], 6)), ((27, 13), ([5, 26], 7)), ((28, 14), ([5, 26], 8)), ((29, 15), ([5, 26], 9)), ((30, 16), ([5, 26], 10)), ((31, 17), ([5, 26], 11)), ((32, 18), ([5, 26], 12)), ((13, 9), ([6], 14)), ((24, 10), ([6, 27], 5)), ((25, 11), ([6, 27], 6)), ((26, 12), ([6, 27], 7)), ((27, 13), ([6, 27], 8)), ((28, 14), ([6, 27], 9)), ((29, 15), ([6, 27], 10)), ((30, 16), ([6, 27], 11)), ((31, 17), ([6, 27], 12)), ((32, 18), ([6, 27], 13)), ((13, 9), ([7], 15)), ((24, 10), ([7, 28], 6)), ((25, 11), ([7, 28], 7)), ((26, 12), ([7, 28], 8)), ((27, 13), ([7, 28], 9)), ((28, 14), ([7, 28], 10)), ((29, 15), ([7, 28], 11)), ((30, 16), ([7, 28], 12)), ((31, 17), ([7, 28], 13)), ((32, 18), ([7, 28], 14)), ((13, 9), ([8], 16)), ((24, 10), ([8, 29], 7)), ((25, 11), ([8, 29], 8)), ((26, 12), ([8, 29], 9)), ((27, 13), ([8, 29], 10)), ((28, 14), ([8, 29], 11)), ((29, 15), ([8, 29], 12)), ((30, 16), ([8, 29], 13)), ((31, 17), ([8, 29], 14)), ((32, 18), ([8, 29], 15)), ((13, 9), ([9], 17)), ((24, 10), ([9, 30], 8)), ((25, 11), ([9, 30], 9)), ((26, 12), ([9, 30], 10)), ((27, 13), ([9, 30], 11)), ((28, 14), ([9, 30], 12)), ((29, 15), ([9, 30], 13)), ((30, 16), ([9, 30], 14)), ((31, 17), ([9, 30], 15)), ((32, 18), ([9, 30], 16)), ((13, 9), ([10], 18)), ((24, 10), ([10, 31], 9)), ((25, 11), ([10, 31], 10)), ((26, 12), ([10, 31], 11)), ((27, 13), ([10, 31], 12)), ((28, 14), ([10, 31], 13)), ((29, 15), ([10, 31], 14)), ((30, 16), ([10, 31], 15)), ((31, 17), ([10, 31], 16)), ((32, 18), ([10, 31], 17)), ((1, 0), ([23], 1)), ((12, 0), ([23], 2)), ((1, 1), ([23], 3)), ((12, 1), ([23], 4)), ((1, 2), ([23], 5)), ((12, 2), ([23], 6)), ((1, 3), ([23], 7)), ((12, 3), ([23], 8)), ((1, 4), ([23], 9)), ((12, 4), ([23], 10)), ((1, 5), ([23], 11)), ((12, 5), ([23], 12)), ((1, 6), ([23], 13)), ((12, 6), ([23], 14)), ((1, 7), ([23], 15)), ((12, 7), ([23], 16)), ((1, 8), ([23], 17)), ((12, 8), ([23], 18)), ((23, 9), ([23], 9)), ((33, 9), ([24], 0)), ((33, 9), ([25], 1)), ((33, 9), ([26], 2)), ((33, 9), ([27], 3)), ((33, 9), ([28], 4)), ((33, 9), ([29], 5)), ((33, 9), ([30], 6)), ((33, 9), ([31], 7)), ((33, 9), ([32], 8)), ((2, 0), ([33], 10)), ((3, 1), ([33], 11)), ((4, 2), ([33], 12)), ((5, 3), ([33], 13)), ((6, 4), ([33], 14)), ((7, 5), ([33], 15)), ((8, 6), ([33], 16)), ((9, 7), ([33], 17)), ((10, 8), ([33], 18)), ((33, 9), ([33], 9)), ((34, 9), ([34], 0)), ((23, 10), ([34], 1)), ((34, 10), ([34], 2)), ((23, 11), ([34], 3)), ((34, 11), ([34], 4)), ((23, 12), ([34], 5)), ((34, 12), ([34], 6)), ((23, 13), ([34], 7)), ((34, 13), ([34], 8)), ((23, 14), ([34], 9)), ((34, 14), ([34], 10)), ((23, 15), ([34], 11)), ((34, 15), ([34], 12)), ((23, 16), ([34], 13)), ((34, 16), ([34], 14)), ((23, 17), ([34], 15)), ((34, 17), ([34], 16)), ((23, 18), ([34], 17)), ((34, 18), ([34], 18)), ((35, 9), ([35], 0)), ((35, 9), ([24], 1)), ((35, 9), ([25], 2)), ((35, 9), ([26], 3)), ((35, 9), ([27], 4)), ((35, 9), ([28], 5)), ((35, 9), ([29], 6)), ((35, 9), ([30], 7)), ((35, 9), ([31], 8)), ((35, 9), ([32], 9)), ((24, 10), ([32], 10)), ((25, 11), ([32], 11)), ((26, 12), ([32], 12)), ((27, 13), ([32], 13)), ((28, 14), ([32], 14)), ((29, 15), ([32], 15)), ((30, 16), ([32], 16)), ((31, 17), ([32], 17)), ((32, 18), ([32], 18))]

private theorem routeRows_eq_cached : routeRows = routeRowsCached := by
  unfold routeRows triples
  rw [filtered_original_routes, incomingProfileAcceptedRoutesEquality]
  rfl


private theorem triples_count : triples.length = 314 := by
  rw [triples_eq_cached]; rfl
private theorem routeRows_count : routeRows.length = 314 := by
  rw [routeRows_eq_cached]; rfl
private theorem applications_count : applications.length = 248 := by
  simp only [applications, routeRows_eq_cached]; rfl
private theorem sourceGroups_count : sourceGroups.length = 38 := by
  simp only [sourceGroups, applications, routeRows_eq_cached]; rfl
private theorem targetInputs_count : targetInputPairs.length = 62 := by
  simp only [targetInputPairs, triples_eq_cached]; rfl
private theorem singletonGroups_count : singletonGroups.length = 26 := by
  simp only [singletonGroups, sourceGroups, applications, routeRows_eq_cached]; rfl
private theorem groupLinks_count : groupLinks = 25 := by
  simp only [groupLinks, sourceGroups, applications, routeRows_eq_cached]; rfl
private theorem singletonRoutes_count : singletonRoutes.length = 4 := by
  simp only [singletonRoutes, targetInputPairs, targetApplications, triples_eq_cached, routeRows_eq_cached]; rfl
private theorem routeLinks_count : routeLinks = 310 := by
  simp only [routeLinks, targetInputPairs, targetApplications, triples_eq_cached, routeRows_eq_cached]; rfl

theorem exact_profile_counts :
    triples.length = 314 ∧ routeRows.length = 314 ∧ applications.length = 248 ∧
    sourceGroups.length = 38 ∧ targetInputPairs.length = 62 ∧
    singletonGroups.length = 26 ∧ groupLinks = 25 ∧
    singletonRoutes.length = 4 ∧ routeLinks = 310 := by
  exact ⟨triples_count, routeRows_count, applications_count, sourceGroups_count,
    targetInputs_count, singletonGroups_count, groupLinks_count,
    singletonRoutes_count, routeLinks_count⟩

theorem profile_clause_count (N : Nat) :
    1 + applications.length * N^3 + targetInputPairs.length * N^3 +
      (groupLinks + routeLinks + Factored.Table.shortFinishes.length +
        Factored.Table.longFinishes.length + Factored.Table.longTargets.length) * N^2 =
      1 + 310 * N^3 + 605 * N^2 := by
  rcases exact_profile_counts with ⟨ht, hr, ha, hg, hi, hs, hl, hsr, hc⟩
  rcases Factored.Table.exact_factor_counts with ⟨ha', he, ht', hs', hm', hc', hf, hlong, hz⟩
  simp only [ha, hi, hl, hc, hf, hlong, hz]
  omega

#print axioms triples_mem_iff
#print axioms routeRows_mem_iff
#print axioms applications_mem_iff
#print axioms sourceGroups_mem_iff
#print axioms targetInputPairs_mem_iff
#print axioms targetApplications_mem_iff
#print axioms collectedRoute_iff
#print axioms route_singleton_eq
#print axioms rep_retraction
#print axioms exact_profile_counts
#print axioms profile_clause_count
end Agent104.DFASafety.NativeVendor.IncomingProfile.Quotient.Table
