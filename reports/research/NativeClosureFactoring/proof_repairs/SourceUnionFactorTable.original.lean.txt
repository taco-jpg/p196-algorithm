import P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionNativeClosure
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeClosureFactorTable

/-! Exact source-set sharing and the two justified singleton eliminations. -/
namespace Agent104.DFASafety.NativeVendor.SourceUnion.Table
open Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def triples : List ((Nat × Nat) × Nat) :=
  (Factored.Table.edgeRows.map fun row => ((row.2.1, row.1.2), row.2.2)).eraseDups

def applications : List (List Nat × Nat) :=
  (triples.map fun row => (sourceSet row.1.1 row.1.2 row.2, row.2)).eraseDups

def sourceGroups : List (List Nat) :=
  (applications.map Prod.fst).eraseDups

def singletonGroups : List (List Nat) :=
  sourceGroups.filter fun sources => sources.length == 1

def multipleGroups : List (List Nat) :=
  sourceGroups.filter fun sources => sources.length != 1

def groupLinks : Nat :=
  (sourceGroups.map fun sources =>
    if sources.length == 1 then 0 else sources.length).sum

def targetApplications (target : Nat × Nat) : List (List Nat × Nat) :=
  ((triples.filter fun row => row.1 == target).map fun row =>
    (sourceSet row.1.1 row.1.2 row.2, row.2)).eraseDups

def singletonRoutes : List (Nat × Nat) :=
  Factored.Table.targetInputPairs.filter fun target =>
    (targetApplications target).length == 1

def routeLinks : Nat :=
  (Factored.Table.targetInputPairs.map fun target =>
    if (targetApplications target).length == 1 then 0
    else (targetApplications target).length).sum

def collectedRoute {N : Nat}
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (target : Nat × Nat) (a p' : Fin N) : Prop :=
  ∃ application ∈ targetApplications target,
    z application.1 application.2 a p'

theorem triples_mem_iff (target letter out : Nat) :
    ((target, letter), out) ∈ triples ↔
      ∃ i, i < 45 ∧ letter < 19 ∧ (target, out) ∈ stepRows i letter := by
  simp [triples, Factored.Table.edgeRows, Prod.exists, and_assoc]

theorem applications_mem_iff (sources : List Nat) (out : Nat) :
    (sources, out) ∈ applications ↔ Application sources out := by
  constructor
  · intro h
    simp only [applications, List.mem_eraseDups, List.mem_map] at h
    rcases h with ⟨⟨⟨target, letter⟩, output⟩, hm, he⟩
    have ho : output = out := congrArg Prod.snd he
    subst output
    have hs : sourceSet target letter out = sources := congrArg Prod.fst he
    obtain ⟨i, hi, ha, hr⟩ := (triples_mem_iff target letter out).1 hm
    exact ⟨i, hi, letter, ha, target, hr, hs.symm⟩
  · rintro ⟨i, hi, letter, ha, target, hr, hs⟩
    simp only [applications, List.mem_eraseDups, List.mem_map]
    refine ⟨((target, letter), out), ?_, ?_⟩
    · exact (triples_mem_iff target letter out).2 ⟨i, hi, ha, hr⟩
    · exact Prod.ext hs.symm rfl

theorem sourceGroups_mem_iff (sources : List Nat) :
    sources ∈ sourceGroups ↔ ActiveGroup sources := by
  simp [sourceGroups, Prod.exists, applications_mem_iff, ActiveGroup]

theorem targetApplications_mem_iff (sources : List Nat) (out target letter : Nat) :
    (sources, out) ∈ targetApplications (target, letter) ↔
      ((target, letter), out) ∈ triples ∧ sources = sourceSet target letter out := by
  simp [targetApplications, Prod.exists, and_assoc, eq_comm]

theorem collectedRoute_iff {N : Nat}
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (target letter : Nat) (a p' : Fin N) :
    collectedRoute z (target, letter) a p' ↔ routesFromZ z target letter a p' := by
  constructor
  · rintro ⟨⟨sources, out⟩, hm, hz⟩
    obtain ⟨ht, hs⟩ := (targetApplications_mem_iff sources out target letter).1 hm
    refine ⟨out, (triples_mem_iff target letter out).1 ht, ?_⟩
    simpa only [hs] using hz
  · rintro ⟨out, hrow, hz⟩
    refine ⟨(sourceSet target letter out, out), ?_, hz⟩
    exact (targetApplications_mem_iff _ out target letter).2
      ⟨(triples_mem_iff target letter out).2 hrow, rfl⟩

theorem group_singleton_eq {N : Nat}
    (rc : Nat → Fin N → Fin N → Prop)
    (sources : List Nat) (i : Nat) (a b : Fin N) (h : sources = [i]) :
    groupFromRc rc sources a b ↔ rc i a b := by
  simp [groupFromRc, h]

theorem route_singleton_eq {N : Nat}
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (target : Nat × Nat) (application : List Nat × Nat) (a p' : Fin N)
    (h : targetApplications target = [application]) :
    collectedRoute z target a p' ↔ z application.1 application.2 a p' := by
  simp [collectedRoute, h]

theorem exact_source_union_counts :
    triples.length = 512 ∧ applications.length = 312 ∧
    sourceGroups.length = 63 ∧ singletonGroups.length = 43 ∧
    multipleGroups.length = 20 ∧ groupLinks = 41 ∧
    singletonRoutes.length = 4 ∧ routeLinks = 508 := by
  decide +kernel

theorem source_union_clause_count (N : Nat) :
    1 + applications.length * N^3 + Factored.Table.targetInputPairs.length * N^3 +
      (groupLinks + routeLinks + Factored.Table.shortFinishes.length +
        Factored.Table.longFinishes.length + Factored.Table.longTargets.length) * N^2 =
      1 + 392 * N^3 + 819 * N^2 := by
  rcases exact_source_union_counts with ⟨ht, ha, hg, hs, hm, hl, hr, hc⟩
  rcases Factored.Table.exact_output_factor_counts with ⟨ho, hi, hs', hm', hc'⟩
  rcases Factored.Table.exact_factor_counts with ⟨ha', he, ht', hs'', hm'', hc'', hf, hlong, hz⟩
  simp only [ha, hi, hl, hc, hf, hlong, hz]
  omega

#print axioms triples_mem_iff
#print axioms applications_mem_iff
#print axioms sourceGroups_mem_iff
#print axioms targetApplications_mem_iff
#print axioms collectedRoute_iff
#print axioms group_singleton_eq
#print axioms route_singleton_eq
#print axioms exact_source_union_counts
#print axioms source_union_clause_count
end Agent104.DFASafety.NativeVendor.SourceUnion.Table
