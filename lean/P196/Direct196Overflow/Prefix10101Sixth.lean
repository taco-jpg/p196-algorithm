import P196.Direct196Overflow.Prefix10101SixthRows0
import P196.Direct196Overflow.Prefix10101SixthRows1
import P196.Direct196Overflow.Prefix10101SixthRows2
import P196.Direct196Overflow.Prefix10101SixthRows3
import P196.Direct196Overflow.Prefix10101SixthShort

namespace Direct196Overflow.Prefix10101Sixth
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open NormalizationBridge SevenColumnProjection SevenColumn.ShortBoundary

theorem rows_checked : tree.All (fun c r => rowOK tree 6 c r=true) :=
  ⟨⟨⟨⟨⟨leaf000_checked, branch000_checked, leaf001_checked⟩, branch002_checked, ⟨leaf002_checked, branch001_checked, leaf003_checked⟩⟩, branch006_checked, ⟨⟨leaf004_checked, branch003_checked, leaf005_checked⟩, branch005_checked, ⟨leaf006_checked, branch004_checked, leaf007_checked⟩⟩⟩, branch014_checked, ⟨⟨⟨leaf008_checked, branch007_checked, leaf009_checked⟩, branch009_checked, ⟨leaf010_checked, branch008_checked, leaf011_checked⟩⟩, branch013_checked, ⟨⟨leaf012_checked, branch010_checked, leaf013_checked⟩, branch012_checked, ⟨leaf014_checked, branch011_checked, leaf015_checked⟩⟩⟩⟩, branch030_checked, ⟨⟨⟨⟨leaf016_checked, branch015_checked, leaf017_checked⟩, branch017_checked, ⟨leaf018_checked, branch016_checked, leaf019_checked⟩⟩, branch021_checked, ⟨⟨leaf020_checked, branch018_checked, leaf021_checked⟩, branch020_checked, ⟨leaf022_checked, branch019_checked, leaf023_checked⟩⟩⟩, branch029_checked, ⟨⟨⟨leaf024_checked, branch022_checked, leaf025_checked⟩, branch024_checked, ⟨leaf026_checked, branch023_checked, leaf027_checked⟩⟩, branch028_checked, ⟨⟨leaf028_checked, branch025_checked, leaf029_checked⟩, branch027_checked, ⟨leaf030_checked, branch026_checked, leaf031_checked⟩⟩⟩⟩⟩

theorem rows_closed : RowsClosed 6 (R tree) :=
  rowsClosed_of_all (by decide) rows_checked

theorem targets_checked : ∀ c : Fin 2, R tree (target c)=some 27 := by
  decide +kernel

theorem certificate_checked : RowsClosed 6 (R tree) ∧ ShortClosed 6 (R tree) ∧
    ∀ c : Fin 2, R tree (target c)=some 27 :=
  ⟨rows_closed,short_closed,targets_checked⟩

/-- All actual admissible ancestries reaching either target have length≤27,
including those that cross from a shorter complete word into width6. -/
theorem iterated_prefix_ancestry (c : Fin 2) (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q)
    (hp : projectK 6 (iterPairs q L t).2 (iterPairs q L t).1=target c) :
    t≤27 := by
  have hr : R tree (projectK 6 (iterPairs q L t).2 (iterPairs q L t).1)=some 27 := by
    rw [hp]
    exact certificate_checked.2.2 c
  exact actual_iterPairs_rank_R (k:=6) (R:=R tree) (by decide)
    rows_closed short_closed q L ha t hr

/-- Exact ordinary ancestry with canonical target digits. The existing
projectK operation preserves all width assumptions, including short cases. -/
theorem ordinary_prefix_ancestry (n t : Nat) (d : Nat → Nat) (L : Nat)
    (c : Fin 2) (hn : 0<n) (hc : Canonical (orbit n t) d L)
    (hp : projectK 6 (columnSum d L) L=target c) :
    t≤27 := by
  obtain ⟨d0,L0,h0⟩ := canonical_exists n hn
  let q0 := columnSum d0 L0
  have ha : Admissible L0 q0 := canonical_admissible n d0 L0 h0
  obtain ⟨e,he,hrep⟩ :=
    iterPairs_representation n d0 q0 L0 t h0 (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique he hc
  rw [←hwidth] at hp
  have hcols : ∀ i,i<(iterPairs q0 L0 t).1 →
      columnSum e (iterPairs q0 L0 t).1 i =
      columnSum d (iterPairs q0 L0 t).1 i := by
    intro i hi
    unfold columnSum reflected
    rw [hdigits i hi,hdigits ((iterPairs q0 L0 t).1-1-i) (by omega)]
  have hproject :
      projectK 6 (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1=target c := by
    rw [←projectK_congr 6 (columnSum e (iterPairs q0 L0 t).1)
      (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1 hrep]
    rw [projectK_congr 6 (columnSum e (iterPairs q0 L0 t).1)
      (columnSum d (iterPairs q0 L0 t).1) (iterPairs q0 L0 t).1 hcols]
    exact hp
  exact iterated_prefix_ancestry c q0 L0 t ha hproject

/-- Neither target can precede a hypothetical actual196 palindrome.
The only permitted times are already covered by the accepted finite100 result. -/
theorem no_196_palindrome_after_prefix (t : Nat) (d : Nat → Nat) (L : Nat)
    (c : Fin 2) (hc : Canonical (orbit 196 t) d L)
    (hpal : Palindrome (orbit 196 (t+1))) :
    projectK 6 (columnSum d L) L≠target c := by
  intro hp
  have ht := ordinary_prefix_ancestry 196 t d L c (by decide) hc hp
  exact no_palindrome_through_100 (t+1) (by omega) hpal


#print axioms rows_checked
#print axioms rows_closed
#print axioms targets_checked
#print axioms certificate_checked
#print axioms iterated_prefix_ancestry
#print axioms ordinary_prefix_ancestry
#print axioms no_196_palindrome_after_prefix
end Direct196Overflow.Prefix10101Sixth
