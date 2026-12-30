import P196.Direct196Overflow.Prefix101001SeventhRows0
import P196.Direct196Overflow.Prefix101001SeventhRows1
import P196.Direct196Overflow.Prefix101001SeventhRows2
import P196.Direct196Overflow.Prefix101001SeventhRows3
import P196.Direct196Overflow.Prefix101001SeventhRows4
import P196.Direct196Overflow.Prefix101001SeventhRows5
import P196.Direct196Overflow.Prefix101001SeventhRows6
import P196.Direct196Overflow.Prefix101001SeventhRows7
import P196.Direct196Overflow.Prefix101001SeventhRows8
import P196.Direct196Overflow.Prefix101001SeventhRows9
import P196.Direct196Overflow.Prefix101001SeventhRows10
import P196.Direct196Overflow.Prefix101001SeventhRows11
import P196.Direct196Overflow.Prefix101001SeventhRows12
import P196.Direct196Overflow.Prefix101001SeventhRows13
import P196.Direct196Overflow.Prefix101001SeventhRows14
import P196.Direct196Overflow.Prefix101001SeventhRows15
import P196.Direct196Overflow.Prefix101001SeventhShort

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open NormalizationBridge SevenColumnProjection SevenColumn.ShortBoundary

theorem rows_checked : tree.All (fun c r => rowOK tree 7 c r=true) :=
  ⟨⟨⟨⟨⟨⟨⟨leaf000_checked, branch000_checked, leaf001_checked⟩, branch002_checked, ⟨leaf002_checked, branch001_checked, leaf003_checked⟩⟩, branch006_checked, ⟨⟨leaf004_checked, branch003_checked, leaf005_checked⟩, branch005_checked, ⟨leaf006_checked, branch004_checked, leaf007_checked⟩⟩⟩, branch014_checked, ⟨⟨⟨leaf008_checked, branch007_checked, leaf009_checked⟩, branch009_checked, ⟨leaf010_checked, branch008_checked, leaf011_checked⟩⟩, branch013_checked, ⟨⟨leaf012_checked, branch010_checked, leaf013_checked⟩, branch012_checked, ⟨leaf014_checked, branch011_checked, leaf015_checked⟩⟩⟩⟩, branch030_checked, ⟨⟨⟨⟨leaf016_checked, branch015_checked, leaf017_checked⟩, branch017_checked, ⟨leaf018_checked, branch016_checked, leaf019_checked⟩⟩, branch021_checked, ⟨⟨leaf020_checked, branch018_checked, leaf021_checked⟩, branch020_checked, ⟨leaf022_checked, branch019_checked, leaf023_checked⟩⟩⟩, branch029_checked, ⟨⟨⟨leaf024_checked, branch022_checked, leaf025_checked⟩, branch024_checked, ⟨leaf026_checked, branch023_checked, leaf027_checked⟩⟩, branch028_checked, ⟨⟨leaf028_checked, branch025_checked, leaf029_checked⟩, branch027_checked, ⟨leaf030_checked, branch026_checked, leaf031_checked⟩⟩⟩⟩⟩, branch062_checked, ⟨⟨⟨⟨⟨leaf032_checked, branch031_checked, leaf033_checked⟩, branch033_checked, ⟨leaf034_checked, branch032_checked, leaf035_checked⟩⟩, branch037_checked, ⟨⟨leaf036_checked, branch034_checked, leaf037_checked⟩, branch036_checked, ⟨leaf038_checked, branch035_checked, leaf039_checked⟩⟩⟩, branch045_checked, ⟨⟨⟨leaf040_checked, branch038_checked, leaf041_checked⟩, branch040_checked, ⟨leaf042_checked, branch039_checked, leaf043_checked⟩⟩, branch044_checked, ⟨⟨leaf044_checked, branch041_checked, leaf045_checked⟩, branch043_checked, ⟨leaf046_checked, branch042_checked, leaf047_checked⟩⟩⟩⟩, branch061_checked, ⟨⟨⟨⟨leaf048_checked, branch046_checked, leaf049_checked⟩, branch048_checked, ⟨leaf050_checked, branch047_checked, leaf051_checked⟩⟩, branch052_checked, ⟨⟨leaf052_checked, branch049_checked, leaf053_checked⟩, branch051_checked, ⟨leaf054_checked, branch050_checked, leaf055_checked⟩⟩⟩, branch060_checked, ⟨⟨⟨leaf056_checked, branch053_checked, leaf057_checked⟩, branch055_checked, ⟨leaf058_checked, branch054_checked, leaf059_checked⟩⟩, branch059_checked, ⟨⟨leaf060_checked, branch056_checked, leaf061_checked⟩, branch058_checked, ⟨leaf062_checked, branch057_checked, leaf063_checked⟩⟩⟩⟩⟩⟩, branch126_checked, ⟨⟨⟨⟨⟨⟨leaf064_checked, branch063_checked, leaf065_checked⟩, branch065_checked, ⟨leaf066_checked, branch064_checked, leaf067_checked⟩⟩, branch069_checked, ⟨⟨leaf068_checked, branch066_checked, leaf069_checked⟩, branch068_checked, ⟨leaf070_checked, branch067_checked, leaf071_checked⟩⟩⟩, branch077_checked, ⟨⟨⟨leaf072_checked, branch070_checked, leaf073_checked⟩, branch072_checked, ⟨leaf074_checked, branch071_checked, leaf075_checked⟩⟩, branch076_checked, ⟨⟨leaf076_checked, branch073_checked, leaf077_checked⟩, branch075_checked, ⟨leaf078_checked, branch074_checked, leaf079_checked⟩⟩⟩⟩, branch093_checked, ⟨⟨⟨⟨leaf080_checked, branch078_checked, leaf081_checked⟩, branch080_checked, ⟨leaf082_checked, branch079_checked, leaf083_checked⟩⟩, branch084_checked, ⟨⟨leaf084_checked, branch081_checked, leaf085_checked⟩, branch083_checked, ⟨leaf086_checked, branch082_checked, leaf087_checked⟩⟩⟩, branch092_checked, ⟨⟨⟨leaf088_checked, branch085_checked, leaf089_checked⟩, branch087_checked, ⟨leaf090_checked, branch086_checked, leaf091_checked⟩⟩, branch091_checked, ⟨⟨leaf092_checked, branch088_checked, leaf093_checked⟩, branch090_checked, ⟨leaf094_checked, branch089_checked, leaf095_checked⟩⟩⟩⟩⟩, branch125_checked, ⟨⟨⟨⟨⟨leaf096_checked, branch094_checked, leaf097_checked⟩, branch096_checked, ⟨leaf098_checked, branch095_checked, leaf099_checked⟩⟩, branch100_checked, ⟨⟨leaf100_checked, branch097_checked, leaf101_checked⟩, branch099_checked, ⟨leaf102_checked, branch098_checked, leaf103_checked⟩⟩⟩, branch108_checked, ⟨⟨⟨leaf104_checked, branch101_checked, leaf105_checked⟩, branch103_checked, ⟨leaf106_checked, branch102_checked, leaf107_checked⟩⟩, branch107_checked, ⟨⟨leaf108_checked, branch104_checked, leaf109_checked⟩, branch106_checked, ⟨leaf110_checked, branch105_checked, leaf111_checked⟩⟩⟩⟩, branch124_checked, ⟨⟨⟨⟨leaf112_checked, branch109_checked, leaf113_checked⟩, branch111_checked, ⟨leaf114_checked, branch110_checked, leaf115_checked⟩⟩, branch115_checked, ⟨⟨leaf116_checked, branch112_checked, leaf117_checked⟩, branch114_checked, ⟨leaf118_checked, branch113_checked, leaf119_checked⟩⟩⟩, branch123_checked, ⟨⟨⟨leaf120_checked, branch116_checked, leaf121_checked⟩, branch118_checked, ⟨leaf122_checked, branch117_checked, leaf123_checked⟩⟩, branch122_checked, ⟨⟨leaf124_checked, branch119_checked, leaf125_checked⟩, branch121_checked, ⟨leaf126_checked, branch120_checked, leaf127_checked⟩⟩⟩⟩⟩⟩⟩

theorem rows_closed : RowsClosed 7 (R tree) :=
  rowsClosed_of_all (by decide) rows_checked

theorem targets_checked : ∀ c : Fin 3, R tree (target c)=some 27 := by
  decide +kernel

theorem certificate_checked : RowsClosed 7 (R tree) ∧ ShortClosed 7 (R tree) ∧
    ∀ c : Fin 3, R tree (target c)=some 27 :=
  ⟨rows_closed,short_closed,targets_checked⟩

/-- All actual admissible ancestries reaching any of the three targets have length≤27,
including those that cross from a shorter complete word into width7. -/
theorem iterated_prefix_ancestry (c : Fin 3) (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q)
    (hp : projectK 7 (iterPairs q L t).2 (iterPairs q L t).1=target c) :
    t≤27 := by
  have hr : R tree (projectK 7 (iterPairs q L t).2 (iterPairs q L t).1)=some 27 := by
    rw [hp]
    exact certificate_checked.2.2 c
  exact actual_iterPairs_rank_R (k:=7) (R:=R tree) (by decide)
    rows_closed short_closed q L ha t hr

/-- Exact ordinary ancestry with canonical target digits. The existing
projectK operation preserves all width assumptions, including short cases. -/
theorem ordinary_prefix_ancestry (n t : Nat) (d : Nat → Nat) (L : Nat)
    (c : Fin 3) (hn : 0<n) (hc : Canonical (orbit n t) d L)
    (hp : projectK 7 (columnSum d L) L=target c) :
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
      projectK 7 (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1=target c := by
    rw [←projectK_congr 7 (columnSum e (iterPairs q0 L0 t).1)
      (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1 hrep]
    rw [projectK_congr 7 (columnSum e (iterPairs q0 L0 t).1)
      (columnSum d (iterPairs q0 L0 t).1) (iterPairs q0 L0 t).1 hcols]
    exact hp
  exact iterated_prefix_ancestry c q0 L0 t ha hproject

/-- Nany of the three targets can precede a hypothetical actual196 palindrome.
The only permitted times are already covered by the accepted finite100 result. -/
theorem no_196_palindrome_after_prefix (t : Nat) (d : Nat → Nat) (L : Nat)
    (c : Fin 3) (hc : Canonical (orbit 196 t) d L)
    (hpal : Palindrome (orbit 196 (t+1))) :
    projectK 7 (columnSum d L) L≠target c := by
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
end Direct196Overflow.Prefix101001Seventh
