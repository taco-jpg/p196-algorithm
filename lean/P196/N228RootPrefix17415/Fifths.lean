import P196.N228RootPrefix17415.Fourths
import P196.N228RootPrefix17415.LayerSplit
import P196.N228RootPrefix17415.FifthChecks.Seed00
import P196.N228RootPrefix17415.FifthChecks.Seed01
import P196.N228RootPrefix17415.FifthChecks.Seed02
import P196.N228RootPrefix17415.FifthChecks.Seed03
import P196.N228RootPrefix17415.FifthChecks.Seed04
import P196.N228RootPrefix17415.FifthChecks.Seed05
import P196.N228RootPrefix17415.FifthChecks.Seed06
import P196.N228RootPrefix17415.FifthChecks.Seed07
import P196.N228RootPrefix17415.FifthChecks.Seed08
import P196.N228RootPrefix17415.FifthChecks.Seed09
import P196.N228RootPrefix17415.FifthChecks.Seed10
import P196.N228RootPrefix17415.FifthChecks.Seed11
import P196.N228RootPrefix17415.FifthChecks.Seed12
import P196.N228RootPrefix17415.FifthChecks.Seed13
import P196.N228RootPrefix17415.FifthChecks.Seed14
import P196.N228RootPrefix17415.FifthChecks.Seed15
import P196.N228RootPrefix17415.FifthChecks.Seed16
import P196.N228RootPrefix17415.FifthChecks.Seed17
import P196.N228RootPrefix17415.FifthChecks.Seed18
import P196.N228RootPrefix17415.FifthChecks.Seed19
import P196.N228RootPrefix17415.FifthChecks.Seed20
import P196.N228RootPrefix17415.FifthChecks.Seed21
import P196.N228RootPrefix17415.FifthChecks.Seed22
import P196.N228RootPrefix17415.FifthChecks.Seed23
import P196.N228RootPrefix17415.FifthChecks.Seed24
import P196.N228RootPrefix17415.FifthChecks.Seed25
import P196.N228RootPrefix17415.FifthChecks.Seed26
import P196.N228RootPrefix17415.FifthChecks.Seed27
import P196.N228RootPrefix17415.FifthChecks.Seed28
import P196.N228RootPrefix17415.FifthChecks.Seed29
import P196.N228RootPrefix17415.FifthChecks.Seed30
import P196.N228RootPrefix17415.FifthChecks.Seed31
import P196.N228RootPrefix17415.FifthChecks.Seed32
import P196.N228RootPrefix17415.FifthChecks.Seed33
import P196.N228RootPrefix17415.FifthChecks.Seed34
import P196.N228RootPrefix17415.FifthChecks.Seed35
import P196.N228RootPrefix17415.FifthChecks.Seed36
import P196.N228RootPrefix17415.FifthChecks.Seed37
import P196.N228RootPrefix17415.FifthChecks.Seed38
import P196.N228RootPrefix17415.FifthChecks.Seed39
import P196.N228RootPrefix17415.FifthChecks.Seed40
import P196.N228RootPrefix17415.FifthChecks.Seed41
import P196.N228RootPrefix17415.FifthChecks.Seed42
import P196.N228RootPrefix17415.FifthChecks.Seed43
import P196.N228RootPrefix17415.FifthChecks.Seed44
import P196.N228RootPrefix17415.FifthChecks.Seed45
import P196.N228RootPrefix17415.FifthChecks.Seed46
import P196.N228RootPrefix17415.FifthChecks.Seed47
import P196.N228RootPrefix17415.FifthChecks.Seed48
import P196.N228RootPrefix17415.FifthChecks.Seed49
import P196.N228RootPrefix17415.FifthChecks.Seed50
import P196.N228RootPrefix17415.FifthChecks.Seed51
import P196.N228RootPrefix17415.FifthChecks.Seed52
import P196.N228RootPrefix17415.FifthChecks.Seed53
import P196.N228RootPrefix17415.FifthChecks.Seed54
import P196.N228RootPrefix17415.FifthChecks.Seed55
import P196.N228RootPrefix17415.FifthChecks.Seed56
import P196.N228RootPrefix17415.FifthChecks.Seed57
import P196.N228RootPrefix17415.FifthChecks.Seed58
import P196.N228RootPrefix17415.FifthChecks.Seed59
import P196.N228RootPrefix17415.FifthChecks.Seed60
import P196.N228RootPrefix17415.FifthChecks.Seed61
import P196.N228RootPrefix17415.FifthChecks.Seed62
import P196.N228RootPrefix17415.FifthChecks.Seed63
import P196.N228RootPrefix17415.FifthChecks.Seed64
import P196.N228RootPrefix17415.FifthChecks.Seed65
import P196.N228RootPrefix17415.FifthChecks.Seed66
import P196.N228RootPrefix17415.FifthChecks.Seed67
import P196.N228RootPrefix17415.FifthChecks.Seed68
import P196.N228RootPrefix17415.FifthChecks.Seed69
import P196.N228RootPrefix17415.FifthChecks.Seed70
import P196.N228RootPrefix17415.FifthChecks.Seed71
import P196.N228RootPrefix17415.FifthChecks.Seed72

namespace N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def allowedFifthPairs : List (Nat × Nat) := [(4,9),(4,18),(5,0),(5,1),(5,10),(13,18),(14,0),(14,1),(14,9),(14,10),(18,0),(18,2),(18,3),(18,5),(18,6),(18,7),(18,9),(18,11),(18,12),(18,14),(18,15),(18,16)]
def forbiddenFifthPairs : List (Nat × Nat) := [(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,10),(4,11),(4,12),(4,13),(4,14),(4,15),(4,16),(4,17),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,11),(5,12),(5,13),(5,14),(5,15),(5,16),(5,17),(5,18),(13,0),(13,1),(13,2),(13,3),(13,4),(13,5),(13,6),(13,7),(13,8),(13,9),(13,10),(13,11),(13,12),(13,13),(13,14),(13,15),(13,16),(13,17),(14,2),(14,3),(14,4),(14,5),(14,6),(14,7),(14,8),(14,11),(14,12),(14,13),(14,14),(14,15),(14,16),(14,17),(14,18),(18,1),(18,4),(18,8),(18,10),(18,13),(18,17),(18,18)]
def fifthSeeds : List (List Nat) :=
  forbiddenFifthPairs.map (fun p => [17,4,15,p.1,p.2])

theorem fifth_cover : ∀ a b : Fin 19, a.val ∈ allowedFourths →
    (a.val,b.val) ∈ forbiddenFifthPairs ∨ (a.val,b.val) ∈ allowedFifthPairs := by
  decide +kernel

-- This is proof-kernel evaluation over the declared seeds, not a replay
-- of either lost Python discovery journal.
theorem fifths_exhausted : layers fifthSeeds 45 = [] := by
  apply layers_eq_nil_of_singletons
  intro P hP
  change P ∈ forbiddenFifthPairs.map (fun p => [17,4,15,p.1,p.2]) at hP
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hP
  have hcases : p = (4,0) ∨ p = (4,1) ∨ p = (4,2) ∨ p = (4,3) ∨ p = (4,4) ∨ p = (4,5) ∨ p = (4,6) ∨ p = (4,7) ∨ p = (4,8) ∨ p = (4,10) ∨ p = (4,11) ∨ p = (4,12) ∨ p = (4,13) ∨ p = (4,14) ∨ p = (4,15) ∨ p = (4,16) ∨ p = (4,17) ∨ p = (5,2) ∨ p = (5,3) ∨ p = (5,4) ∨ p = (5,5) ∨ p = (5,6) ∨ p = (5,7) ∨ p = (5,8) ∨ p = (5,9) ∨ p = (5,11) ∨ p = (5,12) ∨ p = (5,13) ∨ p = (5,14) ∨ p = (5,15) ∨ p = (5,16) ∨ p = (5,17) ∨ p = (5,18) ∨ p = (13,0) ∨ p = (13,1) ∨ p = (13,2) ∨ p = (13,3) ∨ p = (13,4) ∨ p = (13,5) ∨ p = (13,6) ∨ p = (13,7) ∨ p = (13,8) ∨ p = (13,9) ∨ p = (13,10) ∨ p = (13,11) ∨ p = (13,12) ∨ p = (13,13) ∨ p = (13,14) ∨ p = (13,15) ∨ p = (13,16) ∨ p = (13,17) ∨ p = (14,2) ∨ p = (14,3) ∨ p = (14,4) ∨ p = (14,5) ∨ p = (14,6) ∨ p = (14,7) ∨ p = (14,8) ∨ p = (14,11) ∨ p = (14,12) ∨ p = (14,13) ∨ p = (14,14) ∨ p = (14,15) ∨ p = (14,16) ∨ p = (14,17) ∨ p = (14,18) ∨ p = (18,1) ∨ p = (18,4) ∨ p = (18,8) ∨ p = (18,10) ∨ p = (18,13) ∨ p = (18,17) ∨ p = (18,18) := by
    simpa only [forbiddenFifthPairs,List.mem_cons,List.not_mem_nil,or_false] using hp
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h
    exact fifth_seed_00_exhausted
  · cases h
    exact fifth_seed_01_exhausted
  · cases h
    exact fifth_seed_02_exhausted
  · cases h
    exact fifth_seed_03_exhausted
  · cases h
    exact fifth_seed_04_exhausted
  · cases h
    exact fifth_seed_05_exhausted
  · cases h
    exact fifth_seed_06_exhausted
  · cases h
    exact fifth_seed_07_exhausted
  · cases h
    exact fifth_seed_08_exhausted
  · cases h
    exact fifth_seed_09_exhausted
  · cases h
    exact fifth_seed_10_exhausted
  · cases h
    exact fifth_seed_11_exhausted
  · cases h
    exact fifth_seed_12_exhausted
  · cases h
    exact fifth_seed_13_exhausted
  · cases h
    exact fifth_seed_14_exhausted
  · cases h
    exact fifth_seed_15_exhausted
  · cases h
    exact fifth_seed_16_exhausted
  · cases h
    exact fifth_seed_17_exhausted
  · cases h
    exact fifth_seed_18_exhausted
  · cases h
    exact fifth_seed_19_exhausted
  · cases h
    exact fifth_seed_20_exhausted
  · cases h
    exact fifth_seed_21_exhausted
  · cases h
    exact fifth_seed_22_exhausted
  · cases h
    exact fifth_seed_23_exhausted
  · cases h
    exact fifth_seed_24_exhausted
  · cases h
    exact fifth_seed_25_exhausted
  · cases h
    exact fifth_seed_26_exhausted
  · cases h
    exact fifth_seed_27_exhausted
  · cases h
    exact fifth_seed_28_exhausted
  · cases h
    exact fifth_seed_29_exhausted
  · cases h
    exact fifth_seed_30_exhausted
  · cases h
    exact fifth_seed_31_exhausted
  · cases h
    exact fifth_seed_32_exhausted
  · cases h
    exact fifth_seed_33_exhausted
  · cases h
    exact fifth_seed_34_exhausted
  · cases h
    exact fifth_seed_35_exhausted
  · cases h
    exact fifth_seed_36_exhausted
  · cases h
    exact fifth_seed_37_exhausted
  · cases h
    exact fifth_seed_38_exhausted
  · cases h
    exact fifth_seed_39_exhausted
  · cases h
    exact fifth_seed_40_exhausted
  · cases h
    exact fifth_seed_41_exhausted
  · cases h
    exact fifth_seed_42_exhausted
  · cases h
    exact fifth_seed_43_exhausted
  · cases h
    exact fifth_seed_44_exhausted
  · cases h
    exact fifth_seed_45_exhausted
  · cases h
    exact fifth_seed_46_exhausted
  · cases h
    exact fifth_seed_47_exhausted
  · cases h
    exact fifth_seed_48_exhausted
  · cases h
    exact fifth_seed_49_exhausted
  · cases h
    exact fifth_seed_50_exhausted
  · cases h
    exact fifth_seed_51_exhausted
  · cases h
    exact fifth_seed_52_exhausted
  · cases h
    exact fifth_seed_53_exhausted
  · cases h
    exact fifth_seed_54_exhausted
  · cases h
    exact fifth_seed_55_exhausted
  · cases h
    exact fifth_seed_56_exhausted
  · cases h
    exact fifth_seed_57_exhausted
  · cases h
    exact fifth_seed_58_exhausted
  · cases h
    exact fifth_seed_59_exhausted
  · cases h
    exact fifth_seed_60_exhausted
  · cases h
    exact fifth_seed_61_exhausted
  · cases h
    exact fifth_seed_62_exhausted
  · cases h
    exact fifth_seed_63_exhausted
  · cases h
    exact fifth_seed_64_exhausted
  · cases h
    exact fifth_seed_65_exhausted
  · cases h
    exact fifth_seed_66_exhausted
  · cases h
    exact fifth_seed_67_exhausted
  · cases h
    exact fifth_seed_68_exhausted
  · cases h
    exact fifth_seed_69_exhausted
  · cases h
    exact fifth_seed_70_exhausted
  · cases h
    exact fifth_seed_71_exhausted
  · cases h
    exact fifth_seed_72_exhausted

theorem no_literal_forbidden_fifth (Q : Nat → List Nat)
    (a b : Nat) (T : List Nat) (hab : (a,b) ∈ forbiddenFifthPairs)
    (hroot : Q 0 = [17,4,15,a,b]++T)
    (hE : ∀ t, t<45 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have hp : HasPrefix fifthSeeds (Q 0) :=
    ⟨[17,4,15,a,b],List.mem_map.mpr ⟨(a,b),hab,rfl⟩,T,hroot⟩
  have hn := layers_sound 45 fifthSeeds Q hp
    (fun t ht => geometry45 ⟨t,ht⟩)
    (fun t ht => high45 ⟨t,ht⟩) hE
  rw [fifths_exhausted] at hn
  obtain ⟨P,hP,_,_⟩ := hn
  exact List.not_mem_nil hP

#print axioms fifth_cover
#print axioms fifths_exhausted
#print axioms no_literal_forbidden_fifth
end N228RootPrefix17415
