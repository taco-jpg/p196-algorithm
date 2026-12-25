import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C000
import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C001
import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C002
import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C003
import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C004
import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C005
import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C006
import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C007
import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C008
import P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C009

/-!
Assembly reuses all_of_blocks and the existing sparse-arrow consumers.
No all-table reduction, support decision, graph reconstruction or physical
Entry assertion occurs in this module.
-/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem all_blocks :
    ∀ b : Fin 145, Block16 RowCertified b.val := by
  exact (Fin.cases block000 (Fin.cases block001 (Fin.cases block002 (Fin.cases block003 (Fin.cases block004 (Fin.cases block005 (Fin.cases block006 (Fin.cases block007 (Fin.cases block008 (Fin.cases block009 (Fin.cases block010 (Fin.cases block011 (Fin.cases block012 (Fin.cases block013 (Fin.cases block014 (Fin.cases block015 (Fin.cases block016 (Fin.cases block017 (Fin.cases block018 (Fin.cases block019 (Fin.cases block020 (Fin.cases block021 (Fin.cases block022 (Fin.cases block023 (Fin.cases block024 (Fin.cases block025 (Fin.cases block026 (Fin.cases block027 (Fin.cases block028 (Fin.cases block029 (Fin.cases block030 (Fin.cases block031 (Fin.cases block032 (Fin.cases block033 (Fin.cases block034 (Fin.cases block035 (Fin.cases block036 (Fin.cases block037 (Fin.cases block038 (Fin.cases block039 (Fin.cases block040 (Fin.cases block041 (Fin.cases block042 (Fin.cases block043 (Fin.cases block044 (Fin.cases block045 (Fin.cases block046 (Fin.cases block047 (Fin.cases block048 (Fin.cases block049 (Fin.cases block050 (Fin.cases block051 (Fin.cases block052 (Fin.cases block053 (Fin.cases block054 (Fin.cases block055 (Fin.cases block056 (Fin.cases block057 (Fin.cases block058 (Fin.cases block059 (Fin.cases block060 (Fin.cases block061 (Fin.cases block062 (Fin.cases block063 (Fin.cases block064 (Fin.cases block065 (Fin.cases block066 (Fin.cases block067 (Fin.cases block068 (Fin.cases block069 (Fin.cases block070 (Fin.cases block071 (Fin.cases block072 (Fin.cases block073 (Fin.cases block074 (Fin.cases block075 (Fin.cases block076 (Fin.cases block077 (Fin.cases block078 (Fin.cases block079 (Fin.cases block080 (Fin.cases block081 (Fin.cases block082 (Fin.cases block083 (Fin.cases block084 (Fin.cases block085 (Fin.cases block086 (Fin.cases block087 (Fin.cases block088 (Fin.cases block089 (Fin.cases block090 (Fin.cases block091 (Fin.cases block092 (Fin.cases block093 (Fin.cases block094 (Fin.cases block095 (Fin.cases block096 (Fin.cases block097 (Fin.cases block098 (Fin.cases block099 (Fin.cases block100 (Fin.cases block101 (Fin.cases block102 (Fin.cases block103 (Fin.cases block104 (Fin.cases block105 (Fin.cases block106 (Fin.cases block107 (Fin.cases block108 (Fin.cases block109 (Fin.cases block110 (Fin.cases block111 (Fin.cases block112 (Fin.cases block113 (Fin.cases block114 (Fin.cases block115 (Fin.cases block116 (Fin.cases block117 (Fin.cases block118 (Fin.cases block119 (Fin.cases block120 (Fin.cases block121 (Fin.cases block122 (Fin.cases block123 (Fin.cases block124 (Fin.cases block125 (Fin.cases block126 (Fin.cases block127 (Fin.cases block128 (Fin.cases block129 (Fin.cases block130 (Fin.cases block131 (Fin.cases block132 (Fin.cases block133 (Fin.cases block134 (Fin.cases block135 (Fin.cases block136 (Fin.cases block137 (Fin.cases block138 (Fin.cases block139 (Fin.cases block140 (Fin.cases block141 (Fin.cases block142 (Fin.cases block143 (Fin.cases block144 (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem literal_rows : ∀ u : HistoryId, RowCertified u := by
  exact all_of_blocks (P := RowCertified) (blocks := 145)
    (by decide) all_blocks

theorem literal_certificate :
    SeedLiftCertificate SavedFourHistoryTables.D liftRows := by
  intro u
  exact (literal_rows u).2

theorem raw_seed_ids_exact (u : HistoryId) (r : Nat × Nat)
    (hr : r ∈ rawRow u) :
    (liftCell r).seed.val = r.2 :=
  raw_seed_exact u r (literal_rows u).1 hr

theorem original_arrow_has_seed (u v : HistoryId)
    (arrow : v.val ∈ SavedFourHistoryTables.D.fourOutgoing u) :
    ∃ q : SeedId,
      (SavedFourHistoryTables.D.seed q).source = u ∧
      (SavedFourHistoryTables.D.seed q).target = v ∧
      SavedFourHistoryTables.D.four u =
        (SavedFourHistoryTables.D.seed q).word.prefix ∧
      SavedFourHistoryTables.D.four v =
        (SavedFourHistoryTables.D.seed q).word.suffix :=
  seed_of_retained_arrow SavedFourHistoryTables.D liftRows
    literal_certificate u v arrow

theorem retained_edge_has_saved_five (w : Five)
    (retained : ∃ u v : HistoryId,
      SavedFourHistoryTables.D.four u = w.prefix ∧
      SavedFourHistoryTables.D.four v = w.suffix ∧
      v.val ∈ SavedFourHistoryTables.D.fourOutgoing u) :
    ∃ q : SeedId,
      (SavedFourHistoryTables.D.seed q).word = w ∧
      SavedFourHistoryTables.D.four
        (SavedFourHistoryTables.D.seed q).source = w.prefix ∧
      SavedFourHistoryTables.D.four
        (SavedFourHistoryTables.D.seed q).target = w.suffix ∧
      (SavedFourHistoryTables.D.seed q).target.val ∈
        SavedFourHistoryTables.D.fourOutgoing
          (SavedFourHistoryTables.D.seed q).source :=
  saved_five_of_retained_edge SavedFourHistoryTables.D liftRows
    literal_certificate w retained

#print axioms literal_rows
#print axioms literal_certificate
#print axioms raw_seed_ids_exact
#print axioms original_arrow_has_seed
#print axioms retained_edge_has_saved_five

end UniformSixRelaxationProbe.SavedFourSeedLift
