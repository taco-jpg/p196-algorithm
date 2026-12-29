import P196.UniformCapGluing.RightPrefixThreeChunkDataProposal
import P196.UniformCapGluing.RightPrefixThreeChunkArithmetic
import P196.UniformCapGluing.RightPrefixThreeDivision
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem chunk_row_000 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 0 #[]).getD q.val 0 =
      (packedRows.getD 0 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_001 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 1 #[]).getD q.val 0 =
      (packedRows.getD 1 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_002 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 2 #[]).getD q.val 0 =
      (packedRows.getD 2 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_003 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 3 #[]).getD q.val 0 =
      (packedRows.getD 3 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_004 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 4 #[]).getD q.val 0 =
      (packedRows.getD 4 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_005 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 5 #[]).getD q.val 0 =
      (packedRows.getD 5 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_006 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 6 #[]).getD q.val 0 =
      (packedRows.getD 6 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_007 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 7 #[]).getD q.val 0 =
      (packedRows.getD 7 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_008 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 8 #[]).getD q.val 0 =
      (packedRows.getD 8 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_009 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 9 #[]).getD q.val 0 =
      (packedRows.getD 9 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_010 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 10 #[]).getD q.val 0 =
      (packedRows.getD 10 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_011 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 11 #[]).getD q.val 0 =
      (packedRows.getD 11 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_012 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 12 #[]).getD q.val 0 =
      (packedRows.getD 12 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_013 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 13 #[]).getD q.val 0 =
      (packedRows.getD 13 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_014 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 14 #[]).getD q.val 0 =
      (packedRows.getD 14 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_015 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 15 #[]).getD q.val 0 =
      (packedRows.getD 15 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_016 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 16 #[]).getD q.val 0 =
      (packedRows.getD 16 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_017 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 17 #[]).getD q.val 0 =
      (packedRows.getD 17 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_018 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 18 #[]).getD q.val 0 =
      (packedRows.getD 18 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_019 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 19 #[]).getD q.val 0 =
      (packedRows.getD 19 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_020 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 20 #[]).getD q.val 0 =
      (packedRows.getD 20 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_021 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 21 #[]).getD q.val 0 =
      (packedRows.getD 21 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_022 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 22 #[]).getD q.val 0 =
      (packedRows.getD 22 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_023 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 23 #[]).getD q.val 0 =
      (packedRows.getD 23 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_024 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 24 #[]).getD q.val 0 =
      (packedRows.getD 24 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_025 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 25 #[]).getD q.val 0 =
      (packedRows.getD 25 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_026 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 26 #[]).getD q.val 0 =
      (packedRows.getD 26 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_027 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 27 #[]).getD q.val 0 =
      (packedRows.getD 27 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_028 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 28 #[]).getD q.val 0 =
      (packedRows.getD 28 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_029 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 29 #[]).getD q.val 0 =
      (packedRows.getD 29 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_030 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 30 #[]).getD q.val 0 =
      (packedRows.getD 30 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_031 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 31 #[]).getD q.val 0 =
      (packedRows.getD 31 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_032 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 32 #[]).getD q.val 0 =
      (packedRows.getD 32 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_033 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 33 #[]).getD q.val 0 =
      (packedRows.getD 33 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_034 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 34 #[]).getD q.val 0 =
      (packedRows.getD 34 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_035 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 35 #[]).getD q.val 0 =
      (packedRows.getD 35 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_036 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 36 #[]).getD q.val 0 =
      (packedRows.getD 36 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_037 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 37 #[]).getD q.val 0 =
      (packedRows.getD 37 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_038 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 38 #[]).getD q.val 0 =
      (packedRows.getD 38 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_039 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 39 #[]).getD q.val 0 =
      (packedRows.getD 39 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_040 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 40 #[]).getD q.val 0 =
      (packedRows.getD 40 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_041 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 41 #[]).getD q.val 0 =
      (packedRows.getD 41 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_042 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 42 #[]).getD q.val 0 =
      (packedRows.getD 42 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_043 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 43 #[]).getD q.val 0 =
      (packedRows.getD 43 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_044 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 44 #[]).getD q.val 0 =
      (packedRows.getD 44 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_045 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 45 #[]).getD q.val 0 =
      (packedRows.getD 45 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_046 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 46 #[]).getD q.val 0 =
      (packedRows.getD 46 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_047 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 47 #[]).getD q.val 0 =
      (packedRows.getD 47 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_048 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 48 #[]).getD q.val 0 =
      (packedRows.getD 48 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_049 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 49 #[]).getD q.val 0 =
      (packedRows.getD 49 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_050 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 50 #[]).getD q.val 0 =
      (packedRows.getD 50 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_051 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 51 #[]).getD q.val 0 =
      (packedRows.getD 51 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_052 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 52 #[]).getD q.val 0 =
      (packedRows.getD 52 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_053 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 53 #[]).getD q.val 0 =
      (packedRows.getD 53 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_054 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 54 #[]).getD q.val 0 =
      (packedRows.getD 54 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_055 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 55 #[]).getD q.val 0 =
      (packedRows.getD 55 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_056 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 56 #[]).getD q.val 0 =
      (packedRows.getD 56 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_057 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 57 #[]).getD q.val 0 =
      (packedRows.getD 57 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_058 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 58 #[]).getD q.val 0 =
      (packedRows.getD 58 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_059 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 59 #[]).getD q.val 0 =
      (packedRows.getD 59 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_060 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 60 #[]).getD q.val 0 =
      (packedRows.getD 60 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_061 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 61 #[]).getD q.val 0 =
      (packedRows.getD 61 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_062 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 62 #[]).getD q.val 0 =
      (packedRows.getD 62 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_063 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 63 #[]).getD q.val 0 =
      (packedRows.getD 63 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_064 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 64 #[]).getD q.val 0 =
      (packedRows.getD 64 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_065 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 65 #[]).getD q.val 0 =
      (packedRows.getD 65 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_066 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 66 #[]).getD q.val 0 =
      (packedRows.getD 66 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_067 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 67 #[]).getD q.val 0 =
      (packedRows.getD 67 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_068 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 68 #[]).getD q.val 0 =
      (packedRows.getD 68 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_069 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 69 #[]).getD q.val 0 =
      (packedRows.getD 69 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_070 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 70 #[]).getD q.val 0 =
      (packedRows.getD 70 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_071 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 71 #[]).getD q.val 0 =
      (packedRows.getD 71 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_072 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 72 #[]).getD q.val 0 =
      (packedRows.getD 72 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_073 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 73 #[]).getD q.val 0 =
      (packedRows.getD 73 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_074 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 74 #[]).getD q.val 0 =
      (packedRows.getD 74 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_075 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 75 #[]).getD q.val 0 =
      (packedRows.getD 75 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_076 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 76 #[]).getD q.val 0 =
      (packedRows.getD 76 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_077 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 77 #[]).getD q.val 0 =
      (packedRows.getD 77 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_078 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 78 #[]).getD q.val 0 =
      (packedRows.getD 78 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_079 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 79 #[]).getD q.val 0 =
      (packedRows.getD 79 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_080 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 80 #[]).getD q.val 0 =
      (packedRows.getD 80 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_081 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 81 #[]).getD q.val 0 =
      (packedRows.getD 81 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_082 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 82 #[]).getD q.val 0 =
      (packedRows.getD 82 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_083 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 83 #[]).getD q.val 0 =
      (packedRows.getD 83 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_084 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 84 #[]).getD q.val 0 =
      (packedRows.getD 84 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_085 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 85 #[]).getD q.val 0 =
      (packedRows.getD 85 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_086 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 86 #[]).getD q.val 0 =
      (packedRows.getD 86 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_087 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 87 #[]).getD q.val 0 =
      (packedRows.getD 87 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_088 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 88 #[]).getD q.val 0 =
      (packedRows.getD 88 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_089 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 89 #[]).getD q.val 0 =
      (packedRows.getD 89 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_090 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 90 #[]).getD q.val 0 =
      (packedRows.getD 90 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_091 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 91 #[]).getD q.val 0 =
      (packedRows.getD 91 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_092 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 92 #[]).getD q.val 0 =
      (packedRows.getD 92 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_093 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 93 #[]).getD q.val 0 =
      (packedRows.getD 93 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_094 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 94 #[]).getD q.val 0 =
      (packedRows.getD 94 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_095 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 95 #[]).getD q.val 0 =
      (packedRows.getD 95 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_096 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 96 #[]).getD q.val 0 =
      (packedRows.getD 96 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_097 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 97 #[]).getD q.val 0 =
      (packedRows.getD 97 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_098 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 98 #[]).getD q.val 0 =
      (packedRows.getD 98 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_099 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 99 #[]).getD q.val 0 =
      (packedRows.getD 99 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_100 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 100 #[]).getD q.val 0 =
      (packedRows.getD 100 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

private theorem chunk_row_101 : ∀ q : Fin 19,
    (ChunkProposal.rows.getD 101 #[]).getD q.val 0 =
      (packedRows.getD 101 0) / 64^(361*q.val) % 64^361 := by
  decide +kernel

/-- Every proposed chunk equals its exact original packed-row block. -/
theorem chunks_eq : ∀ (row : Fin 102) (q : Fin 19),
    (ChunkProposal.rows.getD row.val #[]).getD q.val 0 =
      (packedRows.getD row.val 0) / 64^(361*q.val) % 64^361 :=
  (Fin.cases chunk_row_000 (Fin.cases chunk_row_001 (Fin.cases chunk_row_002 (Fin.cases chunk_row_003 (Fin.cases chunk_row_004 (Fin.cases chunk_row_005 (Fin.cases chunk_row_006 (Fin.cases chunk_row_007 (Fin.cases chunk_row_008 (Fin.cases chunk_row_009 (Fin.cases chunk_row_010 (Fin.cases chunk_row_011 (Fin.cases chunk_row_012 (Fin.cases chunk_row_013 (Fin.cases chunk_row_014 (Fin.cases chunk_row_015 (Fin.cases chunk_row_016 (Fin.cases chunk_row_017 (Fin.cases chunk_row_018 (Fin.cases chunk_row_019 (Fin.cases chunk_row_020 (Fin.cases chunk_row_021 (Fin.cases chunk_row_022 (Fin.cases chunk_row_023 (Fin.cases chunk_row_024 (Fin.cases chunk_row_025 (Fin.cases chunk_row_026 (Fin.cases chunk_row_027 (Fin.cases chunk_row_028 (Fin.cases chunk_row_029 (Fin.cases chunk_row_030 (Fin.cases chunk_row_031 (Fin.cases chunk_row_032 (Fin.cases chunk_row_033 (Fin.cases chunk_row_034 (Fin.cases chunk_row_035 (Fin.cases chunk_row_036 (Fin.cases chunk_row_037 (Fin.cases chunk_row_038 (Fin.cases chunk_row_039 (Fin.cases chunk_row_040 (Fin.cases chunk_row_041 (Fin.cases chunk_row_042 (Fin.cases chunk_row_043 (Fin.cases chunk_row_044 (Fin.cases chunk_row_045 (Fin.cases chunk_row_046 (Fin.cases chunk_row_047 (Fin.cases chunk_row_048 (Fin.cases chunk_row_049 (Fin.cases chunk_row_050 (Fin.cases chunk_row_051 (Fin.cases chunk_row_052 (Fin.cases chunk_row_053 (Fin.cases chunk_row_054 (Fin.cases chunk_row_055 (Fin.cases chunk_row_056 (Fin.cases chunk_row_057 (Fin.cases chunk_row_058 (Fin.cases chunk_row_059 (Fin.cases chunk_row_060 (Fin.cases chunk_row_061 (Fin.cases chunk_row_062 (Fin.cases chunk_row_063 (Fin.cases chunk_row_064 (Fin.cases chunk_row_065 (Fin.cases chunk_row_066 (Fin.cases chunk_row_067 (Fin.cases chunk_row_068 (Fin.cases chunk_row_069 (Fin.cases chunk_row_070 (Fin.cases chunk_row_071 (Fin.cases chunk_row_072 (Fin.cases chunk_row_073 (Fin.cases chunk_row_074 (Fin.cases chunk_row_075 (Fin.cases chunk_row_076 (Fin.cases chunk_row_077 (Fin.cases chunk_row_078 (Fin.cases chunk_row_079 (Fin.cases chunk_row_080 (Fin.cases chunk_row_081 (Fin.cases chunk_row_082 (Fin.cases chunk_row_083 (Fin.cases chunk_row_084 (Fin.cases chunk_row_085 (Fin.cases chunk_row_086 (Fin.cases chunk_row_087 (Fin.cases chunk_row_088 (Fin.cases chunk_row_089 (Fin.cases chunk_row_090 (Fin.cases chunk_row_091 (Fin.cases chunk_row_092 (Fin.cases chunk_row_093 (Fin.cases chunk_row_094 (Fin.cases chunk_row_095 (Fin.cases chunk_row_096 (Fin.cases chunk_row_097 (Fin.cases chunk_row_098 (Fin.cases chunk_row_099 (Fin.cases chunk_row_100 (Fin.cases chunk_row_101 (fun i : Fin 0 => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def smallCode (row a b q : Nat) : Nat :=
  ((ChunkProposal.rows.getD row #[]).getD q 0) / 64^(a+19*b) % 64

theorem smallCode_eq_divCode (row a b q : Nat)
    (hr : row < 102) (ha : a < 19) (hb : b < 19) (hq : q < 19) :
    smallCode row a b q = divCode row a b q := by
  have hh := chunks_eq ⟨row,hr⟩ ⟨q,hq⟩
  change (ChunkProposal.rows.getD row #[]).getD q 0 =
    (packedRows.getD row 0) / 64^(361*q) % 64^361 at hh
  unfold smallCode divCode
  rw [hh]
  exact table_digit_chunk (packedRows.getD row 0) a b q ha hb

#print axioms chunks_eq
#print axioms smallCode_eq_divCode
end N76RightPrefixThree.Table
