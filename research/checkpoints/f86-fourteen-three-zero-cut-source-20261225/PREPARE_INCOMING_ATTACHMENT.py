from pathlib import Path
import hashlib,json

OUT=Path(__file__).resolve().parent
SOURCE=OUT.parent/'three-f3/source_current/OuterElevenTenEightSeventeenFourteenFifthColumnSupport.lean'
old=SOURCE.read_text()
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='80181fa617107aec798e75da3085a183b3a7bdb1b03073e7e2c1fda22fafc7b7'
start=old.index('private theorem first_eight_coordinates')
stop=old.index('private theorem physical_fifteenth_zero_cut')
helpers=old[start:stop]
incoming_start=helpers.index('private theorem incoming_fifteenth_from_three')
exact_helpers=helpers[:incoming_start]
old_incoming=helpers[incoming_start:]
incoming=old_incoming.replace('private theorem incoming_fifteenth_from_three','private theorem incoming_three_seed',1)
needle='    9 ≤ U 15 := by\n'
assert incoming.count(needle)==1
incoming=incoming.replace(needle,'    P 13 = 13 ∧ P 14 = 9 ∧ carry P 15 = 1 ∧\n      carry P (W - 15) = 0 ∧ 9 ≤ U 15 := by\n',1)
assert incoming.endswith('  omega\n\n')
incoming=incoming[:-len('  omega\n\n')]+'  exact ⟨hP13exact, hP14, hPLow15, hPHigh15, by omega⟩\n\n'
a=old.index('private theorem actual_fifteenth_lower');b=old.index('theorem actual196_0001000_ten_eight_seventeen_fourteen_fifth_column_support')
old_actual=old[a:b]
actual=old_actual.replace('private theorem actual_fifteenth_lower','private theorem actual_incoming_three_seed',1)
needle='    columnSum d L 14 = 3 → 17 ≤ L ∧ 9 ≤ columnSum d L 15 := by\n'
assert actual.count(needle)==1
actual=actual.replace(needle,'    columnSum d L 14 = 3 →\n    ∃ (p : Nat → Nat) (W : Nat),\n      Canonical (orbit 196 (t - 1)) p W ∧ 16 ≤ W ∧ L = W + 1 ∧\n      carry (columnSum p W) W = 1 ∧\n      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧\n      columnSum p W 0 = 10 ∧\n      columnSum p W 13 = 13 ∧ columnSum p W 14 = 9 ∧\n      carry (columnSum p W) 15 = 1 ∧ carry (columnSum p W) (W - 15) = 0 ∧\n      9 ≤ columnSum d L 15 := by\n',1)
needle='      have hL17 : 17 ≤ L := by omega\n';assert actual.count(needle)==1
actual=actual.replace(needle,'',1)
needle='      have hLower15 : 9 ≤ columnSum d L 15 :=\n        incoming_fifteenth_from_three\n'
assert actual.count(needle)==1
actual=actual.replace(needle,'      have hSeed :=\n        incoming_three_seed\n',1)
needle='      exact ⟨hL17, hLower15⟩\n';assert actual.count(needle)==1
actual=actual.replace(needle,'      exact ⟨p, W, hp, hW16, hLW, hGrowP, hPU, hP0, hSeed⟩\n',1)
header='''import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport

/-!
SOURCE_ONLY_UNCOMPILED. Exact incoming-history extraction for the proposed U14=3
zero-reflected-cut exclusion. The generic finite-tail supplier is separately owned
by Root179/CG; no generic lemma or admission is claimed here.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeZeroCut

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

'''
complete=header+exact_helpers+incoming+actual+'#print axioms actual_incoming_three_seed\n\nend P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeZeroCut\n'
(OUT/'IncomingThreeSeed.lean.txt').write_text(complete)
(OUT/'EXACT_HELPERS.lean.part').write_text(exact_helpers)
(OUT/'INCOMING_SEED.lean.part').write_text(incoming)
(OUT/'ACTUAL_INCOMING_SEED.lean.part').write_text(actual)
def bind(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
provenance={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED_INTERMEDIATE_ATTACHMENT','source_commit':'995217f497f6863b875322cf1db2f0be5c6da6e3','source_path':'research/checkpoints/f86-fourteen-fourth-pruning-fifth-original-selected-custody-20261225/selected_originals/r64-fourteen-fourth-pruning-fifth-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenFifthColumnSupport.lean','admission':'f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3','source_binding':bind(old),'exact_private_helper_prefix':bind(exact_helpers),'incoming_adaptation':{'old':bind(old_incoming),'new':bind(incoming),'change':'Return the already-proved SAME P13, P14, low and reflected carries in addition to the original lower bound. The existing arithmetic proof is unchanged until its final conjunction assembly.'},'actual_adaptation':{'old':bind(old_actual),'new':bind(actual),'change':'Retain and return the SAME p,W,hp,hLW,hGrowP,hPU from the original continuation tuple; replace the private lower-bound projection with the complete incoming seed. No new public theorem or universal premise is introduced.'},'complete_intermediate':bind(complete),'generic_finite_tail_owner':179,'generic_finite_tail_proof_present':False,'target_public_exclusion_present':False,'no_axioms_or_sorry':True,'native_execution':0,'native_acceptance':False}
(OUT/'INCOMING_ATTACHMENT_PROVENANCE.json').write_text(json.dumps(provenance,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':provenance['status'],'complete_intermediate':bind(complete),'private_helper_declarations':exact_helpers.count('private theorem '),'native_execution':0}))
