from pathlib import Path
import hashlib,json,shutil
ROOT=Path(__file__).resolve().parent;P=ROOT/'packet'
PAR=Path('/workspace/scratch/uniform-lower-long-exit-ancestor-filter-0001')
REVIEW=Path('/workspace/scratch/cap-lower-long-exit-ancestor-filter-independent-review-0001')
RESULT=Path('/workspace/scratch/uniform-lower-canonical-carrier-success-first-exit-failure171')
REPAIR=Path('/workspace/scratch/uniform-lower-first-exit-scalar-repair171')
REPAIR_REVIEW=Path('/workspace/scratch/root468-first-exit-repair-review172')
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
refs={'PARENT_SOURCE.lean':PAR/'packet/LowerLongExitAncestorFilter.lean',
 'PARENT_LITERAL_AUDIT.lean':PAR/'packet/LowerLongExitAncestorFilterAudit.lean',
 'PARENT_SOURCE_CONSTRUCTION.json':PAR/'packet/SOURCE_CONSTRUCTION.json',
 'PARENT_READBACK.json':PAR/'readback/SOURCE_READBACK.json',
 'PARENT_HANDOFF.json':PAR/'readback/FINAL_HANDOFF.json',
 'PARENT_GENUINE_REVIEW.json':REVIEW/'packet/INDEPENDENT_SOURCE_REVIEW.json',
 'PARENT_GENUINE_ASSESSMENT.json':REVIEW/'packet/PROOF_AND_INTERFACE_ASSESSMENT.json',
 'PARENT_GENUINE_READBACK.json':REVIEW/'readback/SOURCE_READBACK.json',
 'UniformOneBoundary.lean':PAR/'packet/reference/UniformOneBoundary.lean',
 'BOUNDARY_CHECKED_REPORT.json':PAR/'packet/reference/BOUNDARY_CHECKED_REPORT.json',
 'CURRENT_CLOSED_RESULT_SCOPE.json':RESULT/'packet/CURRENT_RESULT_SCOPE.json',
 'CURRENT_CLOSED_RESULT_READBACK.json':RESULT/'readback/SOURCE_READBACK.json',
 'FIRST_EXIT_SCALAR_CORRECTION.json':REPAIR/'packet/SOURCE_CORRECTION.json',
 'FIRST_EXIT_CORRECTION_READBACK.json':REPAIR/'readback/SOURCE_READBACK.json',
 'FIRST_EXIT_GENUINE_REPAIR_REVIEW.json':REPAIR_REVIEW/'packet/SOURCE_REVIEW.json',
 'FIRST_EXIT_GENUINE_REPAIR_READBACK.json':REPAIR_REVIEW/'readback/SOURCE_READBACK.json'}
for name,path in refs.items():
 out=P/'reference'/name;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(path.read_bytes())
foundation=Path('/workspace/scratch/uniform-existing-neutral-run-import-adaptation-0001/packet/reference/FOUNDATION_SOURCE.lean')
whole=foundation.read_text();start=whole.index('theorem next_column_overflow_outer');end=whole.index('/-- Every interior column',start)
api={'schema':1,'public_name':'FoldedDecimal.next_column_overflow_outer','complete_declaration':whole[start:end],
 'whole_source':{'local_path':str(foundation),**pin(foundation.read_bytes())},
 'existing_authority':'af6ce8dbc8074e0455e6579456b75ba4029dfbc5',
 'public_head_equation_reused':True,'new_foundational_proof':False}
(P/'FOUNDATION_PUBLIC_API_REUSE.json').write_text(json.dumps(api,indent=2)+'\n')
(P/'REFERENCE_BINDINGS.json').write_text(json.dumps({'schema':1,'files':{n:{'local_source':str(x),**pin(x.read_bytes())} for n,x in refs.items()}},indent=2)+'\n')
scope={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','ownership':'Continuation of Root468 lower-carry-ports same-witness exit assignment; no new native grant.',
 'actual_arguments':51,'generic_arguments':26,'eight_returned_guards_retained':True,'new_public_premises':[],
 'whole_parent_source_and_literal_retained':True,'same_A_P_U_V_W_L_j_base_run':True,
 'current_new_result':'For the same long first exit with base4, all six successor ports have j+2<V and j+4<L. The U8/P3 lower port is retained but cannot occur at the last ancestor column.',
 'base_zero_branch_retained_verbatim':True,'positive_and_zero_bases_not_merged':True,
 'parent_source':'a09232d5f98a9f3ec971481a1be2bdb08615abf1','parent_readback':'cba2ece5ef554346bfdfbadf1449ccb343e09447',
 'parent_genuine_review':'af9a9eee395311df027d715a509e2a1a905149d9','parent_genuine_readback':'e05cc648ee574b6919738bb9fb8ce1d31c9f3ef1',
 'carrier_status':'Checked canonical component in6f37/c08a; diagnostic object remains unadmitted.',
 'first_exit_status':'Original source failed compile; same-type e406/b2f6 correction has genuine05a384/2a3e review and remains uncompiled.',
 'first_exit_genuine_review':'05a38493c07f93d3ce087f575160ef012437b6f3','first_exit_genuine_readback':'2a3e25d41590fcd63d2c936a9159658e8be7b020',
 'long_exit_and_ancestor_parent_status':'Source-only, reviewed; not compiled or admitted.',
 'lower_full_history_lower_bound_seconds':'539.00140347399588','lower_comparable_native_seconds':'344.15344160399588',
 'historical_first_wrapper_overhead':'UNKNOWN','new_native_cost_seconds':'0','cost_reset':False,
 'original153_separate_ledger':{'consumed_seconds':'1177.128410577997596','residual_seconds':'22.871589422002404','new_charge_seconds':'0'},
 'native_calls':0,'finite_screening_runs':0,'historical_suites_rerun':0,'global_pool_admission':False,'branch_closure':False,'P196':'UNDECIDED'}
(P/'SCOPE_AND_PROVENANCE.json').write_text(json.dumps(scope,indent=2)+'\n')
for name in ['ASSEMBLE_SOURCE.py','SOURCE_ASSEMBLY_UTILS.py','GENERIC_PROOF.lean.txt','ACTUAL_PROOF.lean.txt','PREPARE_PACKET.py','CHECK_SOURCE_PACKET.py']:
 shutil.copyfile(ROOT/name,P/name)
(P/'README.md').write_text('# Long base-four exit: terminal lower-port exclusion\n\nThe complete parent result and its SAME selected j/base/run are retained. Under the existing long-exit and base-four conclusion guards, the new statement derives j+2<V and j+4<L. Five matched successor ports reuse the existing terminal-room theorem. The remaining U8/P3 lower port has an exact boundary contradiction through the SAME P/U/T/R/Q/B witnesses: terminality forces heads1/2/4/9/10 and contradicts the nongrowing admissible B.\n\nThe generic terminal contradiction has26 arguments; the actual interface keeps all51 original arguments and eight returned guards. The base-zero result and the interior lower-mismatch possibility remain explicit. This is source-only: the FirstExit repair and later suppliers still need native verification. No new resource authority, global admission, foundational result, or branch closure is claimed.\n')
print(json.dumps({'references':len(refs),'status':scope['status'],'native_calls':0}))
