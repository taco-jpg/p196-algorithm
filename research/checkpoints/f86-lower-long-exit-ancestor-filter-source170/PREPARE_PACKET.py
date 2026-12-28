from pathlib import Path
import hashlib,json,shutil
ROOT=Path(__file__).resolve().parent;PACKET=ROOT/'packet'
PARENT=Path('/workspace/scratch/uniform-lower-long-exit-carry-ports-0001')
REVIEW=Path('/workspace/scratch/root468-long-exit-review170')
FAILED=Path('/workspace/scratch/uniform-lower-neutral-run-carrier-timeout170')
def pin(text):
 b=text.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
refs={
 'PARENT_SOURCE.lean':PARENT/'packet/LowerLongExitCarryPorts.lean',
 'PARENT_LITERAL_AUDIT.lean':PARENT/'packet/LowerLongExitCarryPortsAudit.lean',
 'PARENT_SOURCE_CONSTRUCTION.json':PARENT/'packet/SOURCE_CONSTRUCTION.json',
 'PARENT_HANDOFF.json':PARENT/'readback/FINAL_HANDOFF.json',
 'PARENT_READBACK.json':PARENT/'readback/SOURCE_READBACK.json',
 'PARENT_GENUINE_SOURCE_REVIEW.json':REVIEW/'packet/SOURCE_REVIEW.json',
 'PARENT_GENUINE_INTERFACE_ASSESSMENT.json':REVIEW/'packet/FINAL_INTERFACE_ASSESSMENT.json',
 'PARENT_GENUINE_BINDING.json':REVIEW/'packet/COMPLETE_BINDING.json',
 'PARENT_GENUINE_READBACK.json':REVIEW/'readback/SOURCE_READBACK.json',
 'ActualAncestorPhaseClosure.lean':Path('/workspace/scratch/root468-original-two-checked-exit-successors-full153/supplier_evidence/two_exit_increment/ActualAncestorPhaseClosure/source.lean'),
 'ANCESTOR_PHASE_CHECKED_REPORT.json':Path('/workspace/scratch/root468-original-two-checked-exit-successors-full153/supplier_evidence/two_exit_increment/ActualAncestorPhaseClosure/LEAN_VERIFICATION.json'),
 'ANCESTOR_PHASE_SOURCE_PROVENANCE.json':Path('/workspace/scratch/root468-original-two-checked-exit-successors-full153/supplier_evidence/two_exit_increment/ActualAncestorPhaseClosure/SOURCE_PROVENANCE.json'),
 'NineMatchedAncestorPorts.lean':Path('/workspace/scratch/cap-lower-nine-finite-exit-independent-review-0001/packet/reference/NineMatchedAncestorPorts.lean'),
 'UniformOneBoundary.lean':Path('/workspace/scratch/root64-uniform-one-boundary/UniformOneBoundary.lean'),
 'BOUNDARY_CHECKED_REPORT.json':Path('/workspace/scratch/root64-uniform-one-boundary/LEAN_VERIFICATION.json'),
 'CARRIER_FAILED_REPORT.json':FAILED/'packet/LEAN_VERIFICATION.json',
 'CARRIER_FAILED_SCOPE.json':FAILED/'packet/CURRENT_FAILURE_SCOPE.json',
 'CARRIER_FAILURE_READBACK.json':FAILED/'readback/SOURCE_READBACK.json',
}
for name,path in refs.items():
 out=PACKET/'reference'/name;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(path.read_bytes())
bindings={name:{'local_source':str(path),**pin(path.read_text())} for name,path in refs.items()}
assert refs['ActualAncestorPhaseClosure.lean'].read_bytes()==Path('/workspace/scratch/cap-lower-nine-finite-exit-independent-review-0001/packet/reference/ActualAncestorPhaseClosure.lean').read_bytes()
(PACKET/'HISTORICAL_LOCAL_LOCATOR_RECOVERY.json').write_text(json.dumps({'schema':1,
 'historical_missing_paths':['/home/agent/uniform-ancestor-phase-closure-0001/ActualAncestorPhaseClosure.lean','/home/agent/uniform-ancestor-phase-closure-0001/LEAN_VERIFICATION.json'],
 'read_only_probe_chunk':'bb94ce','recovery_search_chunk':'527f28',
 'current_source':bindings['ActualAncestorPhaseClosure.lean'],'current_checked_report':bindings['ANCESTOR_PHASE_CHECKED_REPORT.json'],
 'source_exact_existing_peer_reference':True,'prior_records_rewritten':False,'native_executions':0},indent=2)+'\n')
old_inputs=json.loads((FAILED/'packet/INPUT_BINDINGS.json').read_text())
selected=[x for x in old_inputs['objects'] if x['module'] in ['ActualAncestorPhaseClosure','UniformOneBoundary','NineMatchedAncestorPorts']]
assert len(selected)==3
(PACKET/'REFERENCE_SUPPLIER_OBJECTS.json').write_text(json.dumps({'schema':1,'selection':selected,
 'source_input_map':{'commit':'761f29073f504a42be8048df406016441840c124','root':'research/checkpoints/f86-lower-neutral-run-carrier-first-compile-timeout170','file':'INPUT_BINDINGS.json','binding':pin((FAILED/'packet/INPUT_BINDINGS.json').read_text())},
 'scope':'Exact three retained accepted-supplier rows only; no object extraction, execution, or new operational manifest.'},indent=2)+'\n')
scope={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED',
 'ownership':'Continuation of Root468 lower-carry-ports assignment, same first exit and witnesses; no independently queried live-lease or native authority.',
 'actual_arguments':51,'generic_arities':[31,30,32],'whole_parent_source_and_literal_conclusion_retained':True,
 'same_A_P_U_V_W_L_and_selected_j_base_run':True,'eight_returned_guards_retained':True,'additional_public_premises':[],
 'base_zero_branch_retained_verbatim':True,'terminal_lower_mismatch_remains_possible':True,
 'parent_source':'45950fe70eb410ec288389a95c8fab237c1804ee','parent_readback':'64b5f2fed84dd6269cebc75d63ca2caa4d4a0416',
 'parent_genuine_review':'e7adf054bdf21f5a6ba7285b5727558cce45eb62','parent_genuine_readback':'cc133b15d11b635e342c64d6d0b560ed92ebb78d',
 'dependency_status':'Carrier, FirstExit and LongExit remain uncompiled. The carrier first compile timed out with empty log, no object and unestablished cause. This additive source cannot be admitted before its exact suppliers.',
 'required_new_compilation_order':['ExistingNeutralBandRunSupplier','LowerFirstExitCarryPorts','LowerLongExitCarryPorts','LowerLongExitAncestorFilter'],
 'new_source_scope':'SAME long exit: remove base6; exclude Qj7 at base7; classify base8/Qj15 into three next ports and base4 into six next ports.',
 'lower_full_history_lower_bound_seconds':'447.78576110099588','lower_comparable_native_seconds':'295.73671175799588',
 'historical_first_wrapper_overhead':'UNKNOWN','new_charge_seconds':'0','cost_reset':False,
 'original153_separate_ledger':{'ceiling_seconds':'1200','consumed_seconds':'1177.128410577997596','residual_seconds':'22.871589422002404','new_charge_seconds':'0'},
 'native_calls':0,'computational_screening_runs':0,'historical_suites_rerun':0,'original_acquisitions':0,
 'new_native_authority':None,'new_object':None,'global_pool_admission':False,'original17_composition':False,'branch_closure':False,'P196':'UNDECIDED'}
(PACKET/'SCOPE_AND_PROVENANCE.json').write_text(json.dumps(scope,indent=2)+'\n')
(PACKET/'SOURCE_INPUT_BINDINGS.json').write_text(json.dumps({'schema':1,'bindings':bindings,'qualification':'Complete saved source/interface evidence, not a new runtime object manifest.'},indent=2)+'\n')
for name in ['ASSEMBLE_SOURCE.py','GENERIC_PROOFS.lean.txt','PREPARE_PACKET.py','CHECK_SOURCE_PACKET.py']:
 shutil.copyfile(ROOT/name,PACKET/name)
(PACKET/'README.md').write_text('''# Lower long-exit ancestor filter — source only

The complete parent actual51 result is retained. The new consequences use its SAME selected first matched exit, base, ancestor witnesses, and preceding lower-mismatch run. All eight returned guards remain conditional; no caller premise is added.

For an exit beyond column41, the proposed ancestor join removes base6, leaving bases4/7/8. Base7 excludes Qj7. Base8 with Qj15 has three explicit next ports: U/P17/8 with matched base0;17/17 with matched base9; or18/18 with an upper mismatch. That high branch derives another interior column internally.

The base4 branch has six explicit U/P successor pairs:9/4,4/9,7/11,8/12,9/13,8/3. The last pair keeps the lower mismatch, including its terminal possibility. The prior stronger base0 statement is unchanged.

These are Lean source claims, not compiled results. The exact carrier dependency timed out before producing an object; the cause remains unestablished. All supplier admission gates, prior costs, and the separate original153 ledger remain intact. No new native execution, finite screening, resource allowance, original acquisition, or branch closure is claimed.
''')
inputs=['LowerLongExitAncestorFilter.lean','LowerLongExitAncestorFilterAudit.lean','SOURCE_CONSTRUCTION.json','SCOPE_AND_PROVENANCE.json','SOURCE_INPUT_BINDINGS.json','REFERENCE_SUPPLIER_OBJECTS.json','GENERIC_PROOFS.lean.txt','ASSEMBLE_SOURCE.py','PREPARE_PACKET.py']+['reference/'+n for n in refs]
(PACKET/'DATA_INPUT_RECIPE.json').write_text(json.dumps({'schema':1,'entry':'python3 CHECK_SOURCE_PACKET.py','ordered_texts':inputs,'scope':'Current source-only interface bindings; no Lean, enumeration, or historical suite execution.'},indent=2)+'\n')
print(json.dumps({'references':len(refs),'recipe_texts':len(inputs),'status':scope['status']}))
