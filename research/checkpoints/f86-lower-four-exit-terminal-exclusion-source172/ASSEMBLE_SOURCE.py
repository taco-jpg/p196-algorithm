from pathlib import Path
import json
from SOURCE_ASSEMBLY_UTILS import fingerprint, declaration, literal
ROOT=Path(__file__).resolve().parent;PACKET=ROOT/'packet'
PARENT=Path('/workspace/scratch/uniform-lower-long-exit-ancestor-filter-0001/packet')
PARENT_NAME='same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter'
NAME='same_u26_nine_one_fourteen_lower_four_exit_interior'
GENERIC='same_terminal_lower_eight_impossible'
NS='P196.Research.LowerFourExitInterior'
parent=(PARENT/'LowerLongExitAncestorFilter.lean').read_text()
parent_audit=(PARENT/'LowerLongExitAncestorFilterAudit.lean').read_text()
meta=json.loads((PARENT/'SOURCE_CONSTRUCTION.json').read_text())
generic=(ROOT/'GENERIC_PROOF.lean.txt').read_text()
pd=declaration(parent,PARENT_NAME);ad=declaration(parent_audit,'literal_'+PARENT_NAME);gd=declaration(generic,GENERIC)
assert len(pd['args'])==51 and pd['telescope']==ad['telescope']
copy_start=parent.index('private theorem row_bit');copy_end=parent.index('private theorem high_triple_scalar')
copies=parent[copy_start:copy_end]
assert copies==meta['copied_private_helpers']['whole_source_span']
header=parent[:copy_start].replace('import LowerLongExitCarryPorts\n','import LowerLongExitAncestorFilter\n',1)
header=header.replace('namespace P196.Research.LowerLongExitAncestorFilter','namespace '+NS,1)
header+='open P196.Research.LowerLongExitAncestorFilter\n\n'
new_guard='(41 < j → base = 4 → j + 2 < V ∧ j + 4 < L)'
extension=meta['new_witness_extension']+' ∧\n        '+new_guard
args=' '.join(pd['args'])
body=(ROOT/'ACTUAL_PROOF.lean.txt').read_text().replace('@PARENT_APPLICATION@','P196.Research.LowerLongExitAncestorFilter.'+PARENT_NAME+' '+args)
source=header+copies+generic+'\n\ntheorem '+NAME+pd['telescope']+':\n    ('+pd['conclusion']+') ∧\n    ('+extension+') := by\n'+body
source+='\n#print axioms '+GENERIC+'\n#print axioms '+NAME+'\nend '+NS+'\n'
audit_header=parent_audit[:parent_audit.index('theorem literal_same_matched_lower_high_triple_impossible')]
audit_header=audit_header.replace('import LowerLongExitAncestorFilter\n','import LowerFourExitInterior\n',1)
audit_header+='open '+NS+'\n\n'
audit=audit_header+'theorem literal_'+GENERIC+gd['telescope']+':\n    '+gd['conclusion']+' := by\n'
audit+='  exact '+GENERIC+' '+' '.join(gd['args'])+'\n\n'
audit+='theorem literal_'+NAME+pd['telescope']+':\n    ('+ad['conclusion']+') ∧\n    ('+literal(extension)+') := by\n'
audit+=('  simpa only [Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n'
 '    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n'
 '    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n'
 '    ElevenZeroProfiles] using ('+NAME+' '+args+')\n\n')
audit+='#print axioms literal_'+GENERIC+'\n#print axioms literal_'+NAME+'\n'
PACKET.mkdir(parents=True,exist_ok=True)
(PACKET/'LowerFourExitInterior.lean').write_text(source)
(PACKET/'LowerFourExitInteriorAudit.lean').write_text(audit)
result={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','source':fingerprint(source),'audit':fingerprint(audit),
 'public_telescope':pd['telescope'],'public_arguments':pd['args'],
 'generic_interfaces':{GENERIC:{'telescope':gd['telescope'],'arguments':gd['args'],'conclusion':gd['conclusion']}},
 'parent_source_conclusion':pd['conclusion'],'parent_literal_conclusion':ad['conclusion'],
 'prior_witness_extension':meta['new_witness_extension'],'new_witness_extension':extension,
 'new_literal_witness_extension':literal(extension),'new_guard':new_guard,
 'copied_private_helpers':meta['copied_private_helpers'],'same_selected_j_base_run':True,
 'entire_parent_conclusion_retained':True,'additional_public_premises':[],
 'public_guard_count_unchanged':8,'base_zero_branch_retained_verbatim':True,
 'lower_mismatch_retained_but_terminal_excluded_under_base_four_long_guard':True,
 'parent_source_candidate':'a09232d5f98a9f3ec971481a1be2bdb08615abf1',
 'parent_source_readback':'cba2ece5ef554346bfdfbadf1449ccb343e09447',
 'parent_genuine_review':'af9a9eee395311df027d715a509e2a1a905149d9',
 'parent_genuine_readback':'e05cc648ee574b6919738bb9fb8ce1d31c9f3ef1',
 'parent_native_acceptance':False,'native_executions':0,'computational_screening_runs':0,
 'complete_logical_dependency_order':meta['required_new_compilation_order']+['LowerFourExitInterior'],
 'required_new_compilation_order':[name for name in meta['required_new_compilation_order'] if name!='ExistingNeutralBandRunSupplier']+['LowerFourExitInterior'],
 'checked_carrier_reuse':{'module':'ExistingNeutralBandRunSupplier','outcome_commit':'6f37abc8deb6750001835058890ecf78af04b14c','readback_commit':'c08a9a228945d10c4ec470c3db90863c5c329bf1','bytes':847456,'sha256':'6df006d3de5f7a5eec45f509becdb69ce531e0dddff959c0d9ca40cd604b595b','git_blob_sha1':'4d1669964f2d4466a6067ffa33d7fec3903576b6','repeat_compile_replay_audit':False},
 'no_global_closure':True,
 'proof_scope':'The terminal U8/P3 lower port forces U0=1,T0=2,R0=4,Q0=9,B0=10, contradicting the SAME nongrowing admissible B. The other five ports use existing matched_terminal_room. No generic positivity or global lower-mismatch exclusion is asserted.'}
(PACKET/'SOURCE_CONSTRUCTION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'source':result['source'],'audit':result['audit'],'actual_arity':len(pd['args']),'generic_arity':len(gd['args']),'native_calls':0}))
