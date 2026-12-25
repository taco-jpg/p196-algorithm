#!/usr/bin/env python3
"""Create only the new assembler source and its exact inverse record."""
from pathlib import Path
import ast,hashlib,json
HERE=Path(__file__).resolve().parent
WORK=HERE.parents[1]
PARENT=WORK/'inactive_profile_constructor/derivative/assemble_packet.py'
PARENT_SHA='de3dd3c64f3a7ef9e3e9cd855c061a398e5958a4e43bf967193d01aa337fb504'
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
 raw=PARENT.read_bytes();assert sha(raw)==PARENT_SHA
 original=raw.decode();text=original;edits=[]
 def change(before,after,label,count=1):
  nonlocal text
  actual=text.count(before);assert actual>0 and (count is None or actual==count),(label,actual)
  text=text.replace(before,after);edits.append({'label':label,'before':before,'after':after,'occurrences':actual})
 changes=[
  ("OLDROOT=WORK/'inactive_tail_constructor/derivative'","OLDROOT=WORK/'inactive_profile_constructor/derivative'",'completed_parent'),
  ("PARENT='db1bb8f3bfa7faf3b9ad4b92368545bc3cef4b85e331d761b419231909abfc11'","PARENT='d9902317f95bc5a4b701200e1dd90fcd18d92c22e46b21d5f7e9f5d6d536a241'",'actual_parent_manifest'),
  ("PREDECESSOR='8987f613a15089619b3bd006bed3f747acaf8aca922b7af5c1ea7e506f9a9d13'","PREDECESSOR='7255d14db5ce41a4395ef47a16e0dd9566e10925edbdf4823461faed608634fb'",'actual_parent_terminal'),
  ("['run_actual196_direct36_tail.py','direct36_tail_records.py','prefix_exclusion_direct36_tail.py','direct36_tail_binding.json']","['run_actual196_direct36_profile.py','direct36_profile_records.py','prefix_exclusion_direct36_profile.py','direct36_profile_binding.json']",'only_four_replaced_sources'),
  ("('unchanged36tail',OLD/'source'","('unchanged36profile',OLD/'source'",'unchanged_parent_label'),
  ("('new36profile',PACKET/'source'","('new36reverse',PACKET/'source'",'new_source_label'),
  ("('accepted1_9',args.proof_root/'source'","('accepted1_4',args.proof_root/'source'",'new_proof_label'),
  ("[200,7,27]","[229,6,29]",'exact_union_inputs'),
  ("len(union)==233 and overlaps==['dfa196_search/inactive_profile_gate.py'],'Exact233-source union'","len(union)==263 and overlaps==['dfa196_search/reverse_profile_gate.py'],'Exact263-source union'",'exact_union_overlap'),
  ("contract['source_files']==233 and contract['source_groups']==40 and contract['combined_proof_bindings']==182","contract['source_files']==263 and contract['source_groups']==44 and contract['combined_proof_bindings']==211",'exact_operations_contract'),
  ("['research/41ada-actual196-direct36-profile']","['research/41ada-actual196-direct36-reverse-profile']",'owned_branch'),
  ("'            reproduction/actual196_direct36_tail_41ada\\n' in text and '            reproduction/actual196_direct36_profile_41ada\\n' in text","'            reproduction/actual196_direct36_profile_41ada\\n' in text and '            reproduction/actual196_direct36_reverse_profile_41ada\\n' in text",'parent_and_child_checkouts'),
 ]
 for a,b,label in changes:change(a,b,label)
 change("'source_files':233,'source_groups':40","'source_files':263,'source_groups':44",'source_inventory_accounting',2)
 before=text[text.index('def provenance(args):'):text.index('def main():')]
 after='''def provenance(args):
 names=['incoming_profile_pin.json','incoming_profile_proof_readback.json','anchored_successor_pin.json','anchored_successor_proof_readback.json','reachable_cutoff_pin.json','reachable_cutoff_proof_readback.json','inactive_tail_pin.json','inactive_tail_proof_readback.json','inactive_tail_binding_manifest.json','inactive_profile_pin.json','inactive_profile_proof_readback.json','inactive_profile_binding_manifest.json']
 copies={n:OLD/n for n in names}
 copies.update({'reverse_profile_pin.json':args.proof_root/'reverse_profile_pin.json','reverse_profile_proof_readback.json':args.proof_readback,
  'reverse_profile_binding_manifest.json':args.proof_root/'binding_manifest.json','reviews/reverse_profile_gate.json':args.proof_review,
  'reviews/reverse_profile_adapter.json':args.adapter_review,'reviews/reverse_profile_controls.json':args.control_review,
  'reverse_profile_controls/result.json':args.controls,'reverse_profile_controls/run_reverse_collector_controls.py':args.control_source,
  'source_history/derive_source.py':HERE/'derive_source.py','source_history/derive_operations.py':HERE/'derive_operations.py',
  'source_history/assemble_packet.py':Path(__file__),'source_history/author_assembler.py':HERE/'author_assembler.py',
  'source_history/assembler_derivation.json':HERE/'operations_history/assembler_derivation.json',
  'history/original36profile/manifest.json':OLD/'manifest.json','history/original36profile/preparation_pass.json':OLDROOT/'preparation_result/preparation_pass.json',
  'history/original36profile/source_review.json':OLDROOT/'review/full_packet_attempt_0001/source_review.json',
  'predecessor_readback.json':OLDROOT/'terminal_result/original_terminal_readback.json'})
 for folder in ['new_adapter_controls','reachable_run_copy','inactive_tail_controls','inactive_tail_run_copy','inactive_profile_controls','inactive_profile_run_copy','reviews']:
  for p in (OLD/folder).rglob('*'):
   if p.is_file():copies[folder+'/'+str(p.relative_to(OLD/folder))]=p
 for p in (HERE/'source_history').rglob('*'):
  if p.is_file():copies['source_history/'+str(p.relative_to(HERE/'source_history'))]=p
 for p in OLD.rglob('*'):
  if p.is_file() and not str(p.relative_to(OLD)).startswith('source/'):
   copies['history/original36profile/'+str(p.relative_to(OLD))]=p
 for n in REPLACED:copies['history/original36profile/sources/'+str(Path(n).relative_to('dfa196_search'))]=OLD/'source'/n
 for n in ['reverse_profile_gate_pin.json','reverse_profile_gate_identity.json']:copies['reverse_profile_run_copy/'+n]=args.proof_readback.parent/'copied_run'/n
 for n,p in copies.items():put(PACKET/n,p.read_bytes())
 need(sha((PACKET/'predecessor_readback.json').read_bytes())==PREDECESSOR,'Original terminal result')
'''
 change(before,after,'add_new_evidence_preserve_all_completed_metadata')
 change("['proof-root','proof-readback','controls','control-source','control-review']","['proof-root','proof-readback','proof-review','controls','control-source','control-review','adapter-review']",'explicit_review_inputs')
 change("pin_raw=(args.proof_root/'inactive_profile_pin.json').read_bytes()","pin_raw=(args.proof_root/'reverse_profile_pin.json').read_bytes()",'actual_new_pin')
 change("proof['status']=='PASS_ACTUAL_INACTIVE_PROFILE_COPY_READBACK' and proof['module_count']==1 and proof['endpoint_count']==9 and\n      proof['source_file_count']==len(proof['source_files'])==27 and proof['copied_file_count']==len(proof['copied_files'])==29 and\n      proof['original_inputs_unchanged'] is True,'Actual new1/9 metadata result'",
        "proof['status']=='PASS_ACTUAL_REVERSE_PROFILE_COPY_READBACK' and proof['module_count']==1 and proof['endpoint_count']==4 and\n      proof['source_file_count']==len(proof['source_files'])==29 and proof['copied_file_count']==len(proof['copied_files'])==31 and\n      proof['original_inputs_unchanged'] is True,'Actual new1/4 metadata result'",'exact_actual_new_proof_scope')
 change("controls['status']=='PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS'","controls['status']=='PASS_NEW_REVERSE_PROFILE_COLLECTOR_CONTROLS'",'sole_new_controls')
 before=text[text.index(' manifest.update('):text.index(' for key,value in contract')]
 after=''' manifest.update(schema='p196-reverse-profile-direct36-v1',states=36,parent_states=36,
  parent_source_commit='743d8932ba21192f39e7b144edfb29d93678dea9',structural_predecessor_result_commit='6d45f5632b63da5b23c742340c41149969bc393e',
  structural_predecessor_is_not_sample_probe_lineage=True,reverse_profile_order=True,reverse_profile_lean_status='FULL_PASS_1_SOURCE_4_ENDPOINTS',
  reverse_profile_clauses=90720,reverse_profile_new_variables=0,reverse_profile_literals=524880,reverse_profile_maximum_clause_length=12,
  prepare_source_sha256=sha((PACKET/'prepare.py').read_bytes()),source_derivation_sha256=sha(delta_raw),predecessor_readback_sha256=PREDECESSOR,
  reverse_profile_proof_pin_sha256=sha(pin_raw),reverse_profile_proof_readback_sha256=sha(proof_raw),reverse_profile_controls_sha256=sha(controls_raw),
  reverse_profile_adapter_controls={'path':'reverse_profile_controls/result.json','sha256':sha(controls_raw),
   'program_path':'reverse_profile_controls/run_reverse_collector_controls.py','program_sha256':sha(args.control_source.read_bytes()),
   'source_review_path':'reviews/reverse_profile_controls.json','source_review_sha256':sha(args.control_review.read_bytes()),
   'completed_once_before_packet':True,'repeated_here':False},files=[{k:r[k] for k in ['path','bytes','sha256']} for r in source_rows])
'''
 change(before,after,'manifest_add_only_new_reverse_fields')
 before=next(line for line in text.splitlines(True) if "put(PACKET/'README.md'" in line)
 after=" put(PACKET/'README.md',b'# Distinct36 canonical reverse-collector constructor\\n\\nThis inert packet preserves every original196 closure, safety, seed, 6805 refinements, 213 prefix exclusions, native proof capture and independent candidate check. The five inherited proof groups remain exact; separate accepted ProfileCollectorReverse1/4 supplies canonical reverse implications with the same supported witnesses. At N36 the new block adds 90720 clauses and 524880 literals, with no new variables or cutoff choice. The prior original36_profile query ended UNKNOWN and is not repeated. The structural predecessor remains separate from the original sample/probe lineage. No invariant, full numeric-CNF equivalence or P196 decision is asserted.\\n')\n"
 change(before,after,'precise_source_only_scope')
 inverse=text
 for e in reversed(edits):
  assert inverse.count(e['after'])==e['occurrences'],e['label']
  inverse=inverse.replace(e['after'],e['before'])
 assert inverse==original
 ast.parse(text)
 out=HERE/'assemble_packet.py';assert not out.exists()
 out.write_text(text)
 receipt={'schema':'p196-reverse-profile-assembler-source-derivation-v1','status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW',
  'parent_path':str(PARENT),'parent_sha256':PARENT_SHA,'source_sha256':sha(text.encode()),'source_bytes':len(text.encode()),
  'edits':edits,'inverse':'EXACT','generator_calls':0,'assembler_calls':0,'guard_calls':0,'proof_calls':0,'native_queries':0}
 path=HERE/'operations_history/assembler_derivation.json';assert not path.exists();path.write_text(json.dumps(receipt,indent=2)+'\n')
 print(json.dumps({k:v for k,v in receipt.items() if k!='edits'}))
if __name__=='__main__':main()
