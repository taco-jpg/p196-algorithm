#!/usr/bin/env python3
"""Prepare source-only current-schema draft; never import or run a reuse adapter."""
from pathlib import Path
import ast,hashlib,json,re
P=Path(__file__).resolve().parents[1]
source=(P/'intake_reuse501.identifier_draft.py').read_text()
initial=source
def sha(b):return hashlib.sha256(b).hexdigest()
def body(s,n):
 m=re.search(r'^def '+re.escape(n)+r'\(.*?(?=^def |\Z)',s,re.S|re.M)
 assert m,n
 return m[0]
def replace_function(n,new):
 global source
 old=body(source,n);source=source.replace(old,new.rstrip()+'\n\n',1)
def change(s,pairs):
 for a,b in pairs:
  assert a in s,('missing literal',a)
  s=s.replace(a,b)
 return s
def constant(n,v):
 global source
 source,k=re.subn(r'^'+re.escape(n)+r' = .*$',n+' = '+json.dumps(v),source,count=1,flags=re.M)
 assert k==1,n
constant('CONFIG_SHA','PENDING_FINAL_CONFIG_FREEZE')
constant('CORE501_SHA','794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77')
constant('BASE488_ADAPTER_SHA','dd2f7e4f98fd0d1b99fc7fdcad9be8cba58b8326bffb95a95d3a6ca0f2652d11')
constant('GATE_SHA','ef4491c5587ffdd19d157fe715fcfc81e1e99d5a4e68d742aa179c604b7ad3ca')
constant('ARTIFACT_ID',17855232578)
constant('ARTIFACT_BYTES',541178142)
constant('ARTIFACT_SHA','ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a')
constant('ORIGINAL_BINDINGS_SHA','PENDING_ORIGINAL35_METADATA_AND_CUSTODY')
head=source[:source.index('def json_pin')]
head=change(head,[
 ('51794174954','51802970569'),('160122233004','160150227511'),
 ('7dbb458041370d69ac7d9c9b98fcb3d6021eb12a','b46b5169afd98dd2065fe1145de7f95cf5155805'),
 ('len(CONFIG["prior488_files"]) == 894','len(CONFIG["prior488_files"]) == 932'),
 ('len(CONFIG["prior_history_members"]) == 5439','len(CONFIG["prior_history_members"]) == 5995'),
 ('len(COHORT["files"]) == 511','len(COHORT["files"]) == 686'),
 ('== (27, 57, 2, 6, 4, 21)','== (29, 64, 13, 24, 3, 13)')])
source=head+source[source.index('def json_pin'):]
f=change(body(source,'validate_source_tree'),[
 ('ALL465_EXACT_ACTUAL_TREE_BINDINGS_PASS','ALL633_EXACT_ACTUAL_TREE_BINDINGS_PASS'),
 ('59ebe796a73bb1f8a58f2ce82fd83a6d5b69c7d0','860e1a9a6b382c32df2dca724d3d46527529ced2'),
 ('75888ca8b0b89af448c97e728db7126c0e031fa8','d4e3ecd851f8734756d364d87686f3b6d84d66d8'),
 ('29c106b92268abe2a2bfdb5d8857307cbea57582','ecaa19a3532bd60044acceb43043e7f2350c8558'),
 ('3b119c690b6470094ff5f678a76012abd8a295bb','5550af1daed9077d1a80ac13f61b589b7b00333f'),
 ('== 465','== 633'),('6745885','8811792'),('complete465','complete633'),
 ('tree["new_module_count"] == 27','tree["new_module_count"] == 29'),
 ('tree["endpoint_audit_count"] == 57','tree["endpoint_audit_count"] == 64'),
 ('len(tree["new_registry_roots"]) == 2','len(tree["new_registry_roots"]) == 5'),
 ('len(tree["accepted_direct_dependencies"]) == 17','len(tree["accepted_direct_dependencies"]) == 20'),
 ('tree["complete_endpoint_statement_count"] == 57','tree["complete_endpoint_statement_count"] == 64')])
replace_function('validate_source_tree',f)
replace_function('validate_peer_review',(P/'authoring/validate_peer_review_501.py.txt').read_text())
f=change(body(source,'load_cohort_controls'),[
 ('len(control_members) == 28','len(control_members) == 35'),
 ('len(targets) == 27','len(targets) == 29'),
 ('manifest["endpoint_audit_count"] == 57','manifest["endpoint_audit_count"] == 64'),
 ('manifest["total_module_count"] == 513','manifest["total_module_count"] == 517'),
 ('sum(len(r["endpoints"]) for r in targets) == 57','sum(len(r["endpoints"]) for r in targets) == 64'),
 ('len(tree["new_registry_roots"]) == 2','len(tree["new_registry_roots"]) == 5'),
 ('plan["new_modules"] == 27 and plan["new_endpoints"] == 57','plan["new_modules"] == 29 and plan["new_endpoints"] == 64'),
 ('"new_modules":27, "new_endpoints":57','"new_modules":29, "new_endpoints":64'),
 ('["new_original_passes"] == 16','["new_original_passes"] == 2'),
 ('["new_original_endpoint_audits"] == 38','["new_original_endpoint_audits"] == 6'),
 ('["previous_accepted_count"] == 470','["previous_accepted_count"] == 486'),
 ('len(review["accepted_direct_dependencies"]) == 17','len(review["accepted_direct_dependencies"]) == 20'),
 ('== (488,27,57)','== (488,29,64)'),
 ('== (1368, 465, 894, 488, 27, 57, 17)','== (1574, 633, 932, 488, 29, 64, 20)'),
 ('gate["new_objects_checked"] == 2 and gate["endpoint_audits_checked"] == 6','gate["new_objects_checked"] == 13 and gate["endpoint_audits_checked"] == 24'),
 ('gate["requested_endpoint_audits"] == 57','gate["requested_endpoint_audits"] == 64'),
 ('len(gate["targets"]) == 27','len(gate["targets"]) == 29'),
 ('sum(len(r["endpoints"]) for r, _ in passed) == 6','sum(len(r["endpoints"]) for r, _ in passed) == 24')])
replace_function('load_cohort_controls',f)
f=change(body(source,'accepted_rows'),[
 ('core["individual_passes"] == 2 and core["individual_endpoint_audits"] == 6','core["individual_passes"] == 13 and core["individual_endpoint_audits"] == 24'),
 ('bindings["published_source_file_count"] == 465','bindings["published_source_file_count"] == 633'),
 ('bindings["published_peer_review_files"] == 0','bindings["published_peer_review_files"] == 1'),
 ('bindings["published_draft_peer_review_files"] == 1','bindings["published_draft_peer_review_files"] == 0'),
 ('bindings["published_control_file_count"] == 28','bindings["published_control_file_count"] == 35'),
 ('bindings["supplemental_git_activation_file_count"] == 8','bindings["supplemental_git_activation_file_count"] == 16'),
 ('bindings["individual_passes"] == 2 and bindings["individual_endpoint_audits"] == 6','bindings["individual_passes"] == 13 and bindings["individual_endpoint_audits"] == 24'),
 ('len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 2','len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 13')])
replace_function('accepted_rows',f)
f=change(body(source,'original_summary'),[('"individual_passes":2,"individual_endpoint_audits":6','"individual_passes":13,"individual_endpoint_audits":24')])
replace_function('original_summary',f)
f=change(body(source,'intake_fields'),[
 ('"individual_passes_reused":2,"individual_endpoint_audits_preserved":6','"individual_passes_reused":13,"individual_endpoint_audits_preserved":24'),
 ('"original_failed_targets_preserved":4,"original_blocked_targets_preserved":21','"original_failed_targets_preserved":3,"original_blocked_targets_preserved":13'),
 ('"preserved_current_source_files":465','"preserved_current_source_files":633'),
 ('"preserved_current_peer_review_files":0','"preserved_current_peer_review_files":1'),
 ('"preserved_current_draft_peer_review_files":1','"preserved_current_draft_peer_review_files":0'),
 ('"preserved_current_control_files":28','"preserved_current_control_files":35'),
 ('"supplemental_git_peer_review_files":8','"supplemental_git_peer_review_files":16')])
replace_function('intake_fields',f)
# Syntax and text comparison only: this never imports the adapter.
ast.parse(source)
protected=['bootstrap_pin','json_pin','history','file_pin','copy_prior_history',
 'verify_prior_history','verify_prior488_intake','check_context','evidence_pins',
 'prepare','read_intake','main']
rows=[]
initial_functions={n.name:ast.get_source_segment(initial,n) for n in ast.parse(initial).body if isinstance(n,ast.FunctionDef)}
current_functions={n.name:ast.get_source_segment(source,n) for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)}
for n in protected:
 a=initial_functions[n];b=current_functions[n];assert a==b,('protected function changed',n)
 rows.append({'name':n,'sha256':sha(a.encode()),'byte_identical_to_identifier_draft':True})
out=P/'intake_reuse501.schema_draft.py.txt';assert not out.exists();out.write_text(source)
r={'schema':'p196-accepted501-current-schema-draft/v1',
 'status':'SOURCE_ONLY_PENDING_ORIGINAL_ARCHIVE_CUSTODY_AND_COMPLETE_METADATA',
 'source_sha256':sha(source.encode()),'source_bytes':len(source.encode()),
 'original_gate':'ef4491c5587ffdd19d157fe715fcfc81e1e99d5a4e68d742aa179c604b7ad3ca',
 'known_counts':{'accepted_previous':488,'accepted_union':501,'original_targets':29,
 'original_endpoints':64,'individual_passes':13,'passed_audits':24,'failed':3,'blocked':13,
 'source_files':633,'prior_controls':932,'controller_zip_files':35,'controller_git_files':36},
 'expected_schedule_counts_not_observed':{'prior_history_members':5995,'cohort_aliases':686},
 'unresolved':['Original35 archive transfer and Library custody','Central-directory sizes and complete read-budget adoption','Single reviewed metadata reader execution','Final config and original bindings hash pins'],
 'protected_functions':rows,'adapter_imported':False,'python_ast_parsed':True,
 'prepare_calls':0,'read_intake_calls':0,'accepted_rows_calls':0,'proof_calls':0,
 'archive_reads':0,'remote_calls':0}
(P/'schema_draft_status.json').write_text(json.dumps(r,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:r[k] for k in ['status','source_sha256','source_bytes']}))
