from pathlib import Path
import difflib,hashlib,json,re
P=Path('/workspace/library-files/p196-root105-3779-scalar-delta-review-5c8c105226cc')
R=Path('/workspace/library-files/p196-root105-three-seven-seven-nine-scalar-repair-5c8c105226cc')
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root104-three-seven-seven-nine-native-v1')
F=Path('/workspace/library-files/p196-3779-failed-evidence-5c8c105226cc')
H=Path('/workspace/library-files/p196-root104-three-seven-seven-nine-review-5c8c105226cc')
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def need(name,condition):
 checks.append({'name':name,'passed':bool(condition)});assert condition,name
old=(W/'sources/P196/Direct196Overflow/BThreeSevenSevenNineReturn.lean').read_bytes()
new=(R/'BThreeSevenSevenNineReturn.lean').read_bytes()
audit=(R/'BThreeSevenSevenNineReturn.full2.audit.lean').read_bytes()
record=json.loads((R/'repair.json').read_text())
publication=json.loads((R/'remote_publication.json').read_text())
for row in publication:
 need('author_body_'+row['relative_path'],pin((R/row['relative_path']).read_bytes())=={k:row[k] for k in ('bytes','sha256','git_blob')})
need('old_source_exact',pin(old)=={'bytes':5880,'sha256':'9058bcfb8cee5e1c620ac9f1f199eb863ba4376850b3c4f56a00708afc2e6d4f','git_blob':'b53bf3621170f83132664d9710dba9513757270a'})
need('selected_source_exact',pin(new)=={'bytes':5992,'sha256':'4ec1f92bbaec3fc6712b99675c01996dfe73ebfad48bcb22534c7a9f52496fb5','git_blob':'fa4cf2ee64406503848e09afb39f0c24451bdec8'})
before=b'  change (E+c)/10=f at reverse\n  omega\n'
after='  change (E+c)/10=f at reverse\n  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;>\n    rcases (show f=0 ∨ f=1 by omega) with rfl | rfl <;> omega\n'.encode()
need('unique_old_replacement',old.count(before)==1)
need('unique_new_replacement',new.count(after)==1)
need('whole_forward_exact',old.replace(before,after,1)==new)
need('whole_inverse_exact',new.replace(after,before,1)==old)
need('exact112_added_bytes',len(new)-len(old)==112)
need('author_before_matches_independent_delta',record['exact_change']['before'].encode()==before)
need('author_after_matches_independent_delta',record['exact_change']['after'].encode()==after)
need('imports_options_private_statement_prefix_literal',old.split(before)[0]==new.split(after)[0])
boundary=b'\ndef ThreeSevenSevenNineEarlierAt '
need('entire_public_suffix_literal',old[old.index(boundary):]==new[new.index(boundary):])
for name in ('refine_three_seven_seven_nine','previous_three_seven_seven_nine'):
 tag=('theorem '+name+'\n').encode()
 need('complete_public_theorem_'+name,old[old.index(tag):]==new[new.index(tag):])
need('complete_predicate_literal',old[old.index(boundary):old.index(b'\ntheorem refine_')]==new[new.index(boundary):new.index(b'\ntheorem refine_')])
need('audit_entire_literal',audit==(W/'audits/BThreeSevenSevenNineReturn.full2.audit.lean').read_bytes())
need('audit_original_identity',pin(audit)['git_blob']=='278fc2fb8a1275c72ee14a1fe36e03844dd8db3d')
need('two_public_theorems',len(re.findall(rb'^theorem ',new,re.M))==2)
need('one_public_predicate',len(re.findall(rb'^def ',new,re.M))==1)
need('three_axiom_prints_literal',re.findall(rb'^#print axioms .+$',old,re.M)==re.findall(rb'^#print axioms .+$',new,re.M) and len(re.findall(rb'^#print axioms ',new,re.M))==3)
need('only_existing_j_and_f_cases',b'(jbit : j<2)' in old and b'(fbit : f<2)' in old and after.count(b'rcases')==2 and after.count(b'<;>')==2)
need('no_new_assumption_or_axiom_tokens',not any(t in after for t in (b'axiom',b'sorry',b'admit',b'unsafe',b'by_contra')))
expected=''.join(difflib.unified_diff(old.decode().splitlines(True),new.decode().splitlines(True),fromfile='failed-v1.lean',tofile='scalar-bit-cases-v2.lean'))
need('complete_diff_exact',expected==(R/'source.diff').read_text())
hp=(H/'path_map.json').read_bytes();hr=(H/'review.json').read_bytes();hm=json.loads(hp);h=json.loads(hr)
need('original_whole_peer_map_exact',pin(hp)['git_blob']=='f51e13af8d7d3b2fa64c4db97ac01bce3c80965d')
need('original_whole_peer_report_exact',pin(hr)['git_blob']=='eb4c9309b36be40e03821e5fb0eebd9c25a28c7b')
need('original901_no_finding_retained',h['passed_checks']==901 and h['failed_checks']==0 and h['unresolved_findings']==[] and h['semantic_assessment_count']==20)
need('old_whole_peer_full_source',h['complete_candidate_source'].encode()==old)
need('old_whole_peer_full_audit',h['complete_candidate_audit'].encode()==audit)
o=json.loads((F/'raw/outcome.json').read_text());a=json.loads((F/'raw/strict-build.json').read_text());log=(F/'raw/strict-build.log').read_bytes()
need('original_failure_map_exact',pin((F/'path_map.json').read_bytes())['git_blob']=='4a8ae80f0265c8246e1124bcae319223c1c7f375')
need('actual_single_failed_gate',o['status']=='FAILED_PRESERVED' and len(o['actions'])==1 and o['actions'][0]==a and a['status']=='failed' and a['exit_code']==1 and a['name']=='strict-build')
need('actual_failure_bound_to_old_source',o['source']['git_blob']==pin(old)['git_blob'] and o['audit']['git_blob']==pin(audit)['git_blob'])
need('actual_log_exact',pin(log)['sha256']==a['log_sha256']=='12c857b5ab7d1b425855af4d454bd3b72c84651326309d79b10938252bb08607')
need('sole_observed_error_private_omega',log.count(b': error:')==1 and b':28:2: error: omega could not prove the goal:' in log)
need('failed_sorry_diagnostic_remains_unaccepted',b'sorryAx' in log and not (W/'stage/accepted.json').exists())
need('later_three_gates_unattempted',not (W/'stage/completion.json').exists() and len(o['actions'])==1)
need('failed_original_object_absent',not (W/'stage/lib/P196/Direct196Overflow/BThreeSevenSevenNineReturn.olean').exists())
need('original_failed_limits_preserved',a['cpu_limit_seconds']==1200 and a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1')
assessments=[
 {'id':'D1','result':'PASS','assessment':'The replacement is confined to the final tactic of selected_nine_scalar. Its Nat parameters, five bounds/relations, and conclusion are literal. The change makes existing j<2 and f<2 information explicit without adding an input premise.'},
 {'id':'D2','result':'PASS','assessment':'For Nat j and f, each disjunction x=0 or x=1 follows from x<2. rcases with rfl rewrites every dependent occurrence. The two <;> combinators distribute the second split and final omega over all four existing cases.'},
 {'id':'D3','result':'PASS','assessment':'When j=0,f=0, the second residue is3, so E mod10=6. Reverse carry0 and c<2 force E<10; hence E=6 and l=0. When j=1,f=0, the second residue is2 and (E+1) mod10=7; the same reverse bound gives E=6,l=0.'},
 {'id':'D4','result':'PASS','assessment':'When j=0,f=1, the second residue is4, so E mod10=5. Reverse carry1 and c<2 exclude E=5, leaving E=15 and l=1 under E<=18. When j=1,f=1, the second residue is3, (E+1) mod10=6, and the same bounds give E=15,l=1. These are algebraic checks of the preserved claim, not a native proof result.'},
 {'id':'D5','result':'PASS','assessment':'The complete predicate and both entire public theorem proof bodies are byte-identical. All selected witnesses, original-history fields, R5/R6 exclusions, R7/R8 carry and parity corners, and the current entry guard retain the original901-check review authority.'},
 {'id':'D6','result':'PASS','assessment':'The complete audit is unchanged: two full theorem assertions, one predicate signature/body equality, and all three axiom prints. Imports, namespace, options, helper signatures, and the accepted98-provider selection are unaffected.'},
 {'id':'D7','result':'PASS','assessment':'The exact failed strict action, source, audit, log and frozen controls remain separately retained. Its sorryAx diagnostics are failure evidence only. There is no accepted object, registry, completion or evidence of the three later gates.'},
 {'id':'D8','result':'PASS','assessment':'Root authored the source and this repair. Env independently performed the original source review and this narrow delta review; Env did not edit the candidate or invoke Lean/checker. The corrected source remains uncompiled until Root executes a fresh four-gate context.'}
]
P.mkdir(parents=True,exist_ok=True)
(P/'assessments.json').write_text(json.dumps(assessments,indent=2)+'\n')
inputs={'old_source':old.decode(),'selected_source':new.decode(),'audit':audit.decode(),'repair':record,'diff':expected,'author_publication_rows':publication,'original_whole_peer_map':hm,'original_whole_peer_report_pin':pin(hr),'failed_outcome':o,'failed_action':a,'failed_log':log.decode(),'failure_packet':'4a8ae80f0265c8246e1124bcae319223c1c7f375'}
(P/'review_input.json').write_text(json.dumps(inputs,indent=2,ensure_ascii=False)+'\n')
report={'schema':'p196.3779.scalar-bit-case-independent-delta-review.v1','status':'PASS_SOURCE_ONLY_UNCOMPILED','reviewer':'/root/lean_environment','author':'/root','passed_checks':len(checks),'failed_checks':0,'unresolved_findings':[],'semantic_assessment_count':len(assessments),'checks':checks,'semantic_assessments':assessments,'old_source':pin(old),'selected_source':pin(new),'selected_audit':pin(audit),'original_whole_peer':'f51e13af8d7d3b2fa64c4db97ac01bce3c80965d','repair_record':'c855e214e40119300d309a0f5dfa7eae560cbebf','failed_native_packet':'4a8ae80f0265c8246e1124bcae319223c1c7f375','whole_source_inverse':True,'full_public_suffix_literal':True,'full_audit_literal':True,'candidate_edits':0,'native_actions':0,'provider_replays':0,'scalar_queries':0,'qualification':'Narrow independent proof elaboration review. Original901/0 plus20-assessment mathematical/API review is retained without repetition. No native acceptance is asserted.'}
(P/'review.json').write_text(json.dumps(report,indent=2)+'\n')
names=['review.py','review.json','assessments.json','review_input.json']
rows=[{'relative_path':n,**pin((P/n).read_bytes())} for n in names]
M={'schema':'p196.3779.scalar-delta-peer-packet.v1','status':'PASS_SOURCE_ONLY_UNCOMPILED','reviewer':'/root/lean_environment','author':'/root','passed_checks':len(checks),'failed_checks':0,'unresolved_findings':0,'semantic_assessment_count':len(assessments),'selected_source':pin(new),'selected_audit':pin(audit),'original_whole_peer':'f51e13af8d7d3b2fa64c4db97ac01bce3c80965d','repair_record':'c855e214e40119300d309a0f5dfa7eae560cbebf','payloads':rows,'native_actions':0,'candidate_edits':0,'provider_replays':0}
(P/'path_map.json').write_text(json.dumps(M,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'assessments':len(assessments),'map':pin((P/'path_map.json').read_bytes()),'report':pin((P/'review.json').read_bytes())}))
