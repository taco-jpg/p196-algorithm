import pathlib,json,hashlib
b=pathlib.Path('/tmp/p196_publication_original_head17_complementary_failed01');o=b/'original';out=b/'frozen_records';out.mkdir(exist_ok=True)
r=json.loads((o/'verification.json').read_text());w=json.loads((o/'wrapper_receipt.json').read_text());inp=json.loads((o/'inputs.json').read_text());ic=json.loads((o/'input_check.json').read_text());intake=json.loads((b/'ACTUAL_BYTE_INTAKE.json').read_text())
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert r['source_commit']==ic['head']=='02fb51c59039dc298e7139d9d488d31ecc581924'
assert r['status']=='failed' and r['phases']['rules']['status']=='passed' and r['phases']['build']['status']=='failed'
assert 'kernel_replay' not in r['phases'] and 'axioms' not in r['phases']
assert len(inp['source_closure'])==len(ic['modules'])==81
for m,v in inp['source_closure'].items():
 assert r['source_modules_sha256'][m]==v['sha256'] and ic['modules'][m]['sha256']==v['sha256'] and ic['modules'][m]['path']==v['path']
assert w['official_report_sha256']==h(o/'verification.json') and w['log_sha256']==h(o/'verification.log')
assert all(not x['object_exists'] for x in w['objects'].values())
assert r['verification_script_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
assert r['verification_support_sha256']['lean_source.py']=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
assert w['cpu_affinity']==[0] and w['virtual_memory_limit_bytes']==8589934592 and w['per_process_cpu_limit_seconds']==1200 and w['per_native_process_wall_limit_seconds']==1210 and w['whole_gate_wall_limit_seconds']==19500
selected={k:r[k] for k in ['schema','status','source_commit','base','toolchain','compiler_version','verification_script_sha256','verification_support_sha256','requested_build_modules','requested_audit_projects','phases','errors']}
selected.update({'selected_source_modules_sha256':{m:r['source_modules_sha256'][m] for m in inp['source_closure']},'full_report_source_identity_count':len(r['source_modules_sha256']),'full_report_sha256':w['official_report_sha256'],'full_report_bytes':(o/'verification.json').stat().st_size,'projection_scope':'Complete actual phases, diagnostics and selected81 source identities. Other repository source identities remain in the original full report inside the untouched artifact.'})
texts={n:(b/n).read_text() for n in ['ACTUAL_BYTE_INTAKE.json','MEMBER_HASHES.json','SELECTED_SOURCE_PINS.json']}
texts.update({'SELECTED_ORIGINAL_REPORT.json':json.dumps(selected,indent=2,ensure_ascii=False)+'\n','ORIGINAL_DIAGNOSTIC_TAIL.txt':r['phases']['build']['diagnostic_tail']})
for n in ['verification.log','wrapper_receipt.json','input_check.json']:texts['original_evidence/'+n]=(o/n).read_text()
for n in ['NoPrefix1715.lean','EvenSecondThird.lean']:texts['source/'+n]=(o/'source/lean/P196/N228ClosingHead17'/n).read_text()
gap={'schema':'p196-complementary-head17-original-byte-gap-resolution-v1','status':'RESOLVED_FIRST_NATIVE_INTAKE_AFTER_RECONNECT','historical_partial_commit':'5a811265870bc359ccd25220e3f19ce27acd36ac','historical_pending_record_retained':True,'original_cloud_file_id':intake['file_id'],'github_downloads_total':1,'cloud_file_native_copies':1,'full_member_intake_passes':1,'member_count':97,'selected_sources':81,'original_report_sha256':w['official_report_sha256'],'original_log_sha256':w['log_sha256'],'original_console_wrapper_projection_matches_artifact':True,'both_objects_absent':True,'replay_and_audits_unreached':True,'diagnostic_tail_scope':'The original report tail contains EvenSecondThird line139 omega residuals and line190 beta-unreduced congrArg/drop rewrite, plus NoPrefix1715 lines41/43-46. The report tail itself starts mid-diagnostic; no earlier absent text is reconstructed.','new_compiler_or_query':0}
texts['BYTE_GAP_RESOLUTION.json']=json.dumps(gap,indent=2)+'\n'
mf={'schema':'p196-original-head17-complementary-complete-failure-v1','status':'ACTUAL_ORIGINAL_FAILED_ARTIFACT_INTAKEN_NO_ACCEPTANCE','accepted':False,'source_commit':r['source_commit'],'run_id':51719317253,'job_id':159881882924,'seconds':w['seconds'],'source_count':81,'source_pins_exact':True,'target_modules':inp['target_modules'],'target_objects':w['objects'],'phases':r['phases'],'kernel_replay_reached':False,'axiom_audit_reached':False,'official_report_sha256':w['official_report_sha256'],'official_report_bytes':(o/'verification.json').stat().st_size,'official_log_sha256':w['log_sha256'],'original_wrapper_sha256':h(o/'wrapper_receipt.json'),'artifact':{k:intake[k] for k in ['artifact_id','file_id','archive_file_name','archive_sha256','archive_bytes','member_count']},'intake_sha256':hashlib.sha256(texts['ACTUAL_BYTE_INTAKE.json'].encode()).hexdigest(),'prior_pending_history_commit':'5a811265870bc359ccd25220e3f19ce27acd36ac','historical_native_attempt_label':w['native_attempt_status'],'new_compiler_query_or_archive_repeat':0,'files':[{'path':p,'sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode())} for p,s in texts.items()],'P196_verdict':'UNRESOLVED'}
texts['COMPLETE_FAILURE_MANIFEST.json']=json.dumps(mf,indent=2,ensure_ascii=False)+'\n'
for p,s in texts.items():
 target=out/p;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(s.encode())
print(json.dumps({'base':str(out),'files':[{'path':p,'sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode())} for p,s in texts.items()],'new_archive_passes':0}))
