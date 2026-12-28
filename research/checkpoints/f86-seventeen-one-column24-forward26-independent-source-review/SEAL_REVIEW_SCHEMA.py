import json,pathlib,hashlib
B=pathlib.Path(__file__).parent;P=B/'publication';checks=[]
def add(n,v):checks.append({'name':n,'pass':bool(v)})
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
for key,b in [('column24','/workspace/scratch/audit-seventeen-one-column24-consumer-0001/packet'),('forward26','/workspace/scratch/audit-seventeen-one-forward26-consumer-0001/packet')]:
 root=pathlib.Path(b);m=json.loads((P/key/'INDEPENDENT_SOURCE_REVIEW.json').read_text());T=json.loads((root/'PUBLIC_TYPES.json').read_text());C=json.loads((root/'PUBLIC_COMPOSITION.json').read_text());parentT=json.loads((root/'parent/PUBLIC_TYPES.json').read_text());R=json.loads((P/key/'INDEPENDENT_DATA_REPORT.json').read_text())
 add(key+':four-key-candidate',set(m['candidate'])=={'commit','root','packet_tree','whole_tree'})
 add(key+':actual-source-only-flags',m['status']=='PASS_UNCOMPILED' and m['compiled'] is False and m['native_acceptance'] is False and m['new_object'] is None and m['control_approval'] is False)
 add(key+':full-types-and-string-telescope',m['complete_source_type']==m['full_type']==T['complete_source_type'] and m['complete_literal_audit_type']==m['full_literal_type']==T['complete_literal_audit_type'] and m['public_telescope']==T['public_telescope'] and isinstance(m['public_telescope'],str))
 add(key+':full-original-boundary',[m[x] for x in ['original_binders','original_premises','original_conclusion_implications','additional_public_premises']]==[17,14,5,0] and m['new_public_premises']==[])
 add(key+':complete-original-witness-body',parentT['complete_source_type'].rsplit('∃ (a p : Nat → Nat) (V W : Nat),\n',1)[1][:-1]==C.get('old_witness_body',C.get('parent_same_witness_body')))
 add(key+':actual-report',m['static_verification']['check_count']==R['check_count'] and R['failed']==0 and m['static_verification']['report_pin']==fp((P/key/'INDEPENDENT_DATA_REPORT.json').read_bytes()))
 add(key+':own-source-audit-identities',all({k:v for k,v in m[x].items() if k!='file'}==T[x] for x in ['source','audit']))
add('forward26:exact-genuine-column24-receipt',json.loads((P/'forward26/INDEPENDENT_SOURCE_REVIEW.json').read_text())['parent_authority']['main_pin']==fp((P/'column24/INDEPENDENT_SOURCE_REVIEW.json').read_bytes()))
report={'schema':1,'status':'PASS' if all(x['pass'] for x in checks) else 'FAIL','check_count':len(checks),'failed':sum(not x['pass'] for x in checks),'checks':checks,'candidate_changes':0,'prior_suites_rerun':0}
(P/'FINAL_SCHEMA_AND_PARENT_BINDINGS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
rows=[{'path':str(f.relative_to(P)),**fp(f.read_bytes())} for f in sorted(P.rglob('*')) if f.is_file()]
(B/'REVIEW_OWN_ROWS.json').write_text(json.dumps(rows,indent=2)+'\n')
