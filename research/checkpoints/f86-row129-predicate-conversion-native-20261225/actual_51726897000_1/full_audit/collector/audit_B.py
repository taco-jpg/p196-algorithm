import pathlib,json,hashlib,zipfile,datetime
R=pathlib.Path(__file__).resolve().parent;O=R/'audit';I=json.loads((R/'AUDIT_INPUTS.json').read_text());assert (O/'AUDIT_A.json').exists()
Z=zipfile.ZipFile(R/'P196_Row129_Predicate_Conversion_51726897000_Original_Artifact.zip');names=Z.namelist();ix={r['path']:r for r in json.loads((O/'ZIP_MEMBER_INVENTORY.json').read_text())}
def B(p):return Z.read(p)
def J(p):return json.loads(B(p))
M=J('accepted_objects/FILE_MANIFEST.json');OLD=J('original/accepted_objects/FILE_MANIFEST.json');E=J('accepted_objects_receipt.json')
V=J('round_0001/verification.json');REST=J('IMPORT_RESTORE.json');L=J('accepted_objects/lean/.lake/kernel-replay-ok.json');L0=J('original/accepted_objects/lean/.lake/kernel-replay-ok.json')
prior=J('ORIGINAL_ARTIFACT_BEFORE.json')['files'];after=J('ORIGINAL_ARTIFACT_AFTER.json')
assert prior==after['files'] and after['unchanged'] and len(prior)==8311
assert {r['path'] for r in prior}=={p[len('original/'):] for p in names if p.startswith('original/')}
for r in prior:
 g=ix['original/'+r['path']];assert (g['sha256'],g['bytes'],g['archive_mode'])==(r['sha256'],r['bytes'],r['mode']),r['path']
assert ix['original/accepted_objects/FILE_MANIFEST.json']['sha256']==I['prior_manifest_sha256']
assert M['schema_version']==2 and M['parent_import_manifest_sha256']==I['prior_manifest_sha256']
assert M['source_commit']==I['prepared_commit'] and M['source_tree']==I['prepared_tree'] and M['bootstrap']==I['bootstrap'] and M['base']==I['base']
assert M['verification_report_sha256']==I['report_sha256'] and M['acceptance_receipt_sha256']==ix['acceptance_receipt.json']['sha256']
assert M['helper_sha256']=='d6fdb55a0441c261b8201f58bc2405c9086ec4093faaa0aa09a33ea8e2363fea'
assert E['manifest_sha256']==ix['accepted_objects/FILE_MANIFEST.json']['sha256'] and E['manifest_bytes']==ix['accepted_objects/FILE_MANIFEST.json']['bytes']
fm={r['path']:r for r in M['files']};oldfm={r['path']:r for r in OLD['files']}
assert len(fm)==len(M['files'])==M['file_count']==E['file_count']==2828
assert set(fm)=={p[len('accepted_objects/'):] for p in names if p.startswith('accepted_objects/')} - {'FILE_MANIFEST.json'}
for p,r in fm.items():
 g=ix['accepted_objects/'+p];assert isinstance(r['mode'],int) and (g['sha256'],g['bytes'],g['archive_mode'])==(r['sha256'],r['bytes'],r['mode']),p
assert sum(r['bytes'] for r in fm.values())==M['total_bytes']==E['total_bytes']
own={r['module']:r for r in I['selected_sources']};rows={r['module']:r for r in M['P196_import_closure']};oldrows={r['module']:r for r in OLD['P196_import_closure']}
assert len(rows)==352 and len(oldrows)==345 and set(rows)==set(oldrows)|set(own)
assert set(M['own_modules'])==set(own) and set(M['original_import_modules_preserved'])==set(oldrows)
assert set(REST['preserved_modules'])==set(oldrows) and len(REST['required_modules'])==110
assert REST['ledger']==L0 and REST['ledger_sha256']==ix['original/accepted_objects/lean/.lake/kernel-replay-ok.json']['sha256']
assert len(L0)==237 and len(L)==244 and all(L[m]==k for m,k in L0.items()) and set(L)-set(L0)==set(own)
assert J('IMPORT_COMPARE_PREFLIGHT.json')['new_ledger_modules']==[] and set(J('IMPORT_COMPARE_AFTER.json')['new_ledger_modules'])==set(own)
tc=M['toolchain'];assert tc==V['toolchain']==B('accepted_objects/lean/lean-toolchain').decode().strip()=='leanprover/lean4:v4.19.0'
keys=[]
for m,r in rows.items():
 sp=r['source'];op=r['olean'];tp=op.removesuffix('.olean')+'.trace'
 assert sp in fm and op in fm and tp in fm,m
 assert fm[sp]['sha256']==r['source_sha256']==V['source_modules_sha256'][m],m
 for d in r['imports']:
  if d.startswith('P196.'):assert d in rows,(m,d)
 for p in r['associated_files']:assert p in fm,(m,p)
 h=hashlib.sha256();h.update(tc.encode());h.update(B('accepted_objects/'+op));h.update(B('accepted_objects/'+tp));k=h.hexdigest()
 assert k==r['official_replay_key'],m
 if m in oldrows:
  oldrow=oldrows[m]
  assert {a:b for a,b in r.items() if a!='replay_scope'}=={a:b for a,b in oldrow.items() if a!='replay_scope'} and REST['keys'][m]==k,m
  expected_scope='EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT' if oldrow['replay_scope']=='EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH' else oldrow['replay_scope']
  assert r['replay_scope']==expected_scope,m
  for p in set([sp,op,tp]+r['associated_files']):
   assert fm[p]==oldfm[p] and ix['accepted_objects/'+p]['sha256']==ix['original/accepted_objects/'+p]['sha256'],p
 else:
  e=own[m];b=B('accepted_objects/'+sp)
  assert r['source_sha256']==e['sha256'] and len(b)==e['bytes'],m
  assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==e['git_blob'],m
  assert k==V['phases']['kernel_replay']['accepted_module_keys'][m]==L[m],m
 keys.append(dict(module=m,key=k,source_sha256=r['source_sha256'],replay_scope=r['replay_scope'],new_selected=m in own))
for n,t in [('acceptance_receipt.json','acceptance_receipt.json'),('verification.json','round_0001/verification.json'),('source_receipt.json','round_0001/source_receipt.json'),('verification_exit.json','round_0001/verification_exit.json'),('IMPORT_RESTORE.json','IMPORT_RESTORE.json'),('IMPORT_COMPARE_AFTER.json','IMPORT_COMPARE_AFTER.json')]:
 assert B('accepted_objects/receipts/'+n)==B(t),n
for k in ['new_build','new_kernel_replay','new_native_query','new_axiom_audit','ledger_entries_created_or_modified']:assert M[k] is False,k
(O/'ALL_352_REPLAY_KEYS.json').write_text(json.dumps(keys,indent=2,sort_keys=True)+'\n')
d=dict(status='PASS_SCHEMA2_EXPORT_AND_OLD_CUSTODY',completed_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),prior_original_members=8311,export_files=2828,export_modules=352,old_modules=345,required_old_imports=110,new_modules=7,raw_ledger_before=237,raw_ledger_after=244,old_bytes_modes_and_ledger_unchanged=True,all352_same_object_keys_recomputed=True,export_manifest_sha256=ix['accepted_objects/FILE_MANIFEST.json']['sha256'],export_manifest_bytes=ix['accepted_objects/FILE_MANIFEST.json']['bytes'],retained_code_or_Lean_executed=False)
(O/'AUDIT_B.json').write_text(json.dumps(d,indent=2,sort_keys=True)+'\n');print(json.dumps(d),flush=True)
