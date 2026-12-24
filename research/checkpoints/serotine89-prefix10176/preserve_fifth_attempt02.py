from pathlib import Path
import copy,hashlib,json,zipfile,difflib
root=Path('research/checkpoints/serotine89-prefix10176')
dest=root/'fifth-chain-attempt02'; dest.mkdir(parents=True,exist_ok=True)
sourcedir=root/'7114-fifth-chain'; attempts=sourcedir/'attempts/compile02'; attempts.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
b=Path('/tmp/r89-fifth-attempt02.zip').read_bytes()
assert len(b)==12425513 and sha(b)=='f88c8007e9f0cf7a8058fc84fa220292c613533eb7340f4627e62015a518b921'
with zipfile.ZipFile('/tmp/r89-fifth-attempt02.zip') as z:
 names=z.namelist();assert len(names)==len(set(names))==103 and z.testzip() is None
 raw={n:z.read(n) for n in names}
 result=json.loads(raw['result.json']);assert result['status']=='FAILED' and result['source_commit']=='fad19d32f4d73a397df634fa790185202bbb4504'
 bindings=json.loads(raw['artifact-bindings.json']);assert all(sha(raw[n])==h for n,h in bindings['files'].items())
 assert result['new_compiles']==result['new_replays']==result['new_imported_audits']==0
 assert result['old_dependency_compiles']==result['old_dependency_replays']==0
 compile=json.loads(raw['01-FifthChain7114/compile.json']);assert compile['returncode']==1
 for stream in ['stdout','stderr']:
  stream_bytes=raw['01-FifthChain7114/compile.'+stream+'.log'];assert sha(stream_bytes)==compile[stream]['sha256'] and len(stream_bytes)==compile[stream]['bytes']
 original=raw['work/sources/P196/Prefix10176/FifthChain7114.lean']
 assert sha(original)=='f5dbb97b11d07ca25908bc6fbb3819b4e4de4e98cfc8e2ad0c9bebaf23eff256'
 assert original==(sourcedir/'FifthChain7114.lean.txt').read_bytes()
 selected=[n for n in names if not n.startswith('packet/') and not n.startswith('work/module-objects/')]
 for n in selected:
  p=dest/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw[n])
 (dest/'original-plan.json').write_bytes(raw['packet/plan.json'])
 (dest/'original-source-freeze.json').write_bytes(raw['packet/source-freeze.json'])
 (attempts/'FifthChain7114.original.lean.txt').write_bytes(original)
 (attempts/'compile.stdout.log').write_bytes(raw['01-FifthChain7114/compile.stdout.log'])
 portable=dest/'attempt-evidence.zip'
 with zipfile.ZipFile(portable,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as out:
  for n in selected:out.writestr(copy.copy(z.getinfo(n)),raw[n])
 pd=portable.read_bytes()
 manifest={'status':'FAILED_COMPILE_NOT_ACCEPTED','source_commit':result['source_commit'],'run_id':51682089419,'job_id':159759747564,'artifact_id':17807017706,'original_bytes':len(b),'original_sha256':sha(b),'original_members':len(names),'portable_members':len(selected),'portable_bytes':len(pd),'portable_sha256':sha(pd),'portable_git_blob':blob(pd),'members':[{'path':n,'bytes':len(raw[n]),'sha256':sha(raw[n]),'portable':n in selected,'omission_basis':None if n in selected else 'Unchanged original packet/dependency retained by immutable producing candidate and original artifact.'} for n in names]}
 (dest/'original-artifact-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
 text=original.decode();assert text.count('all_goals simp_all')==3
 repaired=text.replace('all_goals simp_all','all_goals omega')
 assert len(list(difflib.unified_diff(text.splitlines(),repaired.splitlines())))>0
 rb=repaired.encode();(sourcedir/'FifthChain7114.lean.txt').write_bytes(rb)
 (attempts/'bounded-omega.patch').write_text('\n'.join(difflib.unified_diff(text.splitlines(),repaired.splitlines(),fromfile='FifthChain7114.original.lean.txt',tofile='FifthChain7114.lean.txt'))+'\n')
 gate=root/'fifth-chain-gate'
 plan=json.loads((gate/'plan.json').read_text());freeze=json.loads((gate/'source-freeze.json').read_text())
 assert plan['modules'][0]['source']['sha256']==sha(original)
 pin=dict(plan['modules'][0]['source']);pin.update(bytes=len(rb),sha256=sha(rb),git_blob=blob(rb))
 plan['modules'][0]['source']=pin;freeze['source']=pin
 (gate/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');(gate/'source-freeze.json').write_text(json.dumps(freeze,indent=2)+'\n')
 review={'status':'NARROW_THREE_TACTIC_REPLACEMENTS_REVIEWED_NATIVE_REQUIRED','original_source_sha256':sha(original),'repaired_source':pin,'replacements':3,'exact_transformation':'all_goals simp_all -> all_goals omega','finite_case_split_and_every_other_byte_unchanged':text.replace('all_goals simp_all','all_goals omega')==repaired,'public_type_unchanged':text.split('theorem physical_fifth_chain_correlations',1)[1].split(' := by',1)[0]==repaired.split('theorem physical_fifth_chain_correlations',1)[1].split(' := by',1)[0],'audit_sha256':sha((sourcedir/'FifthChain7114.expected-audit.lean.txt').read_bytes()),'original_raw_compile_stdout_sha256':sha(raw['01-FifthChain7114/compile.stdout.log']),'original_compile_returncode':compile['returncode'],'original_compile_seconds':compile['seconds'],'options_resources_controller_imports_unchanged':True,'native_invocations_by_this_script':0,'plan_sha256':sha((gate/'plan.json').read_bytes()),'source_freeze_sha256':sha((gate/'source-freeze.json').read_bytes()),'scope':{'modules':1,'endpoints':1,'accepted_imports':5,'original_selected_members':62}}
 (dest/'retry-review.json').write_text(json.dumps(review,indent=2)+'\n')
 print(json.dumps({'manifest':{k:v for k,v in manifest.items() if k!='members'},'repair':review}))

