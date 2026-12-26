from pathlib import Path
import json,hashlib,zipfile,base64,collections,stat,os
R=Path('/home/agent/root_eight17_original_51869784267');A=Path('/home/agent/root_eight17_activation');P=R/'publication';checks=[]
def need(x,s):
 checks.append({'check':s,'pass':bool(x)})
 if not x:raise AssertionError(s)
def sha(b):return hashlib.sha256(b).hexdigest()
def info(b):return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def enc(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
M=json.loads((R/'ORIGINAL_METADATA.json').read_text());L=json.loads((R/'LIBRARY_RECEIPT.json').read_text());archive=R/L['file_name'];outer=archive.read_bytes();need(len(outer)==5687775 and sha(outer)=='b42ffe10678bc4a1c9c4eca744532184e24037a5775a0584e2626308e907ab4b','exact once-acquired outer archive')
with zipfile.ZipFile(archive) as z0:
 need(z0.testzip() is None and len(z0.namelist())==1,'complete single outer member and CRC');inner=z0.read(z0.namelist()[0])
import io
z=zipfile.ZipFile(io.BytesIO(inner));names=z.namelist();need(z.testzip() is None and len(names)==len(set(names)) and all(not n.startswith('/') and '..' not in Path(n).parts for n in names),'all inner CRCs, unique safe members')
NR='r64-eight17-native';BR='r64-eight17-bootstrap';mn=NR+'-export-manifest.json';manifest=json.loads(z.read(mn));members=manifest['members'];need(set(names)==set(members)|{mn} and not manifest['omitted_regular_files'],'complete export inventory without omitted payloads')
inventory=[]
for n,meta in members.items():
 b=z.read(n);need(info(b)['bytes']==meta['bytes'] and sha(b)==meta['sha256'],'complete original member '+n);inventory.append({'path':n,**info(b),'original_zip_mode':stat.S_IMODE(z.getinfo(n).external_attr>>16)})
boot={n[len(BR)+1:]:z.read(n) for n in names if n.startswith(BR+'/')};local={str(p.relative_to(A)):p for p in A.rglob('*') if p.is_file()};need(len(boot)==703 and set(boot)==set(local),'complete703 activated bootstrap body inventory')
for n,b in boot.items():need(b==local[n].read_bytes(),'exact frozen activated bootstrap '+n)
pins=json.loads(boot['gate_pins.json']);need(pins['enabled'] and len(pins['files'])==702 and pins['activation_blockers']==[],'exact operative final pins')
for n,h in pins['files'].items():need(sha(boot[n])==h,'operative bootstrap pin '+n)
review=json.loads(boot['INDEPENDENT_CONTROL_REVIEW.json']);need(review['status']=='PASS_EIGHT17_42_SOURCE_CONTROL_REVIEW_INACTIVE' and review['approved_immutable_input_sha256']=={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'},'genuine complete immutable independent approval')
need(M['run']['id']==51869784267 and M['run']['head_sha']=='5ae80b43f2885007bfafbd15722bfb9da6222f18' and M['run']['run_attempt']==1 and M['run']['conclusion']=='failure' and M['jobs']['jobs'][0]['id']==160363944556 and M['artifacts']['artifacts'][0]['id']==17881296179,'exact original run/job/artifact identities')
rn=NR+'/evidence/run.json';r=json.loads(z.read(rn));need(r['status']=='failed' and r['source_commit']==M['run']['head_sha'] and r['pins_sha256']==sha(boot['gate_pins.json']) and r['scope']=={'accepted_inputs':42,'new_modules':1,'new_endpoints':1,'native_stages':3},'exact failed new scope and head')
need(r['targets']==[] and r['native_processes_started']==1 and len(r['stages'])==1 and r['old_source_compilations']==r['old_replays']==r['canonical_key_updates']==0 and r['canonical_activation'] is False,'one failed new compile; no accepted target, old proof process or canonical mutation')
s=r['stages'][0];need(s['stage']=='compile' and s['status']=='failed' and s['returncode']==-6 and abs(s['seconds']-11.697065072000015)<1e-8,'exact original compile failure')
lb=z.read(NR+'/evidence/'+s['log']);need(lb==b'\nStack overflow detected. Aborting.\n' and sha(lb)==s['log_sha256'],'full sparse diagnostic; no theorem localization')
need(not any(n.startswith(NR+'/objects/') for n in names),'no produced new object')
for label,p in [('stage',s['postcheck']),('latest',r['latest_postcheck'])]:
 need(p['status']=='passed' and p['accepted_import_count']==p['actual_link_count']==42 and p['restored_objects']=={'status':'passed','count':42} and not p['failures'] and not p['mode_failures'],'original complete42 source/object/link/mode guards '+label)
 rr=p['runtime'];need(rr['status']=='passed' and rr['actual_entries']==5151 and rr['declared_records']==5145 and not rr['missing'] and not rr['extra'] and not rr['changed'] and rr['expected_records_sha256']==rr['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229','complete original runtime guards '+label)
p=r['failure_postcheck'];need(p['status']=='passed' and p['accepted_import_count']==p['actual_link_count']==42 and not p['failures'] and not p['new_object_hashes'],'actual separate failure helper guard')
need(r['failure_import_modes']=={'status':'passed'},'actual separate failure mode guard')
rr=r['failure_runtime_postcheck'];need(rr['status']=='passed' and rr['actual_entries']==5151 and rr['declared_records']==5145 and not rr['missing'] and not rr['extra'] and not rr['changed'] and rr['expected_records_sha256']==rr['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229','actual separate failure runtime guard')
runtime=json.loads(boot['runtime_manifest.json'])['files'];by={x['path']:x for x in runtime};need(len(by)==5145 and sha(json.dumps(by,sort_keys=True,separators=(',',':')).encode())=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229','independent declared runtime identity recomputation')
t=pins['targets'][0];sm=NR+'/lean/'+t['module'].replace('.','/')+'.lean';am=NR+'/lean/Audits/'+t['module'].split('.')[-1]+'.lean';need(z.read(sm)==boot[t['source_file']] and sha(z.read(sm))==t['source_sha256'] and z.read(am)==boot[t['audit_file']] and sha(z.read(am))==t['audit_sha256'],'exact complete original source and full audit inputs')
need(r['accepted_import_count']==42 and len(r['accepted_import_snapshot'])==len(r['accepted_import_links'])==42,'all42 exact recorded input objects and links')
im=json.loads(boot['accepted_imports.json'])
for x in im['imports']:
 n=x['module'].replace('.','/');b=z.read(NR+'/evidence/imports/'+n+'.lean');need(len(b)==x['source']['bytes'] and sha(b)==x['source']['sha256'] and r['accepted_import_snapshot'][n+'.olean']==x['object']['sha256'] and r['accepted_import_links'][n+'.olean']['object_sha256']==x['object']['sha256'],'entire accepted source and recorded object/link '+x['module'])
log=(R/'ORIGINAL_JOB.log').read_bytes();need(len(log)==371152 and sha(log)=='dbeb4d24a7928b31a5034c2a6beea3c4cfd83046a436101f68cf3b2c7a824677','entire once-acquired original job log')
frames=[]
for line in log.decode().splitlines():
 if 'P196_EVIDENCE_JSON ' in line:
  tail=line.split('P196_EVIDENCE_JSON ',1)[1]
  if tail.startswith('{'):frames.append(json.loads(tail))
comp=[f for f in frames if f['kind']=='complete'];need(len(comp)==1,'one complete original projection transport record');comp=comp[0];fr=[f for f in frames if f['kind']=='file'];chunks=[f for f in frames if f['kind']=='chunk']
need(comp['transport_complete'] is True and comp['recorded_job_status']=='failure' and comp['native_acceptance_claimed'] is False and comp['original_inner_archive']=={'bytes':len(inner),'sha256':sha(inner)},'original partial projection binds sealed failure archive without acceptance claim')
for row in fr:
 cs=sorted([c for c in chunks if c['path']==row['path']],key=lambda c:c['index']);need(len(cs)==row['chunks']==max(1,(row['bytes']+24575)//24576) and [c['index'] for c in cs]==list(range(len(cs))),'ordered chunk inventory '+row['path']);out=[]
 for c in cs:
  bb=base64.b64decode(c['base64'],validate=True);need(len(bb)==c['bytes'] and sha(bb)==c['sha256'] and c['offset']==c['index']*24576,'each exact chunk '+row['path']);out.append(bb)
 bb=b''.join(out);need(bb==z.read(row['path']) and len(bb)==row['bytes'] and sha(bb)==row['sha256'],'entire projected original file '+row['path'])
need(all(n not in names for n in comp['missing_files']) and comp['extractor_network_requests']==comp['native_proof_processes']==0,'honest absent object/replay/audit; no projection proof execution')
need(L['library_file_id']=='libfile_1cb9b7cfa16481918a4c1f5b58a08bcf' and L['current_version_number']==0 and os.getxattr(archive,'user.library-file-id').decode()==L['library_file_id'],'durable exact Library original identity')
files={}
for n in [rn,mn,sm,am,NR+'/evidence/'+s['log'],NR+'-controller.log',BR+'.log','runtime-evidence/job_outcomes.json']:
 files['original/'+n]=z.read(n)
for n in ['ORIGINAL_METADATA.json','LIBRARY_RECEIPT.json','ORIGINAL_JOB.log']:files[n]=(R/n).read_bytes()
outcome={'schema':1,'status':'FAILED_ORIGINAL_COMPILE_STACK_OVERFLOW','P196_status':'UNDECIDED','run':51869784267,'job':160363944556,'attempt':1,'head':M['run']['head_sha'],'scope':r['scope'],'failure':r['failure'],'stage':s,'accepted_endpoints':[],'exact_diagnostic':lb.decode(),'faulting_theorem':'UNKNOWN; the original log provides no localization.','all42_original_input_guards_passed':True,'all5151_original_runtime_guards_passed':True,'original_log':info(log),'outer':info(outer),'inner':info(inner),'library_file_id':L['library_file_id'],'bootstrap_bodies':703,'manifest_payloads':len(members),'zip_members':len(names),'projection_files':len(fr),'projection_chunks':len(chunks),'original_provider_log_acquisitions':1,'original_provider_artifact_acquisitions':1,'verifier_native_processes':0,'verifier_original_provider_requests':0,'new_object_present':False,'future_repair':'A source-only structural repair may be reviewed; no source diagnosis or retry acceptance is asserted.'}
files['OUTCOME.json']=enc(outcome);files['ORIGINAL_BINDINGS.json']=enc({'schema':1,'status':'PASS_DATA_ONLY_FAILED_ORIGINAL_CUSTODY','checks':checks,'archive_inventory':inventory,'projection':comp,'bootstrap':{n:info(b) for n,b in boot.items()},'accepted_scope':'NONE'});files['verify_original_failure.py']=Path(__file__).read_bytes();files['README.md']=b'# Eight17 original failure\n\nThe one original new compilation aborted with stack overflow. No endpoint or object was accepted. The exact log does not localize the failing theorem. All original42 input and5151 runtime guards passed; full source/audit/bootstrap identities are preserved. Subsequent repairs must preserve this failed original.\n'
for hp in (R/'verifier_history').iterdir():files['verifier_history/'+hp.name]=hp.read_bytes()
need(not P.exists(),'new publication directory');P.mkdir()
for n,b in files.items():p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
rows=[{'path':n,**info(b)} for n,b in sorted(files.items())];(R/'PUBLICATION_ROWS.json').write_bytes(enc(rows));(R/'VERIFICATION_SUMMARY.json').write_bytes(enc({'checks':len(checks),'files':len(rows),'bytes':sum(x['bytes'] for x in rows),'manifest_payloads':len(members),'zip_members':len(names),'projection_files':len(fr),'projection_chunks':len(chunks)}));print((R/'VERIFICATION_SUMMARY.json').read_text())
