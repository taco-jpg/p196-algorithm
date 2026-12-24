#!/usr/bin/env python3
"""Bind original failed Fifth2/6 evidence and copy genuine partial products. No native proof invocation."""
from pathlib import Path
import argparse,hashlib,json,re,zipfile
ap=argparse.ArgumentParser();ap.add_argument('--artifact',type=Path,required=True);ap.add_argument('--provider',type=Path,required=True);ap.add_argument('--job-log',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args()
a.output.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
checks=[]
def ck(name,ok):
 assert ok,name
 checks.append(name)
raw=a.artifact.read_bytes();ck('original ZIP bytes',len(raw)==525532);ck('original ZIP SHA256',sha(raw)=='9c3cff0ab8b710dbe19ac2b1dd2a3fc0cde9bdd7a5e3d1a6833977f8f17ca195')
z=zipfile.ZipFile(a.artifact);ck('original ZIP CRC',z.testzip() is None);ck('all58 original members',len(z.infolist())==58);ck('unique original paths',len(set(z.namelist()))==58)
def get(s):
 matches=[n for n in z.namelist() if n==s or n.endswith('/'+s)];ck('unique '+s,len(matches)==1);return z.read(matches[0]),matches[0]
def j(s):return json.loads(get(s)[0])
root='p196-algorithm/p196-algorithm/';packet='research/checkpoints/serotine10-fifth-six-native-20261224/'
report=j('r10-fifth-six-evidence/verification.json');freeze=j(packet+'frozen-gate.json')
before=j('r10-fifth-six-evidence/before.json');after=j('r10-fifth-six-evidence/after-original-inputs.json')
ledger_raw,ledger_member=get('lean/.lake/kernel-replay-ok.json');ledger=json.loads(ledger_raw)
source='52bc12d3b4c27c938ae6cc0d9f12dee2be9cb88b'
ck('actual source commit',report['source_commit']==source==before['source_commit']==after['source_commit'])
ck('unchanged original canonical verifier',report['verification_script_sha256']==freeze['unchanged_verifier_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9')
ck('pinned Lean4.19',report['toolchain']=='leanprover/lean4:v4.19.0')
ck('original overall failure',report['status']=='failed' and report['errors']==['lake build failed'])
ck('actual build failed return1',report['phases']['build']['status']=='failed' and report['phases']['build']['returncode']==1)
ck('rule checks passed',report['phases']['rules']=={'errors':[],'status':'passed'})
ck('no later canonical replay/audit phase',set(report['phases'])=={'rules','build'})
ck('31 original selected modules',len(report['requested_build_modules'])==freeze['module_count']==31)
ck('original169 project endpoints',freeze['endpoint_count']==169)
ck('exact two new targets and six endpoints',len(freeze['new_modules'])==2 and len(freeze['new_endpoints'])==6)
ck('44 original product sets preserved by actual checker',len(before['inherited_product_sets'])==44 and before['inherited_product_sets']==after['inherited_product_sets'])
ck('both original before-after byte check statuses passed',before['status']==after['status']=='passed')
ck('before-after checker no native or ledger mutation',before['native_commands_by_checker']==after['native_commands_by_checker']==0 and before['ledger_modified_by_checker']==after['ledger_modified_by_checker']==False)
oldledger,_=get(packet+'original-kernel-replay-ok.json');ck('original29-key ledger byte-identical',oldledger==ledger_raw and len(ledger)==29 and len(ledger_raw)==3516 and sha(ledger_raw)==freeze['original_ledger_sha256']=='7e35bdbef9ff31cf0b9b0ea90f9143e1e365c4ec2b5de573a447b7f78f1ccf68')
for m,p in freeze['new_modules'].items():
 src,_=get(p['source_path']);snap,_=get(p['snapshot'])
 ck('original source/snapshot '+m,src==snap and sha(src)==p['source_sha256'] and len(src)==p['source_bytes'])
 ck('no accepted replay key '+m,m not in ledger)
 audit,_=get(packet+'audits/'+m.split('.')[-1]+'.lean.txt')
 ck('original full3 audit '+m,sha(audit)==p['original_audit_sha256'])
audit,_=get(freeze['intended_audit']['snapshot']);ck('original full6 audit retained',sha(audit)==freeze['intended_audit']['source_sha256'] and len(re.findall(rb'^example',audit,re.M))==6)
lake,lake_member=get('r17-full-lake-build.log');ck('complete original Lake log76563B',len(lake)==76563)
report_raw,report_member=get('r10-fifth-six-evidence/verification.json');ck('complete original report814121B',len(report_raw)==814121)
text=lake.decode()
for line in [108,109]:
 ck('actual Q9 omega diagnostic line'+str(line),f'Incoming10176NineFifth.lean:{line}:27: omega could not prove the goal:' in text)
ck('failed Q9 object absent',root+'lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/Incoming10176NineFifth.olean' not in z.namelist())
m='P196.Actual196NongrowthAdjacency.Incoming10176SeventeenFifth';stem=m.replace('.','/')
ck('actual Q17 Built message','Built '+m in text)
ck('Q17 no reported source error',not re.search(r'error:.*Incoming10176SeventeenFifth\.lean',text))
pairs=re.findall(r"'("+re.escape(m)+r"\.[^']+)' depends on axioms:\s*\[([^]]*)\]",text,re.S)
compile_axioms={n:[x.strip() for x in ax.split(',') if x.strip()] for n,ax in pairs}
ck('Q17 original compiler printed three permitted axiom lists',len(compile_axioms)==3 and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in compile_axioms.values()))
rels=['lean/'+stem+'.lean']+['lean/.lake/build/lib/lean/'+stem+s for s in ['.ilean','.ilean.hash','.olean','.olean.hash','.trace']]+['lean/.lake/build/ir/'+stem+s for s in ['.c','.c.hash']]
ck('exact eight original partial source/products',len(rels)==8)
products={};contents={}
for rel in rels:
 b,member=get(rel);contents[rel]=b;products[rel]={'original_member':member,'bytes':len(b),'sha256':sha(b)}
obj=contents['lean/.lake/build/lib/lean/'+stem+'.olean'];trace=contents['lean/.lake/build/lib/lean/'+stem+'.trace']
ck('original Q17 object249072B',len(obj)==249072 and sha(obj)=='5a197d60ccf2fd004f9960024d6c291572567d828bb72b31374f94da7022e696')
ck('original Q17 trace1684B',len(trace)==1684 and sha(trace)=='f18258212d4b36e8ec31341973bda6f66caf1174ba79a0f34ced3d6010a0efa1')
provider=json.loads(a.provider.read_bytes());artifact=next(x for x in provider['artifacts']['artifacts'] if x['id']==17808361589);job=next(x for x in provider['jobs']['jobs'] if x['id']==159764639173)
ck('independent provider source/run/artifact',artifact['workflow_run']['head_sha']==source and artifact['workflow_run']['id']==51683585321 and artifact['size_in_bytes']==len(raw) and artifact['digest']=='sha256:'+sha(raw))
ck('independent provider failed job',job['run_id']==51683585321 and job['status']=='completed' and job['conclusion']=='failure')
ck('full intended-type step was skipped',next(x for x in job['steps'] if x['number']==9)['conclusion']=='skipped')
with zipfile.ZipFile(a.output/'partial-q17-original-products.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as out:
 for rel,b in sorted(contents.items()):
  info=zipfile.ZipInfo(rel,date_time=(2026,12,24,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
  out.writestr(info,b)
partial=(a.output/'partial-q17-original-products.zip').read_bytes()
with zipfile.ZipFile(a.output/'partial-q17-original-products.zip') as p:
 ck('portable exact eight paths',set(p.namelist())==set(contents))
 for rel,b in contents.items():ck('portable byte equality '+rel,p.read(rel)==b)
inventory={x.filename:{'bytes':x.file_size,'sha256':sha(z.read(x))} for x in z.infolist()}
(a.output/'original-member-inventory.json').write_text(json.dumps({'archive_bytes':len(raw),'archive_sha256':sha(raw),'archive_git_blob':git(raw),'members':inventory,'member_count':len(inventory)},indent=2,sort_keys=True)+'\n')
mapping={'verification.json':'r10-fifth-six-evidence/verification.json','verification-original.log':'r10-fifth-six-evidence/verification-original.log','full-lake-build.log':'r17-full-lake-build.log','lake-build-invocations.jsonl':'r17-lake-build-invocations.jsonl','before.json':'r10-fifth-six-evidence/before.json','after-original-inputs.json':'r10-fifth-six-evidence/after-original-inputs.json','restore-receipt.json':'r10-fifth-six-reuse/restore-receipt.json','original-kernel-replay-ok.json':'lean/.lake/kernel-replay-ok.json','native-start.json':'r10-fifth-six-native-start.json','original-frozen-gate.json':packet+'frozen-gate.json','ImportedTypes.lean.txt':packet+'ImportedTypes.lean.txt','sources/Incoming10176NineFifth.lean.txt':packet+'sources/Incoming10176NineFifth.lean.txt','sources/Incoming10176SeventeenFifth.lean.txt':packet+'sources/Incoming10176SeventeenFifth.lean.txt','audits/Incoming10176NineFifth.lean.txt':packet+'audits/Incoming10176NineFifth.lean.txt','audits/Incoming10176SeventeenFifth.lean.txt':packet+'audits/Incoming10176SeventeenFifth.lean.txt'}
loose={}
for dest,suffix in mapping.items():
 b,member=get(suffix);p=a.output/dest;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);loose[dest]={'original_member':member,'bytes':len(b),'sha256':sha(b)}
job_raw=a.job_log.read_bytes();(a.output/'original-job.log').write_bytes(job_raw)
manifest={'status':'COMPILED_PARTIAL_PRODUCTS_ONLY_NOT_ACCEPTED','source_commit':source,'run_id':51683585321,'job_id':159764639173,'artifact_id':17808361589,'original_archive_sha256':sha(raw),'original_archive_bytes':len(raw),'archive_sha256':sha(partial),'archive_bytes':len(partial),'git_blob':git(partial),'files':products,'module':m,'source_sha256':sha(contents['lean/'+stem+'.lean']),'object_sha256':sha(obj),'trace_sha256':sha(trace),'canonical_replay_key':None,'official_replay_completed':False,'full_intended_type_audit_completed':False,'ledger_modified':False,'native_commands_by_packager':0}
(a.output/'partial-q17-products-manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
receipt={'status':'ORIGINAL_FAILURE_BOUND_WITH_GENUINE_PARTIAL_Q17_PRODUCTS','source_commit':source,'run_id':51683585321,'job_id':159764639173,'artifact_id':17808361589,'archive_bytes':len(raw),'archive_sha256':sha(raw),'archive_git_blob':git(raw),'members':58,'failed_build_returncode':1,'source_errors':[{'module':'Incoming10176NineFifth','line':108,'kind':'omega'},{'module':'Incoming10176NineFifth','line':109,'kind':'omega'}],'old_product_sets':44,'old_before_after_equal':True,'old_ledger_entries':29,'old_ledger_sha256':sha(ledger_raw),'new_accepted_modules':0,'new_canonical_replay_keys':0,'official_replay_completed':False,'full6_intended_audit_completed':False,'partial_q17':manifest,'compile_only_q17_axioms':compile_axioms,'raw_loose_files':loose,'original_job_log_sha256':sha(job_raw),'original_job_log_bytes':len(job_raw),'assertion_count':len(checks),'checks':checks,'native_invocations_by_binder':0,'warning':'Q9 diagnostic sorryAx is rejected; Q17 compiled bytes are not official replay/type-audit acceptance. Existing imported-object bytes are credited to original before/after checker, not rehashed from this limited artifact.'}
(a.output/'failure-binding.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':receipt['status'],'assertions':len(checks),'partial_archive_bytes':len(partial),'partial_archive_sha256':sha(partial),'partial_archive_git_blob':git(partial),'new_accepted_modules':0,'native_invocations':0}))
