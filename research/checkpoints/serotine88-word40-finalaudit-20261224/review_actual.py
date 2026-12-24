#!/usr/bin/env python3
import pathlib, json, hashlib, re, zipfile
root=pathlib.Path(__file__).resolve().parent
p=root/'extracted'
checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def check(name,ok):
    checks.append({'check':name,'passed':bool(ok)})
    if not ok:raise AssertionError(name)
def read(n):return (p/n).read_bytes()
def js(n):return json.loads(read(n))
run=json.loads((root/'github_runs.json').read_text())['workflow_runs']
job=json.loads((root/'github_jobs.json').read_text())['jobs']
art=json.loads((root/'github_artifacts.json').read_text())['artifacts']
check('one first-attempt exact-source successful run',len(run)==1 and run[0]['id']==51675599017 and run[0]['run_attempt']==1 and run[0]['head_sha']=='5b4529fbf59b900c9fbb9fc08de9dd00cdd3e258' and run[0]['conclusion']=='success')
check('one actual successful job',len(job)==1 and job[0]['id']==159738279001 and job[0]['conclusion']=='success')
check('one correct artifact',len(art)==1 and art[0]['id']==17805210148)
raw=(root/'original_artifact.zip').read_bytes()
check('exact original artifact bytes',len(raw)==17511573 and sha(raw)=='fb268ffea7dfa4233a432d66da381cc7fc7e079e0fc8330376e11a3cbbdc97e7')
with zipfile.ZipFile(root/'original_artifact.zip') as z:
    check('72 unique original members',len(z.namelist())==72==len(set(z.namelist())))
    for n in z.namelist():check('raw member '+n,z.read(n)==read(n))
r=js('result.json'); a=js('imported-audit.json'); m=js('manifest.json')
b=js('audit-only-before-bindings.json'); e=js('audit-only-after-bindings.json')
check('actual success predicate',r['status']=='PASSED_FINAL40_EXPECTED_CONTRACTS_AND_AXIOMS' and r['failure'] is None)
check('one native process and stage',r['native_processes_started']==r['stages']==1)
for k in ['producer_compilations','producer_replays','dependency_compilations','dependency_replays']:check(k+' zero',r[k]==0)
check('original196 unresolved',r['original_decimal_196_status']=='UNDECIDED' and r['canonical_integration'] is False)
check('exact source',r['carrier_commit']=='5b4529fbf59b900c9fbb9fc08de9dd00cdd3e258')
for name,pin in {
'manifest.json':'54854a6dd09c267d2e55a0f7a999bef107c77b7e37b0187f38a4d0f00107ef95',
'gate.py':'ecd0b80abbd9f952a483a542dca86ccc3667e50a7a44714f1c4de663b4db2709',
'workflow.yml.txt':'18e48208410f3c7e08c20141089a9555990b071291258f71636a51d609b0ecde',
'ImportedAudit.lean.txt':'ee93e8a6593a4c6c1708dcfc2b0d0726783fcc75cd1811a7b64ff3520346eed0',
'WordImportedTypeAudit.explicit.contracts.json':'c61195b673a8eb8ccc0d4e8ca526c99450dd475cc72872a1c989c5ecce407975'
}.items():check('frozen '+name,sha(read(name))==pin)
check('strict native command',a['command'][1:]==['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true','ImportedAudit.lean'])
check('passed actual process',a['exit_code']==0 and a['status']=='PASSED' and a['timed_out'] is False and a['error_class'] is None)
check('resource scope',len(a['cpu_affinity'])==1 and a['policy']['memory_bytes']==2147483648 and a['policy']['threads']==1 and a['policy']['stage_wall_seconds']==30 and 0<a['seconds']<30)
log=read('logs/imported-audit.log');text=log.decode()
check('actual log binding',sha(log)==a['log_sha256']=='6dba9f43439433331674bea9af95866f2eb6b772747533082f5b36cde4de2741')
check('no error or warning diagnostics',not re.search(r'(?im)^.*\b(?:error|warning):',text))
axioms={k:[s.strip() for s in v.split(',') if s.strip()] for k,v in re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]$",text,re.M)}
types=re.findall(r'^@?(P196\.[A-Za-z0-9_.]+)\s*:',text,re.M)
expected=r['audit_scope']
check('exact40 actual axioms',len(axioms)==40 and set(axioms)==set(expected) and axioms==r['imported_axioms'])
check('exact40 full type displays',len(types)==40 and types==expected)
for name,ax in axioms.items():check('allowed axioms '+name,set(ax)<={'propext','Classical.choice','Quot.sound'})
aud=read('ImportedAudit.lean.txt').decode()
check('40 full expected-type examples',len(re.findall(r'^example\b',aud,re.M))==40)
check('one process across bound interval',b['native_processes_started']==0 and e['native_processes_started']==1)
check('audit unchanged across interval',b['audit_sha256']==e['audit_sha256']==sha(read('ImportedAudit.lean.txt')))
check('all13 unchanged source/object pairs',len(b['source_hashes'])==len(b['object_hashes'])==13 and b['source_hashes']==e['source_hashes']==a['source_hashes'] and b['object_hashes']==e['object_hashes']==a['prior_objects'])
check('exact declared object inventory',b['object_hashes']==dict(r['dependency_objects'],**r['target_objects']))
old=root.parent/'word_run_51667777737/original_artifact.zip'
check('retained exact prior failed artifact',read('prior-word40/51667777737/original-artifact.zip')==old.read_bytes() and sha(old.read_bytes())=='f8ddf2fa7516b4a256b57b501f19cefa0d689573d2b043158e239e985f1b6567')
with zipfile.ZipFile(old) as z:
    for module,objsha in b['object_hashes'].items():
        on='objects/'+module.replace('.','/')+'.olean'
        sn='sources/'+module.replace('.','/')+'.lean.txt'
        check('actual object '+module,sha(read(on))==objsha and z.read(on)==read(on))
        check('actual source '+module,sha(read(sn))==b['source_hashes'][module] and z.read(sn)==read(sn))
    passed=[]
    for n in z.namelist():
        if re.fullmatch(r'0[1-4]-(?:compile|replay|imported-audit)\.json',n):
            q=json.loads(z.read(n));check('original passed stage '+n,q['exit_code']==0 and q['status']=='PASSED');passed.append(n)
    check('12 passed producer stages retained',len(passed)==12)
    check('original final failure remains',json.loads(z.read('imported-audit.json'))['exit_code']==1)
    for n in ['dependencies/nat12.zip','dependencies/own.zip','dependencies/root7.tar.gz']:check('original dependency archive '+n,read(n)==z.read(n))
check('four original producer credits retained',len(r['reused_targets'])==4 and r['original_verification_owner']==75)
review={
'status':'PASS_ACTUAL_FINAL40_AUDIT','run':51675599017,'job':159738279001,'artifact':17805210148,
'source_commit':r['carrier_commit'],'raw_artifact':{'bytes':len(raw),'sha256':sha(raw),'members':72},
'actual_command':a['command'],'actual_cwd':a['cwd'],'seconds':a['seconds'],
'actual_result_sha256':sha(read('result.json')),'actual_receipt_sha256':sha(read('imported-audit.json')),
'actual_log_sha256':sha(log),'checks':checks,'checks_passed':len(checks),
'new_native_processes':1,'new_producer_compiles':0,'new_producer_replays':0,
'old_source_object_pairs':13,'original_passed_producer_stages':12,
'full_expected_type_examples':40,'actual_axiom_reports':40,'actual_full_type_displays':40,
'verified_implication':'UInt64 feasibility equals Nat feasibility under the stated base, prefix-bound, initial-cell and legal-frame premises. The same concrete finite continuation is retained.',
'remaining_obligations':['LoadedTables11 compilation','DFS16 compilation','WordDFS7 compilation','Physical9 canonical carry bridge','actual196 finite-window instantiation','justified no-wrap/coverage premises where used'],
'historical_qualification':'Original Norm compile omitted warningAsError; no stricter historical compile is claimed.',
'original_decimal196_status':'UNDECIDED','canonical_integration':False
}
out=root/'PARENT_REVIEW.json';out.write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({k:v for k,v in review.items() if k!='checks'},indent=2))
print('PARENT_REVIEW_SHA256',sha(out.read_bytes()))

