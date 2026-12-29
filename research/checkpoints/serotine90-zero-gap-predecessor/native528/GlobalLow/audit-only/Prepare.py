from pathlib import Path
import json,hashlib
R=Path('/workspace/scratch/0650993c5835');D=R/'.root-epsilon-native';p=D/'terminal-global-fourth-low-original-palindrome-v1'
def ident(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def named(q):return {'path':str(q),'identity':ident(q.read_bytes())}
r=json.loads((p/'RESULT.json').read_text());m=json.loads((D/'GlobalLow528Plan.json').read_text())
assert r['status']=='FAILED_OR_INTERRUPTED' and len(r['stages'])==3
assert all(x['returncode']==0 for x in r['stages'][:2]) and r['stages'][2]['returncode']==1 and not r['stages'][2].get('timeout',False)
for k in ['source','audit','object']:assert ident(Path(r[k]['path']).read_bytes())==r[k]['identity']
providers=[]
for x in m['accepted_new_modules']:
 q=Path(x['receipt_path']);assert json.loads(q.read_text())['status']=='PASS';providers.append({**x,'receipt_identity':ident(q.read_bytes())})
audit=named(D/'GlobalLowFixed528Audit.lean');command=list(r['stages'][2]['command']);command[-1]=audit['path']
s={'schema':'p196.namespace-audit-only-plan.v1','module':r['module'],'attempt':'global-low-namespace-full-audit-only-v2','publication_base':'af8d1ffb6ca886efd994f180d695b0024347378b','original_result':named(p/'RESULT.json'),'original_plan':named(D/'GlobalLow528Plan.json'),'original_written_plan':named(p/'PLAN.json'),'source':r['source'],'object':r['object'],'original_audit':r['audit'],'audit':audit,'exact_original_audit_command':r['stages'][2]['command'],'exact_audit_command':command,'exact_cwd':str(p/'src'),'original_lib':str(p/'lib'),'accepted_provider_receipts':providers,'limits':{'cpu_seconds':180,'wall_seconds':210,'address_space_bytes':8589934592},'failure_guard':{'returncode':1,'timeout':False},'namespace_patch':{'kind':'EXACT_SINGLE_OPEN_NAMESPACE','before':'open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge\n','after':'open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization\n'},'baseline_driver':named(D/'run_new_module_reuse_imports_v3.py'),'completed_stage_repeats':0,'source_compile_invocations':0,'official_replay_invocations':0,'new_audit_stages':1,'automatic_retry':False,'rationale':'Original source and unchanged official same-object checker passed. Repair only the missing namespace in the entire original expanded audit, then run only that remaining gate with identical scope and limits.'}
q=D/'GlobalLowAuditResume528Plan.json';q.write_text(json.dumps(s,indent=2)+'\n');print(json.dumps({'plan':named(q),'object':r['object']['identity'],'providers':len(providers)}))
