#!/usr/bin/env python3
"""Read-only original byte and source-delta review; no subject execution."""
from pathlib import Path
import hashlib, json, re
S=Path('/workspace/scratch/41adaf5a294f/loop_cut_official_scope_preparation_0001')
O=Path('/workspace/scratch/41adaf5a294f/frontier_loop_cut_scope_review_f6974d12')
checks=[]
def need(name, ok):
    checks.append({'name':name,'pass':ok is True})
    if ok is not True: raise RuntimeError(name)
def raw(p): return (S/p).read_bytes()
def obj(p): return json.loads(raw(p))
def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def edits(a,b,d,n):
    need('operation count', d['operation_count']==len(d['edits'])==n)
    need('parent raw hash', sha(a.encode())==d['parent_sha256'])
    s=a
    for i,e in enumerate(d['edits']):
        need('before '+str(i),sha(s.encode())==e['before_sha256'])
        pos=[m.start() for m in re.finditer(re.escape(e['old']),s)]
        need('original offsets '+str(i),pos==e['offsets'] and len(pos)==e['count'])
        s=s.replace(e['old'],e['new'])
        need('after '+str(i),sha(s.encode())==e['after_sha256'])
    need('whole forward bytes',s==b)
    for i,e in reversed(list(enumerate(d['edits']))):
        need('inverse after '+str(i),sha(s.encode())==e['after_sha256'])
        delta=len(e['new'])-len(e['old'])
        for p in reversed([p+j*delta for j,p in enumerate(e['offsets'])]):
            need('inverse text '+str(i),s[p:p+len(e['new'])]==e['new'])
            s=s[:p]+e['old']+s[p+len(e['new']):]
        need('inverse before '+str(i),sha(s.encode())==e['before_sha256'])
    need('whole inverse bytes',s==a)
    need('derived raw hash',sha(b.encode())==d['derived_sha256'])
def function(s,name):
    matches=list(re.finditer(r'^def '+re.escape(name)+r'\(',s,re.M))
    need('unique helper '+name,len(matches)==1)
    start=matches[0].start()
    stop=re.search(r'^(?:def |if __name__)',s[matches[0].end():],re.M)
    return s[start:matches[0].end()+stop.start() if stop else len(s)]

remote=json.loads((O/'remote_readback.json').read_bytes())
rows={x['path']:x for x in remote['tree']['tree'] if x['type']=='blob'}
manifest=obj('manifest.json')
need('immutable scope',remote['commit']=='f6974d12e81766dfb701dd20e6a061e74788c34e')
need('complete26 scoped identities',remote['tree']['truncated'] is False and len(rows)==26)
need('manifest exact scope',{x['path'] for x in manifest['files']}|{'manifest.json'}==set(rows))
for p,x in rows.items():
    b=raw(p); need('remote raw '+p,git(b)==x['sha'] and len(b)==x['size'])
for x in manifest['files']:
    b=raw(x['path']);need('manifest '+x['path'],sha(b)==x['sha256'] and git(b)==x['git_blob'] and len(b)==x['bytes'])
for p,x in remote['raw'].items():
    need('full provider bytes '+p,x['content'].encode()==raw(p) and x['sha']==git(raw(p)))
scope=raw('source_scope.py.inc').decode()
wrapper=raw('run_first_replay.py.template').decode()
oldscope=raw('history/accepted_depth/source_scope.py.inc').decode()
oldwrapper=raw('history/accepted_depth/run_first_replay.py.template').decode()
pr=obj('history/accepted_depth/root_source_review.json')
need('accepted parent scope',sha(oldscope.encode())==pr['scope_sha256']=='3776f782cdd61ad471a24321918e182ba8b316875dba6429f0f99eff31b746b5')
need('accepted parent wrapper',sha(oldwrapper.encode())==pr['wrapper_template_sha256']=='2373cd0ff44eed254cc717b1171f5b67a0a1c8f17bcd5dcdeb2f0149352ed6b2')
edits(oldscope,scope,obj('scope_derivation.json'),14)
edits(oldwrapper,wrapper,obj('wrapper_derivation.json'),11)
for name in ['need','sha','write','_audit','protected']:
    need('unchanged helper '+name,function(wrapper,name)==function(oldwrapper,name))
need('same helper6060',raw('replay_owned_module.py')==raw('history/accepted_depth/replay_owned_module.py') and sha(raw('replay_owned_module.py'))=='6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c')
need('scope embedded once',wrapper.count(scope)==1)
need('one plan placeholder',wrapper.count('__ACTUAL_PLAN_SHA__')==1)
need('unbound refusal before helper',wrapper.index("need(re.fullmatch(r'[0-9a-f]{64}', PLAN_SHA)")<wrapper.index('spec.loader.exec_module(helper)'))
contract=obj('source_contract.json');request=obj('review_request.json')
target=contract['target'];ep=obj('references/harness/endpoint_plan.json')
inventory=obj('references/harness/import_inventory.json')
source=raw('references/ProfileReachLoopCut.lean.txt')
need('unchanged exact source',sha(source)==target['source_sha256']==request['source_sha256']=='1767052ae9ce89aff2455ccf0497bbbc27c08650adda9a09bafcc9bb114bf69f' and len(source)==3167)
need('sole module',target['module']==ep['module']==inventory['module']=='P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut')
need('one endpoint',target['endpoints']==ep['endpoints']==['reachable_cut_seed_or_incoming'] and target['endpoint_count']==ep['endpoint_count']==1)
need('namespace',target['namespace']==ep['namespace']=='Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.ReachDepth.LoopCut')
need('qualified endpoint',target['qualified_endpoints']==[target['namespace']+'.reachable_cut_seed_or_incoming'])
need('endpoint plan hash',sha(raw('references/harness/endpoint_plan.json'))==contract['source_endpoint_plan_sha256']==contract['published_endpoint_plan_sha256'])
need('inventory hash',sha(raw('references/harness/import_inventory.json'))==contract['inventory_sha256'])
need('sole direct Depth import',ep['direct_imports']==['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth'])
need('80/81 scope',inventory['accepted_dependency_modules']==80 and inventory['prospective_total_module_closure']==81 and len(inventory['modules'])==80)

depth=obj('references/proofs/depth/primary.json')
official=obj('references/proofs/depth/official.json')
invocation=obj('references/proofs/depth/invocation.json')
need('accepted Depth primary',sha(raw('references/proofs/depth/primary.json'))=='df0d4cd3df0df952bf8005004ec6c8793e8e9788ac6937ed1d84ca893319d4cb' and depth['status']=='PASS')
need('accepted Depth1/8',depth['module_count']==depth['fresh_kernel_replays']==1 and depth['fresh_endpoint_audits']==8 and depth['incomplete_modules']==0)
need('original Depth receipt',sha(raw('references/proofs/depth/official.json'))==inventory['depth_official_receipt_sha256'] and official['status']=='PASS')
need('original Depth invocation',sha(raw('references/proofs/depth/invocation.json'))==inventory['depth_invocation_sha256'] and invocation['status']=='PASS')
need('Root Depth acceptance',sha(raw('references/proofs/depth/independent_review.json'))==inventory['depth_independent_acceptance_sha256']=='6868fe41f29054369d537bf7f082864923da9bf8e368fecbd92e74f322ca4480')
accepted=dict(depth['accepted_module_pins'])
need('original79 intact',len(accepted)==79)
for row in depth['modules']:
    need('Depth disjoint target',row['module'] not in accepted and row['module']==ep['direct_imports'][0])
    accepted[row['module']]={'source':row['source_sha256'],'object':row['object_sha256']}
actual={}
for row in inventory['modules']:
    need('unique import '+row['module'],row['module'] not in actual)
    actual[row['module']]={'source':row['source_sha256'],'object':row['object_sha256']}
    need('exact import '+row['module'],actual[row['module']]==accepted[row['module']])
    stem='anchored_successor_normalization/native/lean/'+row['module'].replace('.','/')
    need('typed import paths '+row['module'],row['source']==stem+'.lean' and row['object']==stem+'.olean' and row['source_bytes']>0 and row['object_bytes']>=64)
need('whole accepted union',actual==accepted and len(actual)==80)
need('target not accepted import',target['module'] not in actual)
need('no new Rank or CutExactness target',not any(x.endswith('.ProfileRankExactness') or x.endswith('.ProfileCutExactness') for x in actual))
compiled=obj('references/original_compilation/compiled_only_report.json')
validation=obj('references/original_compilation/metadata_validation_summary.json')
need('original compiled-only report',sha(raw('references/original_compilation/compiled_only_report.json'))==validation['compiled_only_report_sha256']=='8a4985a1912275c389d34a1bc1d7dff9064ed3d1180b02fd79e3b4cd82e8f4f2')
need('genuine one-source scope',compiled['status']=='COMPILED_ONLY_OFFICIAL_PENDING' and compiled['module']==target['module'] and compiled['source_sha256']==target['source_sha256'])
need('actual object receipt linked',compiled['object_sha256']==contract['current_actual_object']['sha256'] and compiled['object_bytes']==contract['current_actual_object']['bytes']==182928 and compiled['compile_receipt_sha256']==contract['current_actual_compile_fields']['receipt_sha256'])
need('actual original scope',compiled['accepted_dependencies']==80 and len(compiled['complete_closure'])==81 and compiled['actual_compile_protection_entries']==1041 and compiled['official_replays']==compiled['fresh_imported_axiom_audits']==0)
need('unchanged old inputs',compiled['old_inputs_unchanged'] is True and compiled['old_import_compiles']==compiled['old_proof_replays']==0)
need('READY isolated',contract['original_READY']['path'].startswith('profile_reach_loop_cut/first_compile/hosted_runtime/') and contract['future_official_runtime']=='profile_reach_loop_cut/first_compile/hosted_official_runtime')
need('actual gate deliberately unbound',contract['root_compiled_acceptance'] is None and contract['current_actual_plan'] is None and contract['actual_plan_bound'] is False and contract['full_acceptance'] is False)
need('one future target only',contract['allowed_future_targets']==['ProfileReachLoopCut'] and contract['source_recompile'] is False and contract['forbidden_old_replays'] is True)
need('original Lean version literal',"toolchain/lean-4.19.0-linux" in wrapper and "toolchain/lean-1.19.0" not in wrapper)
need('preserved first invocation guards',"need(not list(history.glob('attempt_*'))" in wrapper and "need(not invocation.exists()" in wrapper)
need('strict ordered axiom boundary',"ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}" in wrapper and "need(order == endpoints" in wrapper)
need('same resource limits',"rec['address_space_limit_bytes'] == 8*1024**3" in wrapper and "rec['timeout_per_step'] == 1200" in wrapper)
need('source review status',request['required_status']=='PASS_PROFILE_REACH_LOOP_CUT_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE')
need('inert proof fields',request['actual_plan_bound'] is False and request['proof_calls']==manifest['proof_calls']==0)
record={
 'schema':'p196-frontier-loop-cut-official-scope-template-review-v1',
 'status':'PASS_PROFILE_REACH_LOOP_CUT_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE',
 'reviewed_commit':remote['commit'],'prefix':remote['prefix'],
 'scope_sha256':sha(scope.encode()),'template_sha256':sha(wrapper.encode()),
 'wrapper_template_sha256':sha(wrapper.encode()),
 'helper_sha256':sha(raw('replay_owned_module.py')),'source_sha256':sha(source),
 'source_contract_sha256':sha(raw('source_contract.json')),'manifest_sha256':sha(raw('manifest.json')),
 'endpoint_plan_sha256':sha(raw('references/harness/endpoint_plan.json')),
 'inventory_sha256':sha(raw('references/harness/import_inventory.json')),
 'module_count':1,'endpoint_count':1,'accepted_dependency_modules':80,'complete_closure_modules':81,
 'actual_plan_bound':False,'proof_calls':0,'metadata_checks':len(checks),'all_checks_pass':all(x['pass'] for x in checks),
 'exact_scope_edits':14,'exact_wrapper_edits':11,
 'unchanged_functions':['need','sha','write','_audit','protected'],'helper_unchanged':True,
 'raw_remote_files':4,'remote_identities':26,
 'original_compiled_preservation_commit':contract['current_actual_compile_fields']['preservation_commit'],
 'original_compiled_receipt_sha256':compiled['compile_receipt_sha256'],
 'original_object_sha256':compiled['object_sha256'],'original_object_bytes':compiled['object_bytes'],
 'root_compiled_only_acceptance':'SEPARATE_REQUIRED_INPUT',
 'findings':[
  'Exactly 14 scope and 11 wrapper edits bind the new single endpoint and add the accepted Depth module to the unchanged 79-module chain.',
  'All 80 source/object identities equal the accepted Depth closure. The target is outside the accepted import set, with all 160 source/object paths protected.',
  'The five inherited helper functions and helper6060 remain byte-exact. Original object/receipt linkage, first-invocation refusal, ordered fresh audit, strict limits and complete protection checks remain unchanged.',
  'The actual plan placeholder remains unresolved. Original compiled-only acceptance, populated execution review and isolated runtime restoration remain separate later boundaries. No official acceptance is inferred.'
 ],
 'Python_AST_calls':0,'scope_function_calls':0,'wrapper_calls':0,'restoration_calls':0,
 'compiler_calls':0,'checker_calls':0,'old_proof_replays':0,'original_log_reads':0,'archive_calls':0,
 'controls':0,'native_queries':0,'P196':'UNRESOLVED'}
O.mkdir(parents=True,exist_ok=True)
(O/'checks.json').write_text(json.dumps({'checks':checks},indent=2)+'\n')
(O/'independent_review.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'status':record['status'],'checks':len(checks),'review_sha256':sha((O/'independent_review.json').read_bytes())}))

