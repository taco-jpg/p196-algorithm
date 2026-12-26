from pathlib import Path
import ast,hashlib,json,shutil
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
D=B/'source_repairs51/ten_forty_replay_completion'
H=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def ck(label,value):
    assert value,label
    checks.append({'check':label,'passed':True})
s=(D/'complete_unfinished_replay.py').read_text()
cbytes=(D/'inputs.json').read_bytes();c=json.loads(cbytes)
ck('exact frozen wrapper',H(s.encode())=='52ff35f03200cd10ddeed70d6aaf7c1f428ceccd31c64be31febacce04bdf25a')
ck('exact actual config including preserved LF serialization',H(cbytes)=='6f6fe732a164490be5d8bb16106bd673d294e85e5905ac15f69abc3e79b03a81')
t=ast.parse(s)
calls=[n for n in ast.walk(t) if isinstance(n,ast.Call)]
render=lambda n:ast.unparse(n)
runs=[n for n in calls if render(n.func)=='b.subprocess.run']
ck('only one subprocess launch site',len(runs)==1)
ck('no builder build call',not any(isinstance(n.func,ast.Attribute) and n.func.attr=='build' for n in calls))
ck('no Popen shell system eval or exec path',not any(render(n.func).split('.')[-1] in {'Popen','system','eval','exec','check_call','check_output'} for n in calls))
kw={x.arg:render(x.value) for x in runs[0].keywords}
ck('same checker resource invocation',kw=={'cwd':'b.ROOT','env':'b.ENV','stdout':'f','stderr':'b.subprocess.STDOUT','preexec_fn':'b.limits','timeout':'1200'})
ck('only same target checker command',"command = [str(b.CHECKER), c['module']]" in s)
ck('fresh sibling output and no overlap',"assert not os.path.lexists(out)" in s and "root not in out.parents and out not in root.parents" in s)
ck('reject symlink and noncanonical path',"os.path.normpath(str(p)) == str(p)" in s and "all(not q.is_symlink()" in s)
ck('disable pinned builder argv loop before import',s.index("sys.argv = ['replay_completion.py']")<s.index("spec.loader.exec_module(b)"))
ck('no original build/result/latest writes',"root/'original_result.json').write" not in s and "verification/'latest.json').write" not in s)
ck('recheck every bound original before success',"for path, row in before.items()" in s and s.index("for path, row in before.items()")<s.index("record['passed'] = True"))
ck('explicit two-record join',all(x in s for x in ["'original_compile_receipt_sha256'","'replay_receipt_sha256'","'original_gate_completion_claim':False","'accepted_core_updated':False"]))
ck('no fake first-ever checker assertion',c['history']['original_checker_step_may_have_started'] and not c['history']['original_checker_completion_record_available'])
receipt_path=Path(c['original_receipt']);rb=receipt_path.read_bytes();r=json.loads(rb)
ck('original incomplete receipt exact',H(rb)==c['original_receipt_sha256'] and r['passed'] is False and len(r['steps'])==1)
ck('one successful original compilation',r['steps'][0]['name']=='compile' and r['steps'][0]['exit_code']==0 and r['source_unchanged'] is True)
cb=Path(c['compile_log']).read_bytes()
ck('exact original compile stdout',H(cb)==c['compile_log_sha256'])
import re
ma=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",cb.decode())
ax={n:[x.strip() for x in a.split(',') if x.strip()] for n,a in ma}
ck('three exact original in-module audits',len(ma)==3 and list(ax)==c['endpoints'] and ax==c['expected_axioms'])
eb=Path(c['original_empty_replay_log']).read_bytes()
ck('original replay log remains empty unqualified history',eb==b'' and H(eb)==c['original_empty_replay_log_sha256'])
ctx=Path(c['accepted_context']).read_bytes()
ck('exact original555 context',H(ctx)==c['accepted_context_sha256'] and json.loads(ctx)['count']==555)
ck('original229 accepted dependency names',len(json.loads(ctx)['closure'])==229)
builder=Path(c['builder']).read_bytes()
ck('unchanged trusted builder',H(builder)==c['builder_sha256'])
bt=ast.parse(builder)
lim=next(n for n in bt.body if isinstance(n,ast.FunctionDef) and n.name=='limits')
ls=ast.get_source_segment(builder.decode(),lim)
ck('unchanged 8GiB1200s resource caps','8 * 1024**3' in ls and '(1200, 1200)' in ls)
ck('runtime binaries are pinned, not executed',c['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and c['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
ck('target object hash remains the originally reported compile output',c['object_sha256']==r['olean_sha256']=='1378dd7bbe167fbb9e7b7e6f84b68274ed54ab1c10f0de5ebdda23b69c8c89cb')
ck('no output attempt exists',not Path(c['output_root']).exists())
E=D/'evidence';E.mkdir(exist_ok=False)
files=[
('original_compile_receipt.json',c['original_receipt'],c['original_receipt_sha256']),
('original_compile.log',c['compile_log'],c['compile_log_sha256']),
('original_incomplete_replay.log',c['original_empty_replay_log'],c['original_empty_replay_log_sha256']),
('original_source.lean',c['source_snapshot'],c['source_sha256']),
('original_context.json',c['accepted_context'],c['accepted_context_sha256']),
('original_wrapper.py',c['original_wrapper'],c['original_wrapper_sha256']),
('source_peer.json',c['source_peer'],c['source_peer_sha256']),
('root_adoption.json',c['root_adoption'],c['root_adoption_sha256']),
('trusted_build.py',c['builder'],c['builder_sha256']),
('runtime_binding.json',c['runtime_binding'],c['runtime_binding_sha256']),
('accepted555_review.json',c['execution_review'],c['execution_review_sha256'])]
pins=[]
for name,path,expected in files:
    b=Path(path).read_bytes();ck('exact evidence '+name,H(b)==expected)
    (E/name).write_bytes(b);pins.append({'path':'evidence/'+name,'original_path':path,'bytes':len(b),'sha256':H(b)})
out={'status':'PASS_SOURCE_AST_AND_METADATA_ONLY','checks':checks,'checks_passed':len(checks),
     'wrapper_sha256':H(s.encode()),'config_sha256':H(cbytes),'input_evidence':pins,
     'wrapper_imported':False,'wrapper_called':False,'builder_imported':False,'compiler_calls':0,
     'checker_calls':0,'accepted_proof_calls':0,'object_reads_in_this_validation':0,
     'original_evidence_mutations':0}
(D/'source_validation.json').write_text(json.dumps(out,indent=2)+'\n')
review={'schema':'p196-unfinished-same-object-replay-source-review/v1',
 'status':'PASS_SOURCE_ONLY_REQUIRES_ROOT_INDEPENDENT_REVIEW_AND_SOLE_EXECUTION',
 'wrapper_sha256':H(s.encode()),'config_sha256':H(cbytes),
 'original_compile_receipt_sha256':c['original_receipt_sha256'],'original_object_sha256':c['object_sha256'],
 'actual_original_accepted_count':555,'current_exclusion_core_count':559,'accepted_imports':229,
 'findings':[
 'The original receipt records successful compilation only. An existing empty checker log is preserved; it does not establish whether a prior checker process began or completed.',
 'The continuation cannot compile. It calls only the same pinned official checker on the same target module/object, using the original555 directory and229 exact imported source/object pairs.',
 'The pinned builder exposes limits, atomic_json and sha but no separate run function. Its single-step subprocess logging is reproduced exactly; build() is never called, and its top-level argv loop is disabled before import.',
 'One fresh sibling output directory prevents silent repeat execution. Canonical paths, symlink rejection, source/object/tool/receipt pins and full before/after input identities block changed evidence.',
 'The three axiom audits are parsed from the exact original compile stdout. No new imported or in-module audit invocation is claimed.',
 'The original failed/incomplete receipt, logs, source/object modes, latest marker and original_result location are not modified.',
 'A successful checker result produces a distinct joined_result.json referencing the original compilation receipt and new replay receipt. It never manufactures a completed original gate or extends the accepted core automatically.'
 ],
 'native_status':'NOT_EXECUTED_BY_AUTHOR','original47335_status':'TRANSPORT_UNRECOVERABLE_NO_COMPLETED_REPLAY_RECEIPT',
 'invocation':['python3','-B',str(D/'complete_unfinished_replay.py')],
 'fresh_output':c['output_root'],'cpu_slot':8,'wall_seconds':1200,'address_space_bytes':8*1024**3,
 'checks_passed':len(checks),'source_validation_sha256':H((D/'source_validation.json').read_bytes()),
 'compiler_calls':0,'checker_calls':0,'previous_acceptance_reruns':0}
(D/'review.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'review':str(D/'review.json'),'review_sha256':H((D/'review.json').read_bytes()),'validation_sha256':review['source_validation_sha256'],'checks':len(checks),'wrapper_sha256':H(s.encode()),'config_sha256':H(cbytes)}))
