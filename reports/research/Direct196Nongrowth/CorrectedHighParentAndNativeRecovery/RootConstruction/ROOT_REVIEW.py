import pathlib,json,hashlib,re,os,ast,time
r=pathlib.Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115')
def pin(p):
 b=pathlib.Path(p).read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
d=json.loads((r/'INPUT.json').read_text());p=json.loads((r/'PLAN.json').read_text())
source=pathlib.Path(p['selected']['source']['path']).read_text();audit=pathlib.Path(p['selected']['audit']['path']).read_text()
run=(r/'RUN.py').read_text();guard=(r/'GUARD.py').read_text()
inv=json.loads((r/'RUNNER_REPAIR.json').read_text());back=run
for e in reversed(inv['edits']):assert back.count(e['new'])==1;back=back.replace(e['new'],e['old'])
checks={
'exact_selected_source':pin(p['selected']['source']['path'])['git_blob']=='a2e4ded01946fe6d85672b1ab6a62d5462d2222d',
'exact_unchanged_audit':pin(p['selected']['audit']['path'])['git_blob']=='242da7b318bcabde262f0c917341011f8aa90804',
'literal_source_audit':d['source']==source and d['audit']==audit,
'no_sorry_admit_axiom_native_decide':not re.search(r'\b(sorry|admit|axiom|native_decide)\b',source),
'two_full_examples':len(re.findall(r'^example ',audit,re.M))==2,
'two_axiom_queries':len(re.findall(r'^#print axioms ',audit,re.M))==2,
'exact_O_dependency_result':p['accepted_dependency']['accepted_key']['result_git_blob']=='8232a2980fbae98358f496e13a72e2dae85fbd28',
'exact_O_dependency_object':p['accepted_dependency']['object']['git_blob']=='4defa4fb0dce693b4974866093f9a8a48f9cc567',
'three_existing_dependencies_only':len(p['accepted_closure'])==3,
'no_provider_execution':p['accepted_provider_execution']==0,
'runner_exact_inverse':back==(r/'metadata-history/runner-v1/RUN.py').read_text(),
'child_receipt_before_wait':run.index('write(ROOT/("CHILD_"+str(i+1)+"_STARTED.json")')<run.index('code=proc.wait(timeout=max(0.001,cap-'),
'pgid_recorded': 'event["pgid"]=os.getpgid(proc.pid)' in run,
'exception_group_cleanup':'except BaseException as exc:' in run and 'cleanup_child_group(proc)' in run,
'unconditional_failure_group_kill':'try: os.killpg(proc.pid,signal.SIGKILL)' in run,
'guard_active_lease_window':'p["claim"].get("status")=="active"' in guard and '+305000<p["claim"]["expiresAt"]' in guard,
'actual_current_claim':p['claim']==d['claim'] and p['claim']['agentNumber']==370 and p['claim']['status']=='active' and p['claim']['fence']==1 and int(time.time()*1000)+305000<p['claim']['expiresAt'],
'fixed_new_budget':p['bounds']=={'cumulative_active_seconds':300,'replay_seconds':120},
'guard_resources':'resource.RLIMIT_AS,(8589934592,8589934592)' in guard and 'os.sched_setaffinity' in guard,
'strict_axiom_whitelist':'set(values)<={"propext","Classical.choice","Quot.sound"}' in guard,
'no_prior_native':not (r/'RESULT.json').exists() and not (r/'NATIVE_ATTEMPT_STARTED.json').exists(),
'disabled_activation':json.loads((r/'ACTIVATION.json').read_text())['enabled'] is False}
ast.parse(run);ast.parse(guard)
assert all(checks.values()),checks
manual=[
'Raw public full6 retains q,N,Admissible,width5,nongrowth,and the complete five-column disjunction.',
'Canonical public full12 retains n,t,positive seed,age1,and the supplied canonical p,o,P,O rows. It invokes the previously accepted O nongrowth supplier with those exact rows.',
'Both width5 and full transition map are retained, together with all ordinary and reflected carry results; tail8 is correlated with P4=13/back5=1, tail9 with P4=14/back5=0.',
'R0 false tail9 helper is rejected before native; the private x<=18 repair is supplied from the unchanged Admissible premise. Neither public statement nor audit changed.',
'Runner change is confined to durable child receipts and managed group cleanup. Existing post-exit stage/cumulative/replay limits remain. No unconditional termination or total-cost bound is claimed after host/controller destruction.',
'Exact original runner, plan, input, materialization, disabled activation, and guard are preserved before the successor. This review author is370 and native operator remains387.']
o={'schema':'root370-P-high-parent-first-native-review-v1','status':'PASS_CONCRETE_STATIC_REVIEW','reviewer':370,'operator':387,'source':p['selected']['source'],'audit':p['selected']['audit'],'plan':pin(r/'PLAN.json'),'input':pin(r/'INPUT.json'),'runner':pin(r/'RUN.py'),'guard':pin(r/'GUARD.py'),'claim':p['claim'],'checks':checks,'manual_findings':manual,'full_arities':[6,12],'author_report':'ae17f0153db1bd63d66ffdb10388aa10dbb592ff','native_calls':0,'mathematical_status':'SOURCE_ONLY_UNCOMPILED_PENDING_FIRST_NATIVE'}
with (r/'ROOT_REVIEW.json').open('x') as f:json.dump(o,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
names=['INPUT.json','MATERIALIZATION.json','PLAN.json','RUN.py','GUARD.py','RUNNER_REPAIR.json','ROOT_REVIEW.json','ACTIVATION.json']
print(json.dumps([{'name':n,'pin':pin(r/n),'raw':(r/n).read_text()} for n in names]))
