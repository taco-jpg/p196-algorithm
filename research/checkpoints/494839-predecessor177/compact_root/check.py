from pathlib import Path
import ast, hashlib, json
P=Path('/workspace/scratch/494839441414/frontier_free65_edge_resume_preparation')
O=Path('/dev/shm/root_free65_compact_review'); checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)})
 if not v: raise AssertionError(n)
def pin(b):
 if isinstance(b,str): b=b.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def rd(n): return (P/n).read_text()
def js(n): return json.loads(rd(n))
def filepin(p):
 z=p.stat().st_size;g=hashlib.sha1(b'blob '+str(z).encode()+b'\0');s=hashlib.sha256();n=0
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''): g.update(b);s.update(b);n+=len(b)
 return {'git_blob':g.hexdigest(),'bytes':n,'sha256':s.hexdigest()}
def blocks(t):
 ls=t.splitlines(keepends=True);out={}
 def visit(ns,p=''):
  for n in ns:
   if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef)):
    k=p+n.name;out[k]=''.join(ls[n.lineno-1:n.end_lineno]);visit(n.body,k+'.')
 visit(ast.parse(t).body);return out
def constant(t,k):
 for n in ast.parse(t).body:
  if isinstance(n,ast.Assign) and any(isinstance(x,ast.Name) and x.id==k for x in n.targets): return ast.literal_eval(n.value)
 raise KeyError(k)
def inverse(n,a,b):
 d=js(n);ck(n+' prior whole',pin(a)==d['before']);ck(n+' current whole',pin(b)==d['after'])
 for i,e in enumerate(d['edits']):
  ck(n+' old interval '+str(i),a[e['old_start']:e['old_end']]==e['old']);ck(n+' new interval '+str(i),b[e['new_start']:e['new_end']]==e['new'])
 f=a
 for e in reversed(d['edits']): f=f[:e['old_start']]+e['new']+f[e['old_end']:]
 ck(n+' whole forward',f==b);f=b
 for e in reversed(d['edits']): f=f[:e['new_start']]+e['old']+f[e['new_end']:]
 ck(n+' whole inverse',f==a)
w=rd('continue_free65_edges.py');r=rd('run_once.py');ow=rd('history/extract_free65_edges.py');orr=rd('history/run_once.py')
b=js('BINDINGS.json');bd=js('BOUNDARY.json');api=js('COMPLETE_PYTHON_API.json');progress=js('PROGRESS_BOUNDARY.json')
ck('whole current worker',pin(w)==b['worker']==bd['worker']==api['worker']);ck('whole current runner',pin(r)==b['runner']==bd['runner']==api['runner'])
ck('binding full identity',pin(rd('BINDINGS.json'))==bd['bindings']);ck('inert controls',b['ready'] is False and bd['ready'] is False)
inverse('WORKER_WHOLE_INVERSE.json',ow,w);inverse('RUNNER_WHOLE_INVERSE.json',orr,r)
for label,t in [('worker',w),('runner',r)]:
 actual=blocks(t);decls=api[label+'_blocks'];ck(label+' AST completeness',set(actual)=={x['name'] for x in decls})
 for x in decls:
  ck(label+' body '+x['name'],actual[x['name']]==x['full']);ck(label+' interval '+x['name'],t[x['start_character']:x['end_character']]==x['full']);ck(label+' hash '+x['name'],pin(x['full'])==x['pin'])
wb=blocks(w);ob=blocks(ow)
for n in ['decimal_exit','fixed_two_edges','mask_segments','merge_completed','negative_at','full_state']: ck('unchanged mathematical block '+n,wb[n]==ob[n])
for label,new,old in [('worker',wb,ob),('runner',blocks(r),blocks(orr))]:
 for n in api['unchanged_'+label+'_blocks']: ck('unchanged '+label+' '+n,new[n]==old[n])
retain=wb['retain_previous_records'];names={n.func.id for n in ast.walk(ast.parse(retain)) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name)}
ck('no old scalar calls',not {'decimal_exit','fixed_two_edges','extract'}&names)
ck('all old streams authenticated',all("session.lines('"+n+"', "+str(c)+")" in retain for n,c in [('prior_nodes',141284),('prior_branches',282568),('prior_providers',9990)]))
ex=wb['extract'];skip=ex.index('if key in old_nodes or key in old_provider_done:');calc=ex.index('equations = fixed_two_edges(')
ck('old skip precedes sole scalar call',skip<calc and ex.count('fixed_two_edges(')==1 and 'continue' in ex[skip:calc]);ck('progress loaded before new work',ex.index('retain_previous_records(')<skip)
ck('all old requests skipped',"session.counts['old_requests_skipped_without_scalar_evaluation'] == len(old_nodes) + len(old_provider_done)" in ex)
ck('both new branches required',"session.counts['links'] == 2 * session.counts['nodes'] == 2 * complete_new_pairs" in ex)
ck('terminal65 not asserted negative','require(not new_rows[65] and not old_rows[65]' in ex)
ck('unknown retained','UNRESOLVED_NO_NEGATIVE_CLAIM' in ex and "'no_negative_claim': True" in ex)
ck('shorter providers explicit','EXPLICIT_SHORTER_FINITE_PROVIDER_OBLIGATION' in ex)
ck('compact provider row locator',"saved['entry_ordinal']" in wb['compact_provider'] and "saved.get('tested_bit')" in wb['compact_provider'])
lim=constant(w,'LIMITS');ck('exact all limits',lim==b['limits']==bd['limits'])
ck('wall output memory caps',lim['worker_wall_seconds']==110 and lim['host_wall_seconds']==120 and lim['aggregate_output_bytes']==268435456 and lim['address_space_bytes']==2147483648)
ck('fresh node branch caps',lim['nodes']==250000 and lim['links']==500000);ck('explicit input caps',lim['input_file_bytes']==268435456 and lim['input_total_bytes']==536870912)
ck('receipt reserve',"LIMITS['aggregate_output_bytes'] - 262144" in wb['Session.output'])
ck('partial lines rejected',"raw.endswith(b'\\n')" in wb['Session.lines']);ck('stream hash completed',"observed == desc['pin']" in wb['Session.lines'])
oldb=js('history/BINDINGS.json');ck('same14 mathematical inputs',len(oldb['inputs'])==14 and all(b['inputs'][k]==v for k,v in oldb['inputs'].items()))
ck('19 fixed inputs',len(b['inputs'])==19 and set(b['inputs'])==set(constant(w,'META_KEYS'))|set(constant(w,'STREAM_KEYS')));ck('boundary input map',b['inputs']==bd['inputs'])
total=0
for k,v in b['inputs'].items():
 p=Path(v['path']);ck('canonical input '+k,p.is_file() and not p.is_symlink() and p.resolve()==p);ck('whole input '+k,filepin(p)==v['pin']);total+=v['pin']['bytes']
ck('319750597 input bytes',total==319750597==bd['authenticated_input_bytes'])
host=json.loads(Path(b['inputs']['priorHost']['path']).read_text());ins=json.loads(Path(b['inputs']['priorInspection']['path']).read_text())
ck('original failure preserved',host['status']=='ORIGINAL_BYTES_RETAINED_NOT_ADOPTED' and host['termination']=='AGGREGATE_OUTPUT_LIMIT')
ck('141284 complete old sources',ins['complete_node_records']==141284==ins['both_branch_records_retained']);ck('282568 old branches',ins['complete_branch_records']==282568==progress['original_branch_records'])
ck('18245 pending',ins['pending_requested_states']==18245==progress['original_pending_requests']);ck('no unfinished old pairs',ins['incomplete_source_obligations']==[] and progress['incomplete_source_pairs']==0)
ck('activation absent',not (P/'ACTIVATION.json').exists());ck('fresh output and host',not Path(b['output']).exists() and not Path(b['host_output']).exists())
ck('one child no retry',r.count('subprocess.Popen(')==1 and "'no_retry': True" in r)
ck('host caps exact',constant(r,'TOTAL_OUTPUT')==268435456 and constant(r,'WALL')==120 and constant(r,'ADDRESS_SPACE')==2147483648)
out={'schema':'p196-root-free65-compact-control-review-v1','status':'PASS_SOURCE_CONTROL_NOT_INVOKED','worker':pin(w),'runner':pin(r),'checks':checks,'counts':{'checks':len(checks),'input_files':19,'input_bytes':total,'prior_nodes':141284,'prior_branches':282568,'pending_requests':18245},'actions':{'worker_calls':0,'runner_calls':0,'scalar_calls':0,'Lean_invocations':0},'qualification':'Complete current worker and runner read; original mathematical blocks unchanged. Source/metadata authentication only.'}
(O/'COMPARISON.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'checks':len(checks),'status':out['status']}))
