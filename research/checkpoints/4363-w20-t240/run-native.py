"""One persistent Glucose4 query for the exact preserved W23 remaining region.
Native learned state persists only while this process lives. Every batch saves
the complete emitted DRUP prefix and cumulative stats; no serialized native
heuristics/trail or Lean exclusion is claimed.
"""
from pathlib import Path
import gzip,hashlib,json,os,resource,signal,threading,time
from cdcl_encoding import HERE,W20Encoding,load_model
from pysat.solvers import Glucose4
resource.setrlimit(resource.RLIMIT_AS,(4*1024**3,4*1024**3))
digest=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def atomic(path,data):
 p=Path(path);tmp=p.with_suffix(p.suffix+'.tmp')
 tmp.write_text(json.dumps(data)+'\n');tmp.replace(p)
receipt=json.loads((HERE/'encoding-receipt.json').read_text())
controls=json.loads((HERE/'encoding-controls.json').read_text())
assert controls['status']=='PASS' and controls['source_sha256']==receipt['source_sha256']
assert digest(HERE/'remaining.cnf')==receipt['cnf_sha256']
assert digest(HERE/'cdcl-model.json')==receipt['model_sha256']
assert digest(HERE/'sat-mapping.json')==receipt['mapping_sha256']
assert not(HERE/'native-search.json').exists(),'Existing native search receipt requires explicit recovery, not another query.'
model=load_model();mapping=json.loads((HERE/'sat-mapping.json').read_text())
decoder=object.__new__(W20Encoding);decoder.model=model;decoder.bits=mapping['bits']
state={'status':'LOADING','solver':'Glucose4','query':'same W23/T240 remaining region',
 'cnf_sha256':receipt['cnf_sha256'],'model_sha256':receipt['model_sha256'],
 'frontier':model.metadata,'source_sha256':digest(__file__),'batches':0,
 'native_state_serialized':False,'proof_status':'Untrusted DRUP output; no Lean UNSAT theorem.',
 'checkpoints':[]}
atomic(HERE/'native-search.json',state)
stop=False;started=time.monotonic()
with Glucose4(with_proof=True) as solver:
 def stopping(signum,frame):
  global stop
  stop=True;solver.interrupt()
 signal.signal(signal.SIGINT,stopping);signal.signal(signal.SIGTERM,stopping)
 clauses=0
 with (HERE/'remaining.cnf').open() as inp:
  for line in inp:
   if not line.strip() or line[0] in 'cp':continue
   row=list(map(int,line.split()));assert row[-1]==0
   solver.add_clause(row[:-1]);clauses+=1
 assert clauses==receipt['clauses']
 state['status']='RUNNING';state['load_seconds']=time.monotonic()-started
 atomic(HERE/'native-search.json',state)
 print(json.dumps({'status':'LOADED','clauses':clauses,'sat_variables':solver.nof_vars(),'seconds':state['load_seconds']}),flush=True)
 while not stop:
  solver.conf_budget(20000)
  timer=threading.Timer(30,solver.interrupt);timer.daemon=True;timer.start()
  tick=time.monotonic()
  try:result=solver.solve_limited(expect_interrupt=True)
  finally:timer.cancel()
  solver.clear_interrupt()
  state['batches']+=1;state['stats']=solver.accum_stats()
  state['seconds']=time.monotonic()-started;state['last_batch_seconds']=time.monotonic()-tick
  if result is True:
   assignment=solver.get_model()
   atomic(HERE/'native-sat.raw.json',{'status':'SAT','assignment':assignment,'validation':'PENDING','input':receipt['cnf_sha256']})
   try:
    values=decoder.decode(assignment)
    assert all(not all(values[v]==x for v,x in prefix) for prefix in model.blockers)
    fixture_path=HERE.parents[2]/'calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'
    fixture=json.loads(fixture_path.read_text())
    candidate={'status':'SAT','base':10,'period':240,'width':23,'clock':[1,0],'mask':[1,0,0,0],'right_word':[8],
     'junction':[[values[v] for v in row] for row in model.X],
     'left_word':fixture['left_rows'][0],'initial_scalar_length':2,
     'all_original_finite_relations':'PASS','physical_and_lean':'PENDING'}
    atomic(HERE/'native-candidate.json',candidate)
    state['status']='SAT_ORIGINAL_TABLES_PASS'
   except Exception as error:
    state['status']='SAT_DECODE_FAILED';state['decode_error']=repr(error)
  elif result is False:state['status']='UNSAT_COMPUTATIONAL_ONLY'
  else:state['status']='PAUSED_BY_SIGNAL' if stop else 'RUNNING'
  proof=solver.get_proof() or []
  proof_bytes=('\n'.join(proof)+('\n' if proof else '')).encode()
  target=HERE/'native-proof.drup.gz';tmp=target.with_suffix('.tmp')
  with gzip.open(tmp,'wb') as out:out.write(proof_bytes)
  tmp.replace(target)
  state['proof_lines']=len(proof);state['proof_raw_bytes']=len(proof_bytes)
  state['proof_sha256']=hashlib.sha256(proof_bytes).hexdigest()
  state['proof_gzip_sha256']=digest(target)
  state['checkpoints'].append({'batch':state['batches'],'seconds':state['seconds'],'stats':state['stats'],'proof_lines':len(proof)})
  atomic(HERE/'native-search.json',state)
  print(json.dumps({k:state[k] for k in ['status','batches','stats','seconds','last_batch_seconds','proof_lines','proof_raw_bytes']}),flush=True)
  if result is not None:break
 if stop and state['status']=='RUNNING':
  state['status']='PAUSED_BY_SIGNAL';atomic(HERE/'native-search.json',state)
