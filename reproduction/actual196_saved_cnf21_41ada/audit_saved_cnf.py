#!/usr/bin/env python3
"""Read back one saved CNF and extract unit-propagation evidence; no SAT search."""
from pathlib import Path, PurePosixPath
from array import array
import argparse, datetime, gzip, hashlib, json, os, resource, shutil, struct, subprocess, sys, zipfile

ROOT=Path('/workspace/scratch/41adaf5a294f')
ARTIFACT_SHA='092f45a2fbd1b8efc393704e1862bb5f936ebaa2cfb3f486b3b2456492564cb1'
DRIVER_SHA='e989dda63bc9d36757c554194cf1ed63171e620de501ef83e11a2442f210194d'
def need(ok,msg):
 if not ok:raise ValueError(msg)
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def put(p,x):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x') as f:json.dump(x,f,indent=2);f.write('\n')
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()

class BinaryTee:
 def __init__(self,work,case_keys):
  self.path=work/'query.cnfbin';self.index=work/'query.offsets'
  self.f=self.path.open('xb');self.i=self.index.open('xb');self.v=gzip.open(work/'variables.jsonl.gz','xb',compresslevel=1)
  self.f.write(b'P196CNF1'+bytes(16));self.pos=24;self.clauses=0;self.variables=0
  self.buf=bytearray();self.ibuf=bytearray();self.keys={};self.case_keys=case_keys;self.selectors={}
 def row(self,section,row):
  if section=='clauses':
   need(type(row)is list and all(type(x)is int and x!=0 and -(2**31)<x<2**31 for x in row),'Bad observed clause')
   a=array('i',row)
   if sys.byteorder!='little':a.byteswap()
   raw=struct.pack('<I',len(row))+a.tobytes()
   self.ibuf.extend(struct.pack('<Q',self.pos));self.buf.extend(raw);self.pos+=len(raw);self.clauses+=1
   if len(self.buf)>=1024*1024:self.f.write(self.buf);self.buf.clear();self.i.write(self.ibuf);self.ibuf.clear()
  elif section=='variables':
   need(type(row)is list and len(row)==2 and row[0]==self.variables+1,'Bad observed variable')
   self.variables+=1;key=json.dumps(row[1],separators=(',',':'))
   if key in self.case_keys:self.keys[key]=row[0]
   if type(row[1])is list and row[1][:1]==['actual196_four_case']:self.selectors[str(row[1][1])]=row[0]
   self.v.write((json.dumps(row,separators=(',',':'))+'\n').encode())
  else:raise ValueError('Unexpected observed array')
 def close(self):
  self.f.write(self.buf);self.i.write(self.ibuf);self.f.seek(8);self.f.write(struct.pack('<QQ',self.variables,self.clauses))
  self.f.close();self.i.close();self.v.close()

def read_clause(f,idx,cid,total):
 need(type(cid)is int and 1<=cid<=total,'Bad reason clause ID')
 idx.seek(8*(cid-1));offset=struct.unpack('<Q',idx.read(8))[0];f.seek(offset)
 n=struct.unpack('<I',f.read(4))[0];raw=f.read(4*n);need(len(raw)==4*n,'Truncated binary reason')
 return list(struct.unpack('<'+'i'*n,raw))
def family(cid,ranges):
 return next(r['name'] for r in ranges if r['first']<=cid<=r['last'])

def verify_and_slice(work,tag,total,ranges,query_hash):
 summary=json.loads((work/(tag+'.summary.json')).read_text())
 if summary['status']!='UNIT_CONFLICT':
  return dict(tag=tag,status='NO_UNIT_CONFLICT_COMPUTED',assignments=summary['assignments'],lean_verified=False)
 values={};steps=[];reasons={};assumptions=set(summary['assumptions'])
 with (work/'query.cnfbin').open('rb') as f,(work/'query.offsets').open('rb') as idx:
  def clause(cid):return read_clause(f,idx,cid,total)
  def false(l):return values.get(abs(l))==-l
  with (work/(tag+'.trail.tsv')).open() as trail:
   for number,line in enumerate(trail,1):
    l,cid=map(int,line.split());need(l and abs(l)not in values,'Repeated trace variable')
    if cid==0:need(l in assumptions,'Unjustified assumption')
    else:
     row=clause(cid);need(l in row and all(x==l or false(x) for x in row),'Reason is not unit at its recorded time')
    values[abs(l)]=l;reasons[abs(l)]=(cid,number,l);steps.append((number,l,cid))
  need(len(steps)==summary['assignments'],'Trace count mismatch')
  root=summary['clause'];ac=summary['assumption_conflict']
  if root:need(ac==0 and all(false(l) for l in clause(root)),'Final clause is not false')
  else:need(ac in assumptions and false(ac),'Invalid assumption conflict')
  pending=[abs(l) for l in clause(root)] if root else [abs(ac)]
  selected_vars=set();selected_clauses={root} if root else set()
  while pending:
   v=pending.pop()
   if v in selected_vars:continue
   selected_vars.add(v);cid,_,l=reasons[v]
   if cid:
    selected_clauses.add(cid);pending.extend(abs(x) for x in clause(cid) if x!=l)
  rows=[dict(id=cid,literals=clause(cid),family=family(cid,ranges)) for cid in sorted(selected_clauses)]
  selected_steps=[dict(step=k,literal=l,reason_clause=cid) for k,l,cid in steps if abs(l)in selected_vars]
  needed={abs(l) for row in rows for l in row['literals']}|{abs(l) for l in assumptions}
  variable_keys={}
  with gzip.open(work/'variables.jsonl.gz','rt') as varfile:
   for line in varfile:
    ident,key=json.loads(line)
    if ident in needed:variable_keys[str(ident)]=key
  need(len(variable_keys)==len(needed),'A selected variable key is missing')
  result=dict(schema='p196-saved-cnf-unit-slice-v1',status='INDEPENDENTLY_REPLAYED_UNIT_CONFLICT_UNFORMALIZED',
   tag=tag,query_sha256=query_hash,assumptions=summary['assumptions'],conflict_clause=root,
   assumption_conflict=ac,assignments=selected_steps,clauses=rows,variables=variable_keys,
   source_families=ranges,lean_verified=False,sat_solver_calls=0)
  with gzip.open(work/(tag+'.slice.json.gz'),'xt',compresslevel=6) as out:json.dump(result,out,separators=(',',':'));out.write('\n')
  counts={}
  for row in rows:counts[row['family']]=counts.get(row['family'],0)+1
  small=dict(tag=tag,status=result['status'],assignments=len(selected_steps),clauses=len(rows),variables=len(variable_keys),
   source_family_counts=counts,assumptions=summary['assumptions'],conflict_clause=root,assumption_conflict=ac,
   slice_sha256=sha(work/(tag+'.slice.json.gz')),lean_verified=False)
  put(work/(tag+'.slice_summary.json'),small);return small

def toy_controls(binary,work):
 controls=work/'controls';controls.mkdir()
 fixtures=[('root',2,[[1],[-1]],['UNIT_CONFLICT']),
  ('four',2,[[1,2],[-1,2],[1,-2],[-1,-2]],['NO_UNIT_CONFLICT']+['UNIT_CONFLICT']*4),
  ('mixed',2,[[1,2],[-1,2],[1,1,2],[2,-2]],['NO_UNIT_CONFLICT']*4+['UNIT_CONFLICT'])]
 results=[]
 for name,n,clauses,expected in fixtures:
  d=controls/name;d.mkdir();p=d/'query.cnfbin'
  with p.open('xb') as f:
   f.write(b'P196CNF1'+struct.pack('<QQ',n,len(clauses)))
   for row in clauses:f.write(struct.pack('<I',len(row))+struct.pack('<'+'i'*len(row),*row))
  (d/'cases.txt').write_text('4\n1 1\n1 -1\n1 2\n1 -2\n')
  subprocess.run([str(binary),str(p),str(d/'cases.txt'),str(d)],check=True,timeout=30)
  tags=['bare']+(['case0','case1','case2','case3'] if expected[0]!='UNIT_CONFLICT' else [])
  actual=[json.loads((d/(tag+'.summary.json')).read_text())['status'] for tag in tags]
  need(actual==expected,'New unit-propagation control failed: '+name);results.append(dict(name=name,statuses=actual))
 return results

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--artifact',required=True,type=Path);ap.add_argument('--output',required=True,type=Path)
 ap.add_argument('--binary',required=True,type=Path);a=ap.parse_args()
 need(__debug__,'Assertions must remain enabled');resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,)*2)
 out=a.output.resolve();out.mkdir(parents=True,exist_ok=False);work=out/'work';work.mkdir();small=out/'records';small.mkdir()
 need(a.artifact.stat().st_size==70052729 and sha(a.artifact)==ARTIFACT_SHA,'Wrong immutable artifact')
 extracted=out/'extracted';extracted.mkdir();members=[]
 with zipfile.ZipFile(a.artifact) as z:
  info=[x for x in z.infolist() if not x.is_dir()]
  need(len(info)<10000 and sum(x.file_size for x in info)<1024**3,'Unexpected archive size')
  seen=set()
  for item in info:
   p=PurePosixPath(item.filename);need(not p.is_absolute() and '..' not in p.parts and '\\' not in item.filename,'Unsafe ZIP member')
   need(item.filename not in seen,'Repeated ZIP member');seen.add(item.filename)
   target=extracted/item.filename;target.parent.mkdir(parents=True,exist_ok=True);h=hashlib.sha256();n=0
   with z.open(item) as source,target.open('xb') as dest:
    for raw in iter(lambda:source.read(1024*1024),b''):dest.write(raw);h.update(raw);n+=len(raw)
   need(n==item.file_size,'ZIP size differs');members.append(dict(path=item.filename,bytes=n,sha256=h.hexdigest(),crc=item.CRC))
 runs=list(extracted.rglob('terminal.json'));need(len(runs)==1,'Ambiguous terminal')
 rd=runs[0].parent;cfg=json.loads((rd/'config.json').read_text());run=json.loads((rd/'run.json').read_text())
 restored_empty=[]
 for dirname in ('queries','query_commits','datasets','candidates','refinements','validation','discovered_evidence'):
  directory=rd/dirname
  if not directory.exists():directory.mkdir();restored_empty.append(dirname)
  need(directory.is_dir(),'A canonical run directory is not a directory')
 put(out/'archive_directory_restoration.json',dict(status='RESTORED_ONLY_ARCHIVE_OMITTED_EMPTY_DIRECTORIES',directories=restored_empty,
  reason='GitHub artifacts omit empty directories; exact original driver creates these seven directories before encoding.',
  failed_readback_run=51583014944,query_scan_had_not_started=True,original_checker_unchanged=True))
 put(out/'zip_readback.json',dict(status='PASS_EXACT_ARTIFACT_BYTES_AND_ALL_MEMBER_CRC',artifact_sha256=ARTIFACT_SHA,bytes=70052729,members=members))
 for name in ['run.json','config.json','terminal.json','encoding_extensions.json','checkpoint.json','prefix_exclusion_witnesses.json','query_commits/000000.json']:
  dest=small/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(rd/name,dest)
 need(run['driver_sha256']==DRIVER_SHA==sha(ROOT/'dfa196_search/run_actual196_direct_closure.py'),'Wrong driver bytes')
 need(run['outcome']=='UNSAT_COMPUTED_UNFORMALIZED' and run['exit_code']==0 and not run.get('stop_reason'),'Incomplete native outcome')
 need(run['phase']=='FINISHED' and cfg['states']==21 and cfg['retained_completed_refinements']==6805,'Wrong finite query')
 for name,row in cfg['sources'].items():
  if name=='independent_checker':
   for part in row['files']:need(blob((ROOT/'dfa196_search'/part['path']).read_bytes())==part['git_blob'],'Independent source differs')
  else:need(sha(ROOT/row['path'])==row['sha256'],'Pinned source differs: '+name)
 sys.path.insert(0,str(ROOT/'dfa196_search'))
 import direct_closure_records as records
 import direct_query_stream as stream
 import four_case_adapter as four
 need(cfg['prefix_labels']==four.LABELS,'Four-case labels differ')
 cases=[[['s',list(prefix),state] for prefix,state in zip(four.PREFIXES,case)] for case in four.CASES]
 case_keys={json.dumps(x,separators=(',',':')) for row in cases for x in row}
 tee=BinaryTee(work,case_keys);Original=stream.JSONStream
 class Observed(Original):
  def value(self):
   result=super().value()
   if type(result)is str and result in ('clauses','variables'):self.observed_section=result
   return result
  def items(self):
   section=getattr(self,'observed_section',None)
   for row in super().items():tee.row(section,row);yield row
 stream.JSONStream=Observed
 try:terminal=records.checked_terminal(rd,cfg)
 finally:stream.JSONStream=Original;tee.close()
 need(terminal['outcome']=='UNSAT_COMPUTED_UNFORMALIZED','Wrong checked terminal')
 need(tee.clauses==terminal['total_clauses'] and tee.variables==terminal['total_variables'],'Observed counts differ')
 need(set(tee.keys)==case_keys and set(tee.selectors)=={'0','1','2','3'},'Case variable coverage differs')
 need(not any(x.startswith(('pysat','pysolvers','z3')) for x in sys.modules),'A solver was imported')
 extension=json.loads((rd/'encoding_extensions.json').read_text());w=json.loads((rd/'prefix_exclusion_witnesses.json').read_text())
 pb=w['clauses_before'];gs=extension['global_safety']['clauses'];fc=extension['four_cases'];cs=tee.clauses-extension['full_closure']['closure_clauses']
 need(cs==pb+213+fc['prefix_clauses']+91,'Source-family boundary differs')
 ranges=[dict(name='original_learner_samples_and_anchor_units',first=1,last=pb-gs),
  dict(name='global_safety',first=pb-gs+1,last=pb),
  dict(name='proved_213_prefix_exclusions',first=pb+1,last=pb+213),
  dict(name='proved_four_case_constraints_and_prefixes',first=pb+214,last=cs),
  dict(name='original_full_closure',first=cs+1,last=tee.clauses)]
 case_ids=[[tee.keys[json.dumps(x,separators=(',',':'))] for x in row] for row in cases]
 (work/'cases.txt').write_text('4\n'+''.join('4 '+' '.join(map(str,row))+'\n' for row in case_ids))
 put(small/'case_provenance.json',dict(prefixes=four.PREFIXES,tuples=four.CASES,state_literals=case_ids,selector_ids=tee.selectors,proof_gate=cfg['four_case_gate']))
 audit=dict(status='PASS_EXACT_ZIP_CRC_SOURCE_ENCODING_AND_TERMINAL_AUDIT',created_utc=now(),artifact_sha256=ARTIFACT_SHA,artifact_bytes=70052729,
  run=51579073824,source_commit='1be7f517b483ebca0d8eb14b977b90586ccf1d47',members=members,terminal=terminal,
  driver_sha256=DRIVER_SHA,record_checker_sha256=sha(ROOT/'dfa196_search/direct_closure_records.py'),
  stream_checker_sha256=sha(ROOT/'dfa196_search/direct_query_stream.py'),stream_observation='Subclass delegates unchanged parsing and checks, observes yielded rows without mutation; one audit scan.',
  source_families=ranges,cnf_binary_sha256=sha(tee.path),offset_index_sha256=sha(tee.index),variables_sha256=sha(work/'variables.jsonl.gz'),
  native_queries=0,solver_imported=False,lean_verified=False,p196_status='UNRESOLVED')
 put(out/'artifact_readback.json',audit);print(json.dumps({'audit':audit['status'],'clauses':tee.clauses,'variables':tee.variables}),flush=True)
 put(out/'new_up_controls.json',dict(status='PASS',controls=toy_controls(a.binary.resolve(),work),sat_solver_calls=0))
 subprocess.run([str(a.binary.resolve()),str(tee.path),str(work/'cases.txt'),str(work)],check=True,timeout=600)
 results=[]
 for tag in ['bare','case0','case1','case2','case3']:
  if (work/(tag+'.summary.json')).exists():results.append(verify_and_slice(work,tag,tee.clauses,ranges,terminal['query_sha256']))
 put(out/'unit_propagation_result.json',dict(status='COMPUTED_PROOF_EXTRACTION_ONLY',query_sha256=terminal['query_sha256'],cases=results,
  no_branching_beyond_four_Lean_justified_cases=True,solver_calls=0,lean_verified=False,p196_status='UNRESOLVED'))
 for p in work.glob('*.trail.tsv'):
  with p.open('rb') as source,gzip.open(str(p)+'.gz','xb',compresslevel=1) as dest:shutil.copyfileobj(source,dest)
 print(json.dumps({'unit_results':results,'solver_calls':0,'lean_verified':False}),flush=True)
if __name__=='__main__':main()
