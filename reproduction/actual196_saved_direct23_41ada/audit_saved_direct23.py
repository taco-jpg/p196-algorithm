#!/usr/bin/env python3
"""Check one saved direct23 artifact and native proof; no SAT query."""
from pathlib import Path, PurePosixPath
import argparse, ast, datetime, gzip, hashlib, json, os, resource, shutil, stat, struct, subprocess, sys, time, zipfile

ROOT=Path('/workspace/scratch/41adaf5a294f')
RUN=51590806962
SOURCE='ba54125f9ec0794a7660f01f1ddcd2df2298e88e'
ARTIFACT=17769942486
ARTIFACT_BYTES=229252520
ARTIFACT_SHA='ecdb7080c906e847dbb6c2940e03e5ae1f4ff6dc23ed97bdee6dbaa424d210a9'
CONFIG_SHA='f473df6d3e2b267ddd6f327e533c26fb07a35c3d21085b58e5f4800e8bf523ae'
DRIVER_SHA='a36d8bdde235d3c2e827ae4a91cbae2991ee1d2bbe75b347656abafae9f33869'
RECORDS_SHA='187a445fbe4c039dbc55c9984789e135287408f344d54a0b7811de1aec6b0642'
STREAM_SHA='cd8705043569d198609f58cae9ca162191fb44b502f200a9da300ab1b1989df5'
DRAT_BLOB='cf8a676ffcc7ef5a47124bbafc9b680a2df333e0'
DRAT_COMMIT='2e3b2dc0ecf938addbd779d42877b6ed69d9a985'
RESERVE=512*1024**2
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


def relative(text):
 p=PurePosixPath(text)
 need(bool(p.parts) and not p.is_absolute() and '..' not in p.parts and '\\' not in text and str(p)==text,'Unsafe relative path')
 return p

def space(path):
 need(shutil.disk_usage(path).free>=RESERVE,'Storage reserve reached')

def extract_exact(archive,output):
 need(archive.stat().st_size==ARTIFACT_BYTES and sha(archive)==ARTIFACT_SHA,'Immutable artifact differs')
 extracted=output/'extracted';extracted.mkdir();members=[]
 with zipfile.ZipFile(archive) as z:
  entries=z.infolist()
  need(len(entries)<20000 and sum(x.file_size for x in entries)<10*1024**3,'Unexpected archive bounds')
  need(shutil.disk_usage(output).free>=sum(x.file_size for x in entries)+RESERVE,'Insufficient extraction space')
  seen=set()
  for entry in entries:
   p=relative(entry.filename.rstrip('/') if entry.is_dir() else entry.filename)
   need(entry.filename not in seen,'Duplicate ZIP member');seen.add(entry.filename)
   need(not stat.S_ISLNK((entry.external_attr>>16)&0xffff),'ZIP symlink forbidden')
   if entry.is_dir():continue
   target=extracted/p;target.parent.mkdir(parents=True,exist_ok=True);digest=hashlib.sha256();size=0
   with z.open(entry) as source,target.open('xb') as dest:
    for chunk in iter(lambda:source.read(1<<20),b''):dest.write(chunk);digest.update(chunk);size+=len(chunk)
   need(size==entry.file_size,'ZIP size differs')
   members.append(dict(path=entry.filename,bytes=size,sha256=digest.hexdigest(),crc=entry.CRC));space(output)
 put(output/'zip_readback.json',dict(status='PASS_EXACT_ARTIFACT_BYTES_AND_ALL_MEMBER_CRC',run=RUN,
  source_commit=SOURCE,artifact_id=ARTIFACT,artifact_bytes=ARTIFACT_BYTES,artifact_sha256=ARTIFACT_SHA,members=members))
 return extracted,members

def check_sources(cfg,run):
 driver=ROOT/'dfa196_search/run_actual196_direct23.py'
 need(sha(driver)==DRIVER_SHA==run['driver_sha256'],'Native driver differs')
 need(sha(ROOT/'dfa196_search/direct23_records.py')==RECORDS_SHA==run['records_checker_sha256'],'Records checker differs')
 need(sha(ROOT/'dfa196_search/direct_query_stream.py')==STREAM_SHA,'Query scanner differs')
 need(run['owner_guard_sha256']==sha(ROOT/'dfa196_search/resume_protocol.py'),'Owner guard differs')
 nodes=[n.value for n in ast.parse(driver.read_text()).body if isinstance(n,ast.Assign)
  and any(isinstance(t,ast.Name) and t.id=='SOURCES' for t in n.targets)]
 need(len(nodes)==1,'Original source map is missing');expected={}
 for name,(path,digest) in ast.literal_eval(nodes[0]).items():
  need(sha(ROOT/relative(path))==digest,'Bound source differs: '+name);expected[name]=dict(path=path,sha256=digest)
 independent=json.loads((ROOT/'dfa196_search/source_manifest.json').read_text())
 for row in independent['files']:
  need(blob((ROOT/'dfa196_search'/relative(row['path'])).read_bytes())==row['git_blob'],'Independent checker differs')
 expected['independent_checker']=independent
 need(cfg['sources']==expected,'Configuration source map differs from pinned driver')
 return expected

class DimacsTee:
 def __init__(self,work,variables,clauses):
  need(type(variables)is int and 0<variables<2**30 and type(clauses)is int and 0<clauses<2**31,'Unsupported dimensions')
  self.path=work/'query.cnf';self.index=work/'query.offsets.u64'
  self.f=self.path.open('xb');self.i=self.index.open('xb');self.v=gzip.open(work/'variables.jsonl.gz','xb',compresslevel=1)
  header=('p cnf %d %d\n'%(variables,clauses)).encode();self.f.write(header);self.pos=len(header)
  self.clauses=self.variables=self.literals=0;self.buf=bytearray();self.ibuf=bytearray();self.declared=(variables,clauses)
 def row(self,section,row):
  if section=='clauses':
   need(type(row)is list and all(type(x)is int and 0<abs(x)<2**31 for x in row),'Malformed observed clause')
   raw=(' '.join(map(str,row))+(' ' if row else '')+'0\n').encode('ascii')
   self.ibuf.extend(struct.pack('<Q',self.pos));self.buf.extend(raw);self.pos+=len(raw);self.clauses+=1;self.literals+=len(row)
   if len(self.buf)>=1<<20:
    self.f.write(self.buf);self.buf.clear();self.i.write(self.ibuf);self.ibuf.clear();space(self.path.parent)
  elif section=='variables':
   need(type(row)is list and len(row)==2 and row[0]==self.variables+1,'Malformed observed variable')
   self.variables+=1;self.v.write((json.dumps(row,separators=(',',':'))+'\n').encode('ascii'))
  else:raise ValueError('Unexpected observed array')
 def close(self):
  self.f.write(self.buf);self.i.write(self.ibuf);self.f.close();self.i.close();self.v.close()

def proof_structure(path):
 additions=deletions=empty_additions=maxvar=position=0;empty_positions=[]
 with path.open('rb') as stream:
  while True:
   marker=stream.read(1)
   if not marker:break
   position+=1;need(marker in (b'a',b'd'),'Unsupported binary DRAT record');count=0
   while True:
    value=shift=0
    while True:
     byte=stream.read(1);need(bool(byte),'Truncated binary DRAT literal');position+=1;b=byte[0]
     value|=(b&127)<<shift
     if b<128:break
     shift+=7;need(shift<=28,'Native literal exceeds supported integer width')
    if value==0:break
    need(value>=2 and value>>1<2**31,'Invalid binary DRAT literal');maxvar=max(maxvar,value>>1);count+=1
   if marker==b'a':
    additions+=1
    if count==0:
     empty_additions+=1
     if len(empty_positions)<16:empty_positions.append(position)
   else:deletions+=1
 return dict(status='BINARY_DRAT_STRUCTURE_ONLY',bytes=position,additions=additions,deletions=deletions,
  empty_additions=empty_additions,first_empty_record_end_offsets=empty_positions,maximum_variable=maxvar,
  lean_verified=False,proof_validity_not_established_by_this_scan=True)

def reuse_controlled_checker(archive,source,work):
 need(archive.stat().st_size==237602505 and sha(archive)=='96cd630629daf5b1c3204d6563c84847b7bfe94bc86826baf07d2167ff24370a',
  'Exact prior checker artifact differs')
 with zipfile.ZipFile(archive) as z:
  def read(suffix):
   names=[n for n in z.namelist() if n.endswith('/direct22-readback/'+suffix)]
   need(len(names)==1,'Prior checker member missing/ambiguous');return z.read(names[0])
  report_raw=read('proof_check_result.json');controls_raw=read('proof_check/controls.json');binary_raw=read('proof_check/drat-trim')
 need(hashlib.sha256(report_raw).hexdigest()=='34894ce3e1405c0a5e2913612cdad25e1bf1d8679d469a8175a72033d3756502',
  'Prior proof-check receipt bytes differ')
 need(hashlib.sha256(controls_raw).hexdigest()=='a6b3040c77ef674d0ef255d55351e9d5a6d0e13fdc96b1eccf97b0aef9b4040a',
  'Prior format-control receipt bytes differ')
 binary_sha=hashlib.sha256(binary_raw).hexdigest()
 need(len(binary_raw)==51216 and binary_sha=='7de060d9afb9ecbbd2dce066cb7339de50b58d9d51ef0e6c5f979e1ab554ba2b',
  'Already-controlled checker executable differs')
 report=json.loads(report_raw);controls=json.loads(controls_raw)
 need(report['status']=='COMPUTED_DRAT_PASS_UNFORMALIZED' and report['exit_code']==0 and report['exact_verified_line'] is True
  and report['checker_source_git_blob']==DRAT_BLOB and report['checker_source_sha256']==sha(source)
  and report['artifacts']['drat-trim']['sha256']==binary_sha,'Prior checker source/executable binding differs')
 rows={r['name']:r for r in controls['results']}
 need(controls['status']=='PASS_NEW_BINARY_DRAT_FORMAT_CONTROLS' and set(rows)=={'valid','invalid'}
  and rows['valid']['actual_verified'] is True and rows['invalid']['actual_verified'] is False
  and controls['no_sat_solver_used'] is True,'Prior controls are not complete')
 binary=work/'drat-trim'
 with binary.open('xb') as f:f.write(binary_raw)
 binary.chmod(0o755)
 result=dict(status='EXACT_PREVIOUSLY_CONTROLLED_CHECKER_REUSED',artifact_id=17767964956,
  artifact_sha256='96cd630629daf5b1c3204d6563c84847b7bfe94bc86826baf07d2167ff24370a',
  checker_sha256=binary_sha,source_git_blob=DRAT_BLOB,controls_sha256=hashlib.sha256(controls_raw).hexdigest(),
  compilation_repeated=False,controls_repeated=False,old_P196_proof_check_repeated=False,
  new_proof_result_not_established_by_reuse=True,native_solver_calls=0)
 put(work/'reused_checker_receipt.json',result)
 return binary,result

def check_saved_proof(source,cnf,proof,output,checker_archive):
 need(blob(source.read_bytes())==DRAT_BLOB,'Official DRAT-trim source differs')
 work=output/'proof_check';work.mkdir()
 binary,reuse= reuse_controlled_checker(checker_archive,source,work)
 command=[str(binary),str(cnf),str(proof),'-i','-L',str(work/'core.lrat'),'-c',str(work/'core.cnf'),'-t','1200']
 started=time.monotonic();timed_out=False
 with (work/'checker.stdout.log').open('xb') as out,(work/'checker.stderr.log').open('xb') as err:
  try:
   child=subprocess.run(command,stdout=out,stderr=err,timeout=1230,check=False);code=child.returncode
  except subprocess.TimeoutExpired:timed_out=True;code=None
 lines=[line.strip() for line in (work/'checker.stdout.log').read_text(errors='replace').replace('\r','\n').splitlines()]
 verified=code==0 and 's VERIFIED' in lines and 's NOT VERIFIED' not in lines
 status=('COMPUTED_DRAT_PASS_UNFORMALIZED' if verified else
  'UNKNOWN_PROOF_CHECK_TIMEOUT' if timed_out else 'PROOF_CHECK_DID_NOT_VERIFY_UNFORMALIZED')
 artifacts={p.name:dict(bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(work.iterdir()) if p.is_file()}
 result=dict(status=status,checker_repository='marijnheule/drat-trim',checker_commit=DRAT_COMMIT,
  checker_source_git_blob=DRAT_BLOB,checker_source_sha256=sha(source),checker_reuse=reuse,compilation_performed=False,
  command=command,exit_code=code,external_timeout=timed_out,wall_seconds=time.monotonic()-started,
  exact_verified_line=('s VERIFIED' in lines),artifacts=artifacts,cnf_sha256=sha(cnf),native_proof_sha256=sha(proof),
  native_solver_calls=0,lean_verified=False,
  scope='The exact saved Boolean CNF only; no DFA state bound or P196 theorem is asserted.',p196_status='UNRESOLVED')
 put(output/'proof_check_result.json',result);return result

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--artifact',required=True,type=Path);ap.add_argument('--output',required=True,type=Path)
 ap.add_argument('--drat-source',required=True,type=Path);ap.add_argument('--checker-archive',required=True,type=Path);args=ap.parse_args()
 need(__debug__,'Assertions must remain enabled');resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,)*2)
 output=args.output.resolve();output.mkdir(parents=True,exist_ok=False)
 try:
  extracted,members=extract_exact(args.artifact,output)
  runs=[p for p in extracted.rglob('run.json') if p.parent.name=='direct23_actions_'+str(RUN)+'_1']
  need(len(runs)==1,'Ambiguous original run directory');rd=runs[0].parent
  cfg=json.loads((rd/'config.json').read_text());run=json.loads((rd/'run.json').read_text())
  need(cfg['states']==23 and cfg['retained_completed_refinements']==6805,'Unexpected native query scope')
  need(run['config_sha256']==CONFIG_SHA,'Original configuration differs')
  launches=list(extracted.rglob('direct23_dispatch_receipt.json'));need(len(launches)==1,'Original launch receipt missing')
  dispatch=json.loads(launches[0].read_text())
  need(dispatch['source_commit']==SOURCE and str(dispatch['run_id'])==str(RUN) and str(dispatch['run_attempt'])=='1',
   'Native dispatch identity differs')
  pins=check_sources(cfg,run)
  small=output/'records';small.mkdir()
  for name in ['run.json','config.json','terminal.json','encoding_extensions.json','checkpoint.json',
    'prefix_exclusion_witnesses.json','query_commits/000000.json','native_proof.json',
    'candidates/000000.json','validation/000000.json']:
   path=rd/name
   if path.is_file():
    dest=small/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(path,dest)
  need(run['phase']=='FINISHED' and run['exit_code']==0 and not run.get('stop_reason')
   and run['outcome']=='UNSAT_COMPUTED_UNFORMALIZED','Native result is not the completed bound verdict')
  restored=[]
  for name in ('queries','query_commits','datasets','candidates','refinements','validation','discovered_evidence'):
   path=rd/name
   if not path.exists():path.mkdir();restored.append(name)
   need(path.is_dir(),'Canonical run directory is not a directory')
  put(output/'empty_directory_restoration.json',dict(status='RESTORED_ONLY_ARCHIVE_OMITTED_EMPTY_DIRECTORIES',
   directories=restored,reason='The original driver creates these seven directories; ZIP artifacts omit empty directories.'))
  before=json.loads((rd/'terminal.json').read_text());work=output/'work';work.mkdir()
  tee=DimacsTee(work,before['total_variables'],before['total_clauses'])
  sys.path.insert(0,str(ROOT/'dfa196_search'))
  import direct23_records as records
  import direct_query_stream as stream
  original=stream.JSONStream
  class Observed(original):
   def value(self):
    result=super().value()
    if type(result)is str and result in ('clauses','variables'):self.observed_section=result
    return result
   def items(self):
    section=getattr(self,'observed_section',None)
    for row in super().items():tee.row(section,row);yield row
  stream.JSONStream=Observed
  try:terminal=records.checked_terminal(rd,cfg)
  finally:stream.JSONStream=original;tee.close()
  need(terminal==before and terminal['config_sha256']==CONFIG_SHA
   and terminal['outcome']=='UNSAT_COMPUTED_UNFORMALIZED','Checked terminal differs')
  need((tee.variables,tee.clauses)==tee.declared,'Observed DIMACS dimensions differ')
  need(not any(name.startswith(('pysat','pysolvers','z3')) for name in sys.modules),'A solver module was imported')
  extension=json.loads((rd/'encoding_extensions.json').read_text())
  exclusions=json.loads((rd/'prefix_exclusion_witnesses.json').read_text())
  pb=exclusions['clauses_before'];safety=extension['global_safety']['clauses']
  first=tee.clauses-extension['full_closure']['closure_clauses']+1
  need(first==pb+214,'Clause source-family boundary differs')
  families=[dict(name='original_learner_samples_and_anchor_units',first=1,last=pb-safety),
   dict(name='global_safety',first=pb-safety+1,last=pb),dict(name='proved_213_prefix_exclusions',first=pb+1,last=pb+213),
   dict(name='original_full_closure',first=first,last=tee.clauses)]
  proof=json.loads((rd/'native_proof.json').read_text())
  audit=dict(status='PASS_EXACT_ZIP_CRC_SOURCE_ENCODING_PROOF_BINDING_AND_TERMINAL_AUDIT',created_utc=now(),
   run=RUN,source_commit=SOURCE,artifact_id=ARTIFACT,artifact_sha256=ARTIFACT_SHA,artifact_bytes=ARTIFACT_BYTES,
   terminal=terminal,source_pins=pins,driver_sha256=DRIVER_SHA,record_checker_sha256=RECORDS_SHA,
   stream_checker_sha256=STREAM_SHA,
   stream_observation='Delegated original parsing and validation; exact row order and literal order unchanged.',
   source_families=families,cnf=dict(bytes=tee.path.stat().st_size,sha256=sha(tee.path),clauses=tee.clauses,
    variables=tee.variables,literals=tee.literals),offsets_sha256=sha(tee.index),
   variables_sha256=sha(work/'variables.jsonl.gz'),native_proof=proof,native_solver_calls=0,lean_verified=False,
   p196_status='UNRESOLVED')
  put(output/'artifact_readback.json',audit)
  print(json.dumps(dict(status=audit['status'],clauses=tee.clauses,variables=tee.variables,
   query_sha256=terminal['query_sha256'],native_proof=proof)),flush=True)
  structure=proof_structure(rd/'native_proof.bin');put(output/'native_proof_structure.json',structure)
  need(structure['empty_additions']>0,'Captured UNSAT proof has no empty clause')
  result=check_saved_proof(args.drat_source,tee.path,rd/'native_proof.bin',output,args.checker_archive)
  print(json.dumps(result),flush=True)
  need(result['status']=='COMPUTED_DRAT_PASS_UNFORMALIZED','Saved proof did not complete verification')
 except Exception as error:
  if not (output/'readback_failure.json').exists():
   put(output/'readback_failure.json',dict(status='READBACK_OR_PROOF_CHECK_INCOMPLETE',error_type=type(error).__name__,
    error=str(error),created_utc=now(),native_solver_calls=0,lean_verified=False,p196_status='UNRESOLVED'))
  raise
if __name__=='__main__':main()
