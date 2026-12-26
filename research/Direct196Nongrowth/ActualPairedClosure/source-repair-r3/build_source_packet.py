#!/usr/bin/env python3
"""Exact typed nextWidth proof-body repair. No native execution."""
import argparse,hashlib,json,pathlib,re
BASE=pathlib.Path('/workspace/scratch/ab208c869d0b')
PRIOR=BASE/'research_cache/actual20_r2_local/build_v1'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def dump(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def headers(s):
 out={}
 for m in re.finditer(r'^(?:(private) )?theorem (\w+)\b',s,re.M):
  end=s.index(':= by',m.end());out[m[2]]=dict(private=bool(m[1]),text=s[m.start():end].rstrip())
 return out
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=pathlib.Path(a.output);assert not out.exists();out.mkdir(parents=True)
 c_raw=(PRIOR/'PREPARED_CONTROL.json').read_bytes();c=json.loads(c_raw);result_raw=(PRIOR/'native-attempt-1/result.json').read_bytes();result=json.loads(result_raw)
 assert len(result['accepted_modules'])==5 and result['failed_module']==c['new_order'][5]
 assert result['new_order']==c['new_order'] and result['old_native_stages']==0
 error_dir=PRIOR/'native-attempt-1/modules/05-ElevenSixFourteenQSixteenFiveNineFirstFourQCover/evidence'
 log=(error_dir/'compile.log').read_bytes();receipt=(error_dir/'compile.json').read_bytes()
 assert len(log)==227779 and hashlib.sha256(log).hexdigest()=='fc15cad28ff991f340681ca75e2d99793e5c437efadc1c40b5a53a8e90e20f2e'
 rx=re.compile(r'^(?P<indent> +)have (?P<name>w[UTR]) : nextWidth (?P<row>[uTR]) L(?P<eq> *= *L) := by simp \[nextWidth,(?P<hyp>hc[UTR]|h[UTR]0)\]$',re.M)
 expected={5:3,7:2,9:9,17:3};checks=[];files={};changes=[];scan=[];before_headers={};after_headers={}
 def check(name,ok,evidence=None):
  checks.append(dict(name=name,passed=bool(ok),evidence=evidence));assert ok,name
 def add(path,body):
  text=body.decode() if isinstance(body,bytes) else body;files[path]=dict(content=text,**pin(text));p=out/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
 for i,row in enumerate(c['modules']):
  path=PRIOR/'packet'/row['source_path'];old=path.read_text();audit=(PRIOR/'packet'/row['audit_path']).read_bytes()
  check('Exact source slot '+str(i),pin(old)=={k:row['source_'+k] for k in ['bytes','sha256','git_blob']})
  check('Exact full audit slot '+str(i),pin(audit)=={k:row['audit_'+k] for k in ['bytes','sha256','git_blob']})
  matches=list(rx.finditer(old));scope='COMPLETED_PREFIX_UNCHANGED' if i<5 else ('OBSERVED_FAILED' if i==5 else 'UNATTEMPTED')
  check('Expected width-site count slot '+str(i),len(matches)==expected.get(i,0),len(matches))
  scan.append(dict(original_index=i,module=row['module'],scope=scope,source=pin(old),audit=pin(audit),full_endpoints=row['full_endpoint_count'],width_occurrences=[dict(line=old.count('\n',0,m.start())+1,statement=m[0],hypothesis=m['hyp']) for m in matches]))
  before_headers[row['module']]=headers(old)
  if not matches:after_headers[row['module']]=headers(old);continue
  edits=[]
  for m in matches:
   indent=m['indent'];new=indent+'have '+m['name']+' : nextWidth '+m['row']+' L'+m['eq']+' := by\n'+indent+'  unfold nextWidth\n'+indent+'  exact if_pos (show carry '+m['row']+' L = 0 from '+m['hyp']+')'
   edits.append(dict(start=m.start(),end=m.end(),before=m[0],after=new,line=old.count('\n',0,m.start())+1,classification='OBSERVED' if i==5 else 'PREVENTIVE'))
  current=old
  for e in reversed(edits):current=current[:e['start']]+e['after']+current[e['end']:]
  inverse=current
  # Replacing each complete site in forward order is unambiguous even when repeated helper text is identical.
  pos=0
  for e in edits:
   found=inverse.find(e['after'],pos);check('Inverse site '+row['module']+':'+str(e['line']),found>=0)
   inverse=inverse[:found]+e['before']+inverse[found+len(e['after']):];pos=found+len(e['before'])
  check('Whole source inverse '+row['module'],inverse==old)
  check('No residual same-pattern width proof '+row['module'],rx.search(current) is None)
  after_headers[row['module']]=headers(current)
  check('All private/public headers unchanged '+row['module'],before_headers[row['module']]==after_headers[row['module']])
  stem=row['module'].split('.')[-1];add('original/'+stem+'.lean.txt',old);add('repaired/'+stem+'.lean.txt',current);add('audits/'+stem+'.ImportedAudit.lean.txt',audit)
  add('metadata/'+stem+'.ENDPOINTS.json',(PRIOR/'packet'/row['metadata_path']).read_bytes())
  changes.append(dict(module=row['module'],original_index=i,old=pin(old),current=pin(current),audit=pin(audit),full_endpoints=row['full_endpoint_count'],patches=edits,original_source_origin=row['source_origin']))
 check('Exactly four modified suffix modules',[x['original_index'] for x in changes]==[5,7,9,17])
 check('Exactly17 proof bodies',sum(len(x['patches']) for x in changes)==17)
 check('Observed3/preventive14',[sum(e['classification']==k for x in changes for e in x['patches']) for k in ['OBSERVED','PREVENTIVE']]==[3,14])
 check('Entire22 public contract inventory unchanged',before_headers==after_headers)
 check('Completed first5 source slots unchanged',all(x['scope']=='COMPLETED_PREFIX_UNCHANGED' for x in scan[:5]))
 check('Suffix15 full17 inventory',len(scan[5:])==15 and sum(x['full_endpoints'] for x in scan[5:])==17)
 failure=dict(status=result['status'],error=result['error'],failed_module=result['failed_module'],completed_prefix=[dict(module=x['module'],source_sha256=x['source_sha256'],object_bytes=x['object_bytes'],object_sha256=x['object_sha256'],full_type_examples=x['full_type_examples']) for x in result['accepted_modules']],native_processes=result['native_processes'],old_native_stages=0,execution_environment='ROOT_OWNED_LOCAL',source_commit=None,workflow_run=None,admission='ROOT_FINAL_ACCEPTANCE_SEPARATE_PENDING')
 add('evidence/original_compile.log',log);add('evidence/original_compile.json',receipt);add('evidence/original_result.json',result_raw)
 add('SCAN.json',dump(scan));add('EXACT_DELTA.json',dump(changes))
 report=dict(schema='p196-actual20-r3-width-author-checks-v1',status='PASS_SOURCE_ONLY_NO_NATIVE',check_count=len(checks),checks=checks,source_changes=4,proof_body_changes=17,observed=3,preventive=14,public_header_count=sum(not d['private'] for x in before_headers.values() for d in x.values()),total_theorem_header_count=sum(len(x) for x in before_headers.values()),full_audits_unchanged=22,native=0,provider_original=0,prior_attempt_unmodified=True)
 add('AUTHOR_CHECKS.json',dump(report));add('build_source_packet.py',pathlib.Path(__file__).read_text())
 packet=dict(schema='p196-actual20-r3-width-source-repair-v1',status='SOURCE_ONLY_REVIEW_PENDING',prior_control=pin(c_raw),original_failure=failure,changes=changes,complete_source_scan=scan,files=files,author_checks=report['check_count'],native_executions=0,source_owner='PENDING_ROOT_PUBLICATION',gate_scope=dict(new_modules=15,full_endpoints=17,new_native_stages=45,old_modules=62,old_native_stages=0,closure=77),location_policy='Current repaired source owner must be supplied by Root before controller freeze. Original R2 origins remain history. Original ENDPOINTS and all audits are literal unchanged.')
 raw=dump(packet);(out/'SOURCE_PACKET.json').write_text(raw)
 print(dump(dict(packet=pin(raw),checks=report['check_count'],changes=[dict(module=x['module'],current=x['current'],sites=len(x['patches'])) for x in changes],scope=packet['gate_scope'])))
if __name__=='__main__':main()
