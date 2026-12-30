from pathlib import Path
import json,hashlib,base64,zlib,os,resource,signal,time
ROOT=Path('/workspace/scratch/494839441414');PACK=ROOT/'semantic_pending/fifth_one_three';BASE=ROOT/'runtime_pending/actual_continuation/late_hydration'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
    return pin(b)
p=read(PACK/'NATIVE_PROJECTION.json');decl=p['late_original'];s=decl['subject'];pins={};docs={}
assert pin((PACK/'NATIVE_PROJECTION.json').read_bytes())['git_blob']=='109246147464ef10cbed1c2d00033f6e51da17ba'
for n,k in [('LATE_AUTH.json','authentication_file'),('LATE_RESULT.json','result_file'),('LATE_OBJECT_LOCATORS.json','object_inventory_file'),('LATE_CUSTODY.json','custody_file'),('LATE_PUBLICATION.json','publication_file')]:
    b=(PACK/'original'/n).read_bytes();assert pin(b)==decl[k];pins[n]=pin(b);docs[n]=json.loads(b)
a=docs['LATE_AUTH.json'];r=docs['LATE_RESULT.json'];pub=docs['LATE_PUBLICATION.json'];cust=docs['LATE_CUSTODY.json'];sub=r['subjects'][0]
eb=(BASE/'ORIGINAL_ENVELOPE.json').read_bytes();e=json.loads(eb);assert pin(eb)==s['original_envelope']==a['envelope']
assert a['checks']==495 and a['failures']==0 and a['original_native_invocations']==r['native_invocations']==1
assert sub['status']=='OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS' and len(r['subjects'])==1
assert e['source']==s['source']==a['source']==sub['source'] and e['execution']==s['original_execution']==a['original_execution']==sub['execution']
assert e['execution']['returncode']==0 and e['execution']['termination'] is None
assert e['original_object']==s['raw_object']==a['raw_object_declared']==sub['object']
assert sub['axioms']==a['printed_axioms']==s['printed_axioms'] and len(sub['axioms'])==3
assert all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'} for x in sub['axioms'])
assert pin((BASE/'STDOUT.txt').read_bytes())==a['stdout']==e['execution']['stdout']
assert pub['status']=='PUBLISHED_EXACT_REFERENCE' and pub['commit']==cust['commit']==pub['post_reference']['object']['sha'] and pub['handoff']==pins['LATE_CUSTODY.json']
assert a['toolchain']['executable']==read(ROOT/'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json')['executable']
fwb=(ROOT/'runtime_pending/actual_continuation/forward/HYDRATION.json').read_bytes();fw=json.loads(fwb)
assert pin(fwb)['git_blob']=='2c7a37dcaffc9faa20393ed11bda3a4cdf6d832f' and fw['object']==r['qualified_forward_original']['object'] and fw['source']==r['qualified_forward_original']['source']
assert fw['provenance_binding']['git_blob']=='1a87baaac283364646a629deaed459fb4295e204' and fw['provenance_release']['git_blob']=='a12132bbb895a7e598dae9b4b96c4f5f6b582905'
assert pin(Path(fw['path']).read_bytes())==fw['object'] and Path(fw['path']).stat().st_mode&0o222==0
gz=base64.b64decode(e['data'],validate=True);assert e['encoding']=='gzip+base64' and base64.b64encode(gz).decode()==e['data'] and pin(gz)==s['compressed']==a['compressed']==cust['compressed_object']
write(BASE/'ORIGINAL.olean.gz',gz)
target=ROOT/'runtime_cache/accepted_imports'/Path(*s['module'].split('.')).with_suffix('.olean');assert not target.exists()
latch={'status':'CONSUMED_BEFORE_SINGLE_BOUNDED_GZIP_DECODE','compressed':pin(gz),'expected_raw':s['raw_object'],'max_output_bytes':550993,'wall_seconds':30,'address_space_bytes':268435456,'compiler_invocations':0,'original_endpoint_requests':0}
write(BASE/'DECODE_CONSUMED.json',(json.dumps(latch,indent=2)+'\n').encode())
def timeout(signum,frame):raise TimeoutError('bounded gzip deadline')
resource.setrlimit(resource.RLIMIT_AS,(268435456,268435456));signal.signal(signal.SIGALRM,timeout);signal.alarm(30)
start=time.monotonic();d=zlib.decompressobj(31);raw=d.decompress(gz,550993);assert d.eof and not d.unused_data and not d.unconsumed_tail and pin(raw)==s['raw_object'];elapsed=time.monotonic()-start;signal.alarm(0)
target.parent.mkdir(parents=True,exist_ok=True);write(target,raw);os.chmod(target,0o444);assert pin(target.read_bytes())==s['raw_object'] and target.stat().st_mode&0o222==0
row={'schema':'p196-late-prefix-local-original-hydration-v1','status':'EXACT_OFFICIAL_RAW_VERIFIED_AND_INSTALLED_READ_ONLY','module':s['module'],'source':s['source'],'object':s['raw_object'],'path':str(target),'read_only':True,'process':pins['LATE_RESULT.json'],'authentication':pins['LATE_AUTH.json'],'stdout':a['stdout'],'compressed':s['compressed'],'compressed_path':str(BASE/'ORIGINAL.olean.gz'),'historical_original_row':s,'publication':pins['LATE_PUBLICATION.json'],'metadata_pins':pins,'historical_qualification':decl['old_qualification'],'current_official_forward_hydration':pin(fwb),'same_forward_source_and_raw_verified':True,'approved_forward_binding':fw['provenance_binding'],'approved_forward_release':fw['provenance_release'],'qualification':'OFFICIAL_SOURCE_PROCESS_AXIOMS_PASS_RAW_VERIFIED_WITH_APPROVED_IDENTICAL_FORWARD_PROVENANCE_RESTORE_ONLY','decode_limits':latch,'decode_elapsed_seconds':elapsed,'raw_decodes':1,'compiler_invocations':0,'original_endpoint_requests':0,'historical_records_changed':False,'canonical_acceptance':False,'ledger_adoption':False}
rp=write(BASE/'HYDRATION.json',(json.dumps(row,indent=2)+'\n').encode());print(json.dumps({'hydration':rp,'raw':s['raw_object'],'decode_elapsed_seconds':elapsed,'raw_decodes':1,'compiler_invocations':0}))
