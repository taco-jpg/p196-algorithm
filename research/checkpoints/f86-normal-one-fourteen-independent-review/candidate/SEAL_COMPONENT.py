import base64,gzip,hashlib,json,pathlib,shutil
B=pathlib.Path(__file__).resolve().parent;P=B/'packet';P.mkdir(exist_ok=False)
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,b):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def js(n,v):put(n,(json.dumps(v,indent=2)+'\n').encode())
r=json.loads((B/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
assert len(r['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in r['stages'])
for p in sorted(B.iterdir()):
 if p.is_file() and p.suffix!='.olean':put(p.name,p.read_bytes())
for p in sorted((B/'history').rglob('*')):
 if p.is_file():put(str(p.relative_to(B)),p.read_bytes())
for key in ['source','audit']:
 filename='NormalOneFourteenExit'+('Audit' if key=='audit' else '')+'.lean'
 assert fp((B/filename).read_bytes())==r[key]
old=B/'history/attempt1';old_interfaces=json.loads(pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-exit-0001/PUBLIC_INTERFACES.json').read_text());interfaces=json.loads((B/'PUBLIC_INTERFACES.json').read_text());assert old_interfaces==interfaces
assert (B/'NormalOneFourteenExitAudit.lean').read_bytes()==(old/'NormalOneFourteenExitAudit.lean').read_bytes()
original_path=pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean');original=original_path.read_text()
import re
start=original.index('theorem same_u26_nine_enters_uniform_phase');original_header=original[start:original.index(':=',start)].rstrip()
def binders(h):
 groups=[];depth=0;start=0
 for i,c in enumerate(h[h.index('\n')+1:]):
  if c=='(':
   if depth==0:start=i+1
   depth+=1
  elif c==')':
   depth-=1
   if depth==0:groups.append(h[h.index('\n')+1:][start:i])
  elif c==':' and depth==0:break
 return [' '.join(x.split()) for x in groups]
old_binders=binders(original_header);actual=interfaces['same_u26_nine_one_fourteen_successor'];new_binders=binders(actual['header'])
assert new_binders[:-2]==old_binders and new_binders[-2:]==['hOne : U 28 = 1','hFourteen : U 29 = 14']
js('ORIGINAL49_INTERFACE_PRESERVATION.json',{'schema':1,'original_commit':'15ea64a76d9641bc547817268a071e334e83b16a','original_source':fp(original_path.read_bytes()),'original_header':original_header,'actual_header':actual['header'],'original_binders':old_binders,'actual_binders':new_binders,'only_added_hypotheses':new_binders[-2:],'new_width_premises':0})
obj=(B/'NormalOneFourteenExit.olean').read_bytes();assert fp(obj)==r['object'];compressed=gzip.compress(obj,compresslevel=9,mtime=0);parts=[]
for i,start in enumerate(range(0,len(compressed),300000)):
 chunk=compressed[start:start+300000];encoded=base64.b64encode(chunk)+b'\n';n=f'object_segments/part-{i:04d}.txt';put(n,encoded);parts.append({'index':i,'offset':start,'path':n,'encoded':fp(encoded),'decoded':fp(chunk)})
js('OBJECT_ENCODING.json',{'schema':1,'format':'ordered-base64-chunks-of-one-gzip-member','parts':parts,'gzip':fp(compressed),'object':fp(obj)})
js('COMPONENT_REPORT.json',{'schema':1,'status':r['status'],'source':r['source'],'audit':r['audit'],'object':r['object'],'public_interfaces':interfaces,'public_argument_counts':[29,51],'actual_original49_preserved':True,'added_occurrences':['U28=1','U29=14'],'new_width_premises':0,'current_Q_to_next_U':{'14':[4,5,6,9],'15':[4,6,7,8,9],'16':[9,10,11]},'ancestor_conclusion':'Ordinary p-next<=7, u-next=p-next+4, reflectedPnext0 and SAME matched ancestor, with extra room; OR Qcurrent14,pnext10,unext5 and exact upper ancestor wrap with reflectedPnext1.','generic_extra_room':'i+1<V always; i+2<V stated in normal branch. Upper-branch lowA(i+2)=0 is retained explicitly.','actual_P25':2,'actual_minimum_widths':{'V':31,'L':33},'actual_low_UTR30':[1,0,1],'failed_first_compile_seconds':json.loads((old/'LEAN_VERIFICATION.json').read_text())['stages'][0]['seconds'],'first_failure_preserved':True,'repair':'Three exact carry-index normalizations. Complete29/51 source/literal headers and generic proof unchanged.','actual_stages':[{k:s[k] for k in ['stage','seconds','returncode']} for s in r['stages']],'dependency_objects':24,'accepted_pool_change':0,'original196_full_consumer_compiled':False,'P196':'UNDECIDED','independent_review':None})
js('FINITE_DISCOVERY_SCOPE.json',{'raw_rows':'Exploratory scalar evaluation; no actual196 orbit enumeration.','used_claims':'All used quotient/emission bounds and projected currentQ-to-nextU sets are proved in private fourteen_next_scalar and applied to SAME actual column functions in the public theorem.','raw_complete_table_claimed_as_global_proof':False,'P196':'UNDECIDED'})
manifest={str(p.relative_to(P)):fp(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file()};(B/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'paths':len(manifest),'segments':len(parts),'gzip':fp(compressed),'object':fp(obj),'total_text_bytes':sum(x['bytes'] for x in manifest.values())}))
