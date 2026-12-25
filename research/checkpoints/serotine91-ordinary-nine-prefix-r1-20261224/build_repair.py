from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
OLD=ROOT.parent/'ordinary_nine_prefix'
DROP='open DecimalPrefixObstruction\n'
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(n,v):(ROOT/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
source=(OLD/'Q1127161716OrdinaryNinePrefix.lean.txt').read_text()
audit=(OLD/'ImportedAudit.lean.txt').read_text()
meta=json.loads((OLD/'ENDPOINTS.json').read_text())
assert pin(source)['sha256']=='593479641f6fd5163f43a3f91be2e8f1c4f9fe0d3f004fcd75d23afcb5e6ae59'
assert pin(audit)['sha256']=='1b2200dfc43a0d82b468b5208444fcf5b9e439d9a90f7cbc4142b83e3bd0eb0b'
assert source.count(DROP)==audit.count(DROP)==meta['audit_header'].count(DROP)==1
new_source=source.replace(DROP,'');new_audit=audit.replace(DROP,'')
old_meta=json.loads(json.dumps(meta))
meta['audit_header']=meta['audit_header'].replace(DROP,'')
meta['source']=pin(new_source);meta['audit']=pin(new_audit)
meta['status']='R1_UNUSED_UNKNOWN_NAMESPACE_OPEN_REMOVED_NATIVE_PENDING'
assert new_audit==meta['audit_header']+meta['type_examples'][0]+'\n#print axioms '+meta['endpoints'][0]+'\n'
assert meta['type_examples']==old_meta['type_examples']
(ROOT/'Q1127161716OrdinaryNinePrefix.lean.txt').write_text(new_source)
(ROOT/'ImportedAudit.lean.txt').write_text(new_audit)
dump('ENDPOINTS.json',meta)
(ROOT/'original').mkdir(exist_ok=True)
for n in ['Q1127161716OrdinaryNinePrefix.lean.txt','ImportedAudit.lean.txt','ENDPOINTS.json']:
 (ROOT/'original'/n).write_text((OLD/n).read_text())
dump('REPAIR.json',{'status':'SOURCE_ONLY_REPAIR_PENDING_INDEPENDENT_REVIEW_AND_NATIVE',
 'original_candidate':'aba9e7050b8575ca57faeabc8ab8b62b62656fd5',
 'original_carrier':'cae81a89432afa5db43a6176687c1cd4f1bbfaac','run':51865157908,'job':160349036299,
 'diagnostic':"Q1127161716OrdinaryNinePrefix.lean:6:5: error: unknown namespace 'DecimalPrefixObstruction'",
 'original_source':pin(source),'original_audit':pin(audit),'repaired_source':pin(new_source),'repaired_audit':pin(new_audit),
 'exact_removed_line':DROP,'removed_from':['source','audit_header'],'proofs_unchanged':True,
 'all_full_public_types_unchanged':True,'imports_unchanged':True,'new_native_executions':0})
files=[]
for p in sorted(ROOT.rglob('*')):
 if p.is_file() and p.name!='SOURCE_PACKET.json':
  s=p.read_text();files.append({'path':p.relative_to(ROOT).as_posix(),'content':s,**pin(s)})
dump('SOURCE_PACKET.json',{'schema':'p196-r91-ordinary-nine-prefix-r1-source-v1','status':'SOURCE_REPAIR_NATIVE_PENDING',
 'module':meta['module'],'source':pin(new_source),'audit':pin(new_audit),'files':files,'native_executions':0})
print(json.dumps({'source':pin(new_source),'audit':pin(new_audit),'packet':pin((ROOT/'SOURCE_PACKET.json').read_text())},indent=2))
