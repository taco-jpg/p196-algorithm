#!/usr/bin/env python3
"""Generate five expected-type/imported-axiom audits. Never invokes Lean."""
import hashlib, json, pathlib, re
ROOT = pathlib.Path(__file__).resolve().parent
TARGETS = [
 ('EightBulkWidthTwoPhysicalReturnExclusion',
  '09a7c8df3494e93634afa19484933ed4679274bd1c605d99575e5113f2899262',
  'physical_consumer_review.json','c273f061d0aafbfbabd71a2ba405ce433753549dc3f4573c236c47007043f2f2',
  ['returning_right_caps_ne_width_two','returning_right_caps_at_ne_width_two']),
 ('EightBulkForcedPrefixInletMismatch',
  '54a46afcab4e159f9fa06bf9213aa44f5a7e7f37a999ee00b4606c93f36102ba',
  'forced_prefix_inlet_review.json','87f752691ff5149e2473a415fe69db487c2993227e6fc05fc907a6c6a3648f6f',
  ['periodic_prefix_walk_lap_inlet_mismatch','returning_lap_omitted_inlet_mismatch',
   'returning_original_lap_omitted_inlet_mismatch'])]
PROOF_NAMES = {'hk','hj','h','hwidth','hwalk'}
PENDING = 'P196.NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion'
def sha(b): return hashlib.sha256(b).hexdigest()

def expected_type(source, theorem):
 hits=list(re.finditer(r'^theorem\s+'+re.escape(theorem)+r'\b',source,re.M));assert len(hits)==1
 start=hits[0].start();end=source.index(':= by',hits[0].end())
 header=source[start:end];body=source[hits[0].end():end].strip();groups=[]
 while body.startswith('('):
  depth=0;stop=None
  for i,c in enumerate(body):
   if c=='(': depth+=1
   elif c==')':
    depth-=1
    if depth==0: stop=i+1;break
  assert stop is not None
  groups.append(body[:stop]);body=body[stop:].lstrip()
 assert body.startswith(':');conclusion=body[1:].strip();values=[];proofs=[]
 for group in groups:
  names,ty=group[1:-1].split(':',1);names=names.split()
  if set(names).issubset(PROOF_NAMES):
   assert len(names)==1
   remaining='\n'.join(g for g in groups if g!=group)+'\n'+conclusion
   assert re.search(r'\b'+re.escape(names[0])+r'\b',remaining) is None
   proofs.append(ty.strip())
  else:
   assert not proofs
   values.append(group)
 assert values
 return header,'∀ '+' '.join(values)+',\n  '+' →\n  '.join(proofs+[conclusion])

def main():
 result={'schema':'p196-future-five-expected-type-audits-v1',
  'status':'PREPARED_UNCOMPILED_BLOCKED_ON_PENDING_CERTIFICATE_ACCEPTANCE',
  'accepted_old_project_pairs_required':112,'project_pairs_after_pending_admission':113,
  'target_modules_are_separate':True,'target_source_edits':0,
  'native_processes_launched':0,'new_proof_credit':0,
  'source_reviews_reused_without_repeating_them':True,
  'pending_dependency':{'module':PENDING,
   'historical_source_sha256':'703ea3e02342a4e087a239ea399114dbd6af7e37f710334a549b8a980fd45d7f',
   'required_repaired_source_sha256':'a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d',
   'accepted_object_sha256':None,'strict_compile_accepted':False,
   'same_object_replay_accepted':False,'imported_31_endpoints_accepted':False,
   'admission':'Require actual exact-source full-gate PASS and actual object identity. Source review is not acceptance.'},
  'targets':[]}
 for name,source_pin,review_name,review_pin,theorems in TARGETS:
  module='P196.NeutralNineCap.'+name;rel='sources/'+module.replace('.','/')+'.lean.txt'
  data=(ROOT/rel).read_bytes();assert sha(data)==source_pin;source=data.decode()
  review_path=ROOT/'reviews'/review_name;assert sha(review_path.read_bytes())==review_pin
  review=json.loads(review_path.read_text());ns=re.search(r'^namespace\s+(\S+)',source,re.M).group(1)
  imports=re.findall(r'^import\s+(\S+)',source,re.M);assert PENDING in imports
  assert re.findall(r'^theorem\s+(\w+)',source,re.M)==theorems
  assert review['endpoints']==[ns+'.'+t for t in theorems]
  context='\n'.join(l for l in source.splitlines() if l.startswith('open ') or l.startswith('set_option '))
  record={'module':module,'source':rel,'source_sha256':source_pin,'bytes':len(data),
   'review':'reviews/'+review_name,'review_sha256':review_pin,'direct_imports':imports,
   'endpoint_count':len(theorems),'audits':[]}
  for i,t in enumerate(theorems):
   header,ty=expected_type(source,t);endpoint=ns+'.'+t
   audit=('import '+module+'\n\n-- SOURCE ONLY: exact expected type and imported axiom inventory.\n'
    '-- Prerequisite and target acceptance remain pending.\nnamespace '+ns+'\n\n'+context+
    '\n\nexample :\n  '+ty+' :=\n  @'+endpoint+'\n\n#print axioms '+endpoint+'\n\nend '+ns+'\n')
   assert not re.search(r'\b(sorry|admit|native_decide)\b',audit)
   audit_rel='audits/'+name+'/endpoint%02d.lean.txt'%i;p=ROOT/audit_rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(audit)
   record['audits'].append({'endpoint':endpoint,'source':audit_rel,'source_sha256':sha(audit.encode()),
    'bytes':len(audit.encode()),'native_filename':'endpoint%02d.lean'%i,
    'statement_header_sha256':sha(header.encode()),'original_statement_header':header,
    'explicit_expected_type':ty,'status':'UNCOMPILED'})
  result['targets'].append(record)
 assert sum(t['endpoint_count'] for t in result['targets'])==5
 out=ROOT/'expected_type_audits.json';out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
 print(json.dumps({'status':result['status'],'path':str(out),'sha256':sha(out.read_bytes()),'modules':2,'endpoints':5,'native_processes_launched':0,'proof_credit':0}))
if __name__=='__main__': main()
