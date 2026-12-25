#!/usr/bin/env python3
"""Exact static private-tactic repair review; no native execution."""
import difflib,hashlib,json,os,re,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def enc(x):return (json.dumps(x,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def put(p,b):
 fd,t=tempfile.mkstemp(prefix='.'+p.name+'.',dir=p.parent)
 try:
  with os.fdopen(fd,'wb') as f:f.write(b);f.flush();os.fsync(f.fileno())
  os.replace(t,p)
 finally:
  if os.path.exists(t):os.unlink(t)
def main():
 rows=[];checks=[];raw={}
 def check(name,passed,evidence=None):checks.append({'name':name,'passed':bool(passed),'evidence':evidence})
 pins={
 'ORIGINAL_P196Research57.BWideFourZero.lean.txt':(5260,'831196271cddce48f608a3199e890a8551a802e37ff65e5c23d236e62b27749b'),
 'P196Research57.BWideFourZero.lean.txt':(5290,'8b7b05be71bfe5c442d90a4f66dc5191b1329eee46b2622c6880ad5888246847'),
 'P196Research57.BWideFourZero.audit.lean.txt':(1919,'6bb6324fc082fad3db25cf5cc9b9783e4357954439f3cf5376e9d4a6aca6a75d'),
 'original_failed_compile.log':(538,'1657a701fb72cf3cd0f2ac28fc712aab3ac6a06b17f23e3e629dd0aacd8eb6a4'),
 'proof_only.patch':(383,'5f50a5443dc5d125d91a206d59540ec901fbb0fa890313bfa55ad9aee0c5803d'),
 'repair_record.json':(1186,'b720ef3717b6dd3c05eaec2e51f5e1189b096c2b0fe6a5174f290f6be37a8fe1'),
 'Lean419_Init_Classical.lean':(9051,'850a3be386c6000ebd2c61814ce1ef3bd973ed3da312283b5d77645c9ae5e1ef')}
 for name,(n,h) in pins.items():
  p=ROOT/'inputs'/name;assert p.is_file() and not p.is_symlink();b=p.read_bytes();raw[name]=b
  check('input:'+name,len(b)==n and sha(b)==h,{'bytes':len(b),'sha256':sha(b)})
  rows.append({'path':'inputs/'+name,'bytes':len(b),'sha256':sha(b),'git_blob':blob(b)})
 old=raw['ORIGINAL_P196Research57.BWideFourZero.lean.txt'].decode();new=raw['P196Research57.BWideFourZero.lean.txt'].decode();audit=raw['P196Research57.BWideFourZero.audit.lean.txt'].decode();log=raw['original_failed_compile.log'].decode();record=json.loads(raw['repair_record.json'])
 a='  by_contra hn\n';b='  apply Classical.byContradiction\n  intro hn\n'
 check('exact_single_private_step',old.count(a)==1 and new==old.replace(a,b,1),{'removed':a,'inserted':b})
 patch=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original/P196Research57/BWideFourZero.lean',tofile='repaired/P196Research57/BWideFourZero.lean')).encode()
 check('patch_exact',patch==raw['proof_only.patch'])
 imports=lambda s:re.findall(r'(?m)^import\s+([^\n]+)$',s)
 check('imports_unchanged',imports(old)==imports(new))
 base=ROOT.parent/'c4_three_consumer_continuation_preparation_628cab9c/packet'
 check('original_published_source_exact',(base/'sources/P196Research57.BWideFourZero.lean.txt').read_bytes()==old.encode(),{'commit':'beb67ed6b1d2e6bd35f7b7d5886f00dd3b9d885b'})
 check('original_full_audit_exact',(base/'audits/P196Research57.BWideFourZero.lean.txt').read_bytes()==audit.encode())
 declarations=[]
 for name in ['actual_four_middle_zero','actual_four_middle_zero_phase']:
  def signature(s):
   start=s.index('theorem '+name+'\n');return s[start:s.index(' := by',start)]
  x,y=signature(old),signature(new);typ=y.split('\n',1)[1]+' ';r=next(v for v in record['public_declarations'] if v['name']==name)
  check('full_named_declaration:'+name,x==y,{'bytes':len(y.encode()),'sha256':sha(y.encode())})
  check('root_type_slice:'+name,len(typ.encode())==r['bytes'] and sha(typ.encode())==r['sha256'],r)
  check('full_axiom_audit_selected:'+name,audit.count('#print axioms P196Research57.BWideFourZero.'+name+'\n')==1)
  declarations.append({'name':name,'declaration':y,'bytes':len(y.encode()),'sha256':sha(y.encode()),'type_slice_sha256':sha(typ.encode())})
 marker='/-- The original four middle columns'
 check('all_public_proof_bodies_unchanged',old[old.index(marker):]==new[new.index(marker):])
 check('diagnostic_original_line33',old.splitlines()[32].strip()=='by_contra hn' and 'BWideFourZero.lean:33:3: error: unknown tactic' in log)
 check('two_actual_elaboration_diagnostics',log.count(': error:')==2 and 'BWideFourZero.lean:26:45: error: unsolved goals' in log)
 check('failed_sorryAx_is_not_acceptance','sorryAx' in log and record['original_status']=='FAILED_NOT_ACCEPTED' and record['native_status']=='NOT_RUN')
 check('no_added_source_axiom_or_hole',not re.search(r'(?m)^\s*(axiom|sorry|admit)\b',new))
 classical=raw['Lean419_Init_Classical.lean'];expected='theorem byContradiction {p : Prop} (h : ¬p → False) : p :=\n  Decidable.byContradiction (dec := propDecidable _) h'
 check('official_lean419_rule',blob(classical)=='f00e1b34ef8631939a71f6852b4ad473ff3cb652' and expected in classical.decode(),{'url':'https://github.com/leanprover/lean4/blob/v4.19.0/src/Init/Classical.lean','git_blob':blob(classical),'exact_declaration':expected})
 failed=[r['name'] for r in checks if not r['passed']]
 result={'schema':'manager85-zero-phase-private-contradiction-repair-review-v1','status':'PASS_STATIC_PRIVATE_TACTIC_REPAIR_UNCOMPILED' if not failed else 'FAIL_STATIC_SOURCE_DELTA','blockers':failed,'checks':checks,'check_count':len(checks),
  'source_sha256':pins['P196Research57.BWideFourZero.lean.txt'][1],'source_bytes':5290,'audit_sha256':pins['P196Research57.BWideFourZero.audit.lean.txt'][1],'original_source_sha256':pins['ORIGINAL_P196Research57.BWideFourZero.lean.txt'][1],'public_declarations':declarations,'imports':imports(new),
  'semantic_review':{'goal':'t % 6 = 5','introduced_hypothesis':'hn : ¬ (t % 6 = 5)','preserved_argument':'The unchanged ht gives t % 6 < 6. With hn, omega derives t % 6 < 5. The unchanged hf at that Fin5 index contradicts the unchanged h. Both public proof bodies are identical.','new_assumptions':False,'new_public_premises':False,'classical_rule':'The official core theorem provides the required contradiction rule. Actual resulting axioms still require the unchanged native imported audit.'},
  'source_credit':'researcher57; authenticated125 phase appendix','repair_credit':'manager85 root','independent_review_credit':'manager85 verification_receipts','native_invocations':0,'compiler_or_kernel_acceptance':False,'original_attempt':'c4consumers_remaining3_20261225T032854Z','original_attempt_intake':'Separate independent terminal reviewer; this review binds the retained log copy and published source.','new_value_acceptance_admitted_here':False,'p196_decided':False,
  'limitations':['New source remains uncompiled.','Failed elaboration axiom output is not an acceptance receipt.','All original same-predecessor, length, carry, first-hit and phase hypotheses remain.','Static proof-body repair does not resolve original196.'],'input_records':rows,'auditor_sha256':sha(Path(__file__).read_bytes())}
 body=enc(result);put(ROOT/'review.json',body)
 manifest={'schema':'manager85-zero-phase-repair-review-files-v1','files':rows+[{'path':'audit_zero_phase_delta.py','bytes':Path(__file__).stat().st_size,'sha256':sha(Path(__file__).read_bytes())},{'path':'review.json','bytes':len(body),'sha256':sha(body)}]};put(ROOT/'FILE_MANIFEST.json',enc(manifest))
 print(json.dumps({'status':result['status'],'checks':len(checks),'blockers':failed,'review_bytes':len(body),'review_sha256':sha(body),'auditor_sha256':result['auditor_sha256'],'manifest_sha256':sha(enc(manifest))}))
 assert not failed
if __name__=='__main__':main()
