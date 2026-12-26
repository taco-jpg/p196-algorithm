#!/usr/bin/env python3
"""Independent source/delta metadata checks only; no Lean invocation."""
from pathlib import Path
import hashlib,json,re,difflib
B=Path('/workspace/library-files/.p196-ffba-runtime39-private');L=B/'continuation544/lean'
N=B/'root49/late_rows_repair/RootEightThirteenTwelveLateHeadCorrelations.lean'
O=L/'P196/UniformCapLeftTailDynamics/RootEightThirteenTwelveLateHeadCorrelations.lean'
V=L/'verification/P196_UniformCapLeftTailDynamics_RootEightThirteenTwelveLateHeadCorrelations/20261225T233347118349Z'
D=B/'source_reviews49/late_rows353692_final';H=lambda b:hashlib.sha256(b).hexdigest();C=[]
def ck(name,v):
 C.append({'check':name,'passed':bool(v)});assert v,name
def save(name,v):
 p=D/name;p.parent.mkdir(parents=True,exist_ok=True);b=v if isinstance(v,bytes) else (json.dumps(v,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode();p.write_bytes(b);return {'path':name,'sha256':H(b),'bytes':len(b)}
def headers(s):
 return {m.group(1):s[m.start():s.index(' := by',m.start())] for m in re.finditer(r'(?m)^(?:private )?theorem ([A-Za-z0-9_]+)\b',s)}
def main():
 ck('fresh review directory',not D.exists());D.mkdir(parents=True)
 a=O.read_bytes();b=N.read_bytes();s=a.decode();t=b.decode();rj=(N.parent/'repair.json').read_bytes();r=json.loads(rj)
 ck('exact original source',H(a)=='cc9c6323c0e9a99a22395413f1ec383c043768df944f45152042237569dc8c8c' and len(a)==14839)
 ck('exact current source',H(b)=='353692ffbfc57acca1ec4a096ab9704107922462f1cff79341ef277f5b1aaa1c' and len(b)==15042)
 ck('author repair record',H(rj)=='4096682ddbaa6aba85c6da58ce8a494306e719e7583cd855a138cb9aee2f2973')
 marker='private theorem scalar_late_rows';stop='\n\n/-- The exact late scalar chain';start=lambda x:x.index(' := by\n',x.index(marker))+len(' := by\n')
 i,j=start(s),start(t);ie,je=s.index(stop,i),t.index(stop,j);old,new=s[i:ie],t[j:je]
 ck('complete prefix and private header unchanged',s[:i]==t[:j]);ck('complete public suffix unchanged',s[ie:]==t[je:]);ck('exact whole-source inverse',t[:j]+old+t[je:]==s)
 decode=lambda x:x
 ck('author old body exact decoded JSON value',decode(r['old_body'])==old);ck('author new body exact decoded JSON value',decode(r['new_body'])==new)
 hs,ht=headers(s),headers(t);ck('all four complete theorem headers unchanged',hs==ht and len(ht)==4)
 for label,pattern,count in [('imports',r'(?m)^import .+$',1),('options',r'(?m)^set_option .+$',4),('audits',r'(?m)^#print axioms .+$',3)]:ck(label+' unchanged',re.findall(pattern,s)==re.findall(pattern,t) and len(re.findall(pattern,t))==count)
 for v in ['c','e','n','k']:
  ck('bounded bit '+v,f'have h{v}01 : {v}=0 ∨ {v}=1 := by omega' in new);ck('exhaustive split '+v,f'rcases h{v}01 with rfl|rfl' in new)
 ck('exact five head alternatives','rcases hset with rfl|rfl|rfl|rfl|rfl' in new)
 ck('dependency-order substitutions','subst a <;> subst t <;> subst w <;> subst q <;>' in new)
 ck('final ground rows and contradictions normalization',new.endswith('    simp_all [NineLateRows]'))
 ck('no proof bypass',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',new))
 ck('unchanged four actual suffix inlets',all(x in t for x in ['let c := exitCarry C.reverse 1','let e := exitCarry H.reverse ((z+1)/10)','let n := exitCarry N.reverse 1','let k := exitCarry K.reverse 0']))
 ck('unchanged D A T nil exclusions',all(x in t for x in ['exact False.elim (hDne rfl)','exact False.elim (hAne rfl)','exact False.elim (hTne rfl)']))
 rb=(V/'receipt.json').read_bytes();rr=json.loads(rb);lb=(V/'compile.log').read_bytes()
 ck('exact original timeout receipt',H(rb)=='fd5e642dc8d7591968f0474de8066000eda99a1fd1e18eeeb1cc28889d751936')
 ck('exact original source snapshot',(V/'source.lean').read_bytes()==a)
 ck('original actual timeout only',rr['passed'] is False and rr['source_unchanged'] is True and len(rr['steps'])==1 and rr['steps'][0]['exit_code']=='WALL_TIMEOUT_1200')
 ck('exact empty compile log',not lb and H(lb)==rr['steps'][0]['log_sha256']=='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855')
 cb=(B/'accepted549_original_annex/core549.json').read_bytes();cc=json.loads(cb);by={x['module']:x for x in cc['pairs']};prior={x['module']:x for x in json.loads((B/'continuation544/core544.json').read_text())['pairs']}
 ck('current accepted549 core exact',H(cb)=='f1bae2dd79712b6414865064ef3a74d7c3b75026caf285acc82b0ad11da8f728')
 support=[];files=[]
 for short in ['RootEightPhaseTenTwelveOneThirteenTwelveHeads','RootEightThirteenTwelveLateReverseFronts']:
  m='P196.UniformCapLeftTailDynamics.'+short;p=L/'P196/UniformCapLeftTailDynamics'/f'{short}.lean';data=p.read_bytes();ck('accepted source '+short,H(data)==by[m]['source_sha256']);ck('unchanged544 to549 support tuple '+short,by[m]==prior[m]);support.append(by[m]);files.append(save('support/'+short+'.lean.txt',data))
 heads=(L/'P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwelveOneThirteenTwelveHeads.lean').read_text();ck('exact accepted five-value definition','abbrev NineHeadSet (d : Nat) : Prop :=\n  d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=15' in heads)
 ck('fixed544 plan unchanged',H((B/'continuation544/plan.json').read_bytes())=='16a730909c71561b080f344ec1a634bb73e053c4d50026c1bffc1cc29a16e73c')
 for name,data in [('source.lean',b),('history/original_source.lean.txt',a),('author_repair.json',rj),('history/original_timeout_receipt.json',rb),('history/original_compile.log',lb),('source_delta.diff',''.join(difflib.unified_diff(s.splitlines(True),t.splitlines(True),fromfile='original_cc9',tofile='repair353692')).encode()),('validate_delta.py',Path(__file__).read_bytes())]:files.append(save(name,data))
 files.append(save('complete_headers.json',ht));files.append(save('accepted_support_tuples.json',support));files.append(save('validation.json',{'status':'PASS_SOURCE_AND_METADATA_ONLY','checks':C,'count':len(C),'native_calls':0,'object_reads':0,'proof_calls':0,'archive_calls':0}))
 for oldname in ['reviewer_v1.py','reviewer_parse_failure.log','reviewer_correction.json']:files.append(save('reviewer_history/'+oldname,(B/'source_reviews49/late_rows353692'/oldname).read_bytes()))
 findings=[{'topic':'Scope','result':'Only the private scalar_late_rows proof body changed. The exact inverse restores all14839 original bytes. All four theorem headers, three public bodies, imports, options and audit commands remain exact.'},{'topic':'Exhaustiveness','result':'Existing NineHeadSet gives d10/11/12/13/15; each existing Nat carry bound gives0/1. Five head alternatives times four binary choices yields80 branches, without strengthening any premise.'},{'topic':'Proof mechanism','result':'After fixing d/c/e/n/k, substitution of a,t,w,q follows their existing equation dependency order. simp_all [NineLateRows] handles both ground true rows and inconsistent hstate arms; no final bare omega is used to prove an already-ground true disjunction.'},{'topic':'Words and ports','result':'The unchanged raw proof uses c=C.reverse inlet1, e=H.reverse inlet(z+1)/10, n=N.reverse inlet1 and k=K.reverse inlet0. Original z5/14, A++[z,14], residualImage A8z and the phase12 third-cell equation remain intact.'},{'topic':'Empty tails and physical transport','result':'Only the existing D/A/T nonempty premises exclude nil. No nonempty premise on C/H/N/K is added. The complete original Q/R/z/V/B physical statement,70 fields and constructor are unchanged.'},{'topic':'Native boundary','result':'Originalcc9 failed WALL_TIMEOUT_1200 after1200.0265206559998s at552528KiB, with an empty compile log. This does not identify the stalled theorem. The353692 source is mathematically/API sound on static review; compilation and performance remain pending.'}]
 review={'status':'PASS_INDEPENDENT_SOURCE_MATHEMATICS_API_AND_EXACT_DELTA','source_sha256':H(b),'source_bytes':len(b),'original_source_sha256':H(a),'original_receipt_sha256':H(rb),'original_outcome':'WALL_TIMEOUT_1200','own_native_status':'PENDING','checks_passed':len(C),'complete_theorem_headers':4,'public_endpoints':3,'case_product':80,'findings':findings,'correction_requested':False,'reviewer_parsing_history_preserved':True,'timeout_localization_claimed':False,'source_review_does_not_claim_compilation':True,'accepted_support_tuples':support,'object_reads':0,'compiler_calls':0,'kernel_replays':0,'import_audits':0,'archive_calls':0,'original544_mutations':0,'files':files}
 rp=save('review.json',review);files.append(rp);save('manifest.json',{'schema':'p196-late-rows353692-independent-review/v1','files':files,'source_status':'SOURCE_ONLY_NATIVE_PENDING'});print(json.dumps({'review':rp,'status':review['status'],'checks':len(C),'directory':str(D)}))
if __name__=='__main__':main()
