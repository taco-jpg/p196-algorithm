#!/usr/bin/env python3
"""Review exact local proof-copy repair; source/data only."""
from pathlib import Path
import hashlib,json,re,difflib
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
D=B/'source_reviews49/preimage_b1d679';H=lambda b:hashlib.sha256(b).hexdigest();C=[]
def ck(n,v):
 C.append({'check':n,'passed':bool(v)});assert v,n
def save(n,v):
 p=D/n;p.parent.mkdir(parents=True,exist_ok=True);b=v if isinstance(v,bytes) else (json.dumps(v,sort_keys=True,indent=2,ensure_ascii=False)+'\n').encode();p.write_bytes(b);return {'path':n,'sha256':H(b),'bytes':len(b)}
def heads(s):
 return {m.group(1):s[m.start():s.index(' := by',m.start())] for m in re.finditer(r'(?m)^(?:private )?theorem ([A-Za-z0-9_]+)\b',s)}
def main():
 ck('fresh review directory',not D.exists());D.mkdir(parents=True)
 P=B/'root49/ten_preimage_peer';N=B/'root49/preimage_repair';V=B/'phase31_ten_preimage49/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThirtyOneTenPreimage/20261225T235933289220Z'
 a=(P/'git_source.lean').read_bytes();b=(N/'RootEightPhaseThirtyOneTenPreimage.lean').read_bytes();s=a.decode();t=b.decode()
 ck('original277 exact',H(a)=='277ad35ed2068c2cf49e678b2eb112384b6f8e1a926f2b5a27e59230a9720d37' and len(a)==11934)
 ck('currentb1d679 exact',H(b)=='b1d679fbd5a55330513fe015f527064e7fb9637c2eb3cbb085079fbaf0aebb62' and len(b)==11970)
 add='  have hfollowSaved := hfollow\n';old='  refine ⟨hfollow,?_,s,n,T,u,K,S,rfl,hs,hAword,hT,hTne,hKdef,hK,';new=old.replace('⟨hfollow,','⟨hfollowSaved,')
 ck('one saved proof declaration',t.count(add)==1);ck('one final proof-reference replacement',t.count(new)==1 and s.count(old)==1)
 ck('exact entire-source inverse',t.replace(add,'',1).replace(new,old,1)==s)
 ck('copy occurs before original obtain',t.index(add)<t.index('  obtain ⟨b,S,L,W,hQ33,hS,hSne,hb,hSr,_⟩ := hfollow'))
 ck('same producer called exactly once',s.count('have hfollow := phase31_trace_phase33_ten_following Q htrace h10')==t.count('have hfollow := phase31_trace_phase33_ten_following Q htrace h10')==1)
 ck('all four complete headers exact',heads(s)==heads(t) and len(heads(t))==4)
 for kind,pat,n in [('imports',r'(?m)^import .+$',1),('options',r'(?m)^set_option .+$',4),('audits',r'(?m)^#print axioms .+$',3)]:ck('exact '+kind,re.findall(pat,s)==re.findall(pat,t) and len(re.findall(pat,t))==n)
 start=s.index('theorem phase31_trace_phase33_ten_preimage');ck('scalar and full-word raw prefix exact',s[:start]==t[:start])
 end='\n/-- The original returning trace';ck('complete final physical wrapper exact',s[s.index(end):]==t[t.index(end):])
 ck('no saved-proof replacement elsewhere',t.count('hfollowSaved')==2)
 rb=(V/'receipt.json').read_bytes();r=json.loads(rb);lb=(V/'compile.log').read_bytes();log=lb.decode()
 ck('exact failed original receipt',H(rb)=='578255e2539f153a584c0688b2f34a5f1649fb92959be1fd19c374d6243ae18d')
 ck('exact failed original snapshot',(V/'source.lean').read_bytes()==a)
 ck('compile failed without replay',r['passed'] is False and r['source_unchanged'] is True and len(r['steps'])==1 and r['steps'][0]['exit_code']==1)
 ck('exact compiler log',H(lb)==r['steps'][0]['log_sha256']=='890a358f8361966f43330c77886d4992c83b8e1868c1a1faea1c0df01e905d09')
 ck('only reported error is consumed local proof',log.count('error:')==1 and "error: unknown identifier 'hfollow'" in log)
 ck('two downstream failed audits preserved',log.count('sorryAx')==2)
 pj=(P/'review.json').read_bytes();peer=json.loads(pj);ck('full prior274-check peer exact',H(pj)=='3639adef1df30de5de914139a3e3085706e0af0c5c49676231648cf8bb0515f2' and peer['data_checks_passed']==274 and peer['source_sha256']==H(a))
 cb=(B/'accepted549_original_annex/core549.json').read_bytes();cc=json.loads(cb);ck('exact accepted549 core',H(cb)=='f1bae2dd79712b6414865064ef3a74d7c3b75026caf285acc82b0ad11da8f728')
 m='P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTenFollowing';row=next(x for x in cc['pairs'] if x['module']==m);supplier=(B/'source_reviews48/phase33_ten_following/packet/source.lean').read_bytes();ck('exact direct accepted supplier',H(supplier)==row['source_sha256']=='0d328d229645e7b20c62b0c5c2953e4ba82697cbe72e1142362a24a8a03b94f1')
 ck('supplier result type is exactly copied trace','(h10 : (Q 33).headD 0=10) : TenFollowingTrace Q := by' in supplier.decode())
 ck('fixed544 plan unchanged',H((B/'continuation544/plan.json').read_bytes())=='16a730909c71561b080f344ec1a634bb73e053c4d50026c1bffc1cc29a16e73c')
 files=[]
 for name,v in [('source.lean',b),('history/original_source.lean.txt',a),('history/original_receipt.json',rb),('history/original_compile.log',lb),('author_repair.json',(N/'repair.json').read_bytes()),('adopted_prior_peer/review.json',pj),('adopted_prior_peer/checks.json',(P/'checks.json').read_bytes()),('adopted_prior_peer/author_manifest.json',(P/'git_manifest.json').read_bytes()),('support/TenFollowing.lean.txt',supplier),('source_delta.diff',''.join(difflib.unified_diff(s.splitlines(True),t.splitlines(True),fromfile='original277',tofile='repairb1d679')).encode()),('validate_delta.py',Path(__file__).read_bytes())]:files.append(save(name,v))
 files.append(save('complete_headers.json',heads(t)));files.append(save('accepted_supplier_tuple.json',row));files.append(save('validation.json',{'status':'PASS_SOURCE_AND_METADATA_ONLY','count':len(C),'checks':C,'native_calls':0,'object_reads':0}))
 review={'status':'PASS_INDEPENDENT_NARROW_PROOF_DELTA_AND_API','source_sha256':H(b),'source_bytes':len(b),'original_source_sha256':H(a),'original_receipt_sha256':H(rb),'original_compile_log_sha256':H(lb),'checks_passed':len(C),'native_status':'PENDING','complete_public_headers_unchanged':3,'complete_private_header_unchanged':True,'prior_full_source_peer_sha256':H(pj),'findings':[{'topic':'Actual failure','result':'The original compiler reported unknown identifier hfollow at final reconstruction. It printed a clean raw audit but two downstream sorryAx audits. The module failed compile and was never accepted or replayed.'},{'topic':'Exact repair','result':'have hfollowSaved := hfollow is inserted immediately before obtain destructures the original existential proof. Only the first final constructor entry changes to hfollowSaved. Removing that line and reversing that reference restores all11934 original bytes.'},{'topic':'Proof type and same witness','result':'The accepted supplier returns TenFollowingTrace Q. hfollowSaved retains precisely that proposition before the obtain consumes hfollow. The existing b/S/L/W and upstream witnesses still come from the single original supplier call; no witness is reselected and no hypothesis is strengthened.'},{'topic':'Unchanged mathematics','result':'The private scalar proof, full phase32 terminal16 pullback, all nil/singleton cuts, complete output types and outer returning wrapper remain byte-identical. Adopted prior274-check source/math findings are retained; its missed local-name lifetime issue is corrected by the original compiler evidence.'}], 'correction_requested':False,'proof_calls':0,'compiler_calls':0,'checker_calls':0,'object_reads':0,'archive_calls':0,'original544_mutations':0,'files':files}
 rr=save('review.json',review);files.append(rr);save('manifest.json',{'schema':'p196-ten-preimage-narrow-repair-peer/v1','files':files});print(json.dumps({'review':rr,'checks':len(C),'directory':str(D)}))
if __name__=='__main__':main()
