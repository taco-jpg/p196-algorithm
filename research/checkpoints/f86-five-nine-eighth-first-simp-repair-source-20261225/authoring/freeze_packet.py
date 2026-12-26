from pathlib import Path
import argparse,json,hashlib,re
pa=argparse.ArgumentParser();pa.add_argument('--authority',required=True);args=pa.parse_args()
A=json.loads(Path(args.authority).read_text())
B=Path('/home/agent/root_five_nine38_recdepth_original_51881502003/original/r64-five-nine-eighth-first-bootstrap')
D=Path('/home/agent/root_five_nine_simp_repairs/first38')
N=Path('/home/agent/root_five_nine38_recdepth_original_51881502003/original/r64-five-nine-eighth-first-native')
O=Path('/home/agent/root_five_nine_first_simp_source/packet')
ROOT='research/checkpoints/f86-five-nine-eighth-first-simp-repair-source-20261225'
C=[]
def spec(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def ck(n,v):
 C.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
def put(n,b):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b if isinstance(b,bytes) else b.encode());p.chmod(0o644)
def write(n,v):put(n,json.dumps(v,ensure_ascii=False,indent=2)+'\n')
ck('actual completed failure authority supplied',A['original_run']==51881502003 and A['original_job']==160401660311 and A['original_head']=='932bfeebcd8939dfa7973f74be897316a399f957' and A['all_custody_readbacks_passed'] is True and re.fullmatch('[0-9a-f]{40}',A['failure_commit']) is not None and re.fullmatch('[0-9a-f]{40}',A['failure_tree']) is not None)
pins=json.loads((B/'gate_pins.json').read_text());oldroot=B/'recdepth_source'
oldfiles=sorted(p for p in oldroot.rglob('*') if p.is_file());ck('twenty original diagnostic-source bodies',len(oldfiles)==20)
for p in oldfiles:
 n=str(p.relative_to(oldroot));b=p.read_bytes();ck('original diagnostic pin '+n,spec(b)['sha256']==pins['files']['recdepth_source/'+n]);put('original_diagnostic_source/'+n,b)
src=(D/'Source.lean.txt').read_bytes();aud=(D/'ImportedAudit.lean.txt').read_bytes();delta=json.loads((D/'PROOF_DELTA.json').read_text());old=(oldroot/'OuterElevenFiveNineEighthFirstSupport.lean.txt').read_bytes()
ck('current20353/c087 and original20268/ba225',len(src)==20353 and spec(src)['sha256']=='c0875e6205c92e08a24e75e7827240308461e07403b71deef7a95d0ef46db30b' and len(old)==20268 and spec(old)['sha256']=='ba22590275646b7b035ba2a0661e25d95cdbbf54b67587fe07cc80968aebe536')
cur=old.decode()
for x in delta['spans']:
 ck('unique forward '+x['private_proof'],cur.count(x['before'])==1);cur=cur.replace(x['before'],x['after'],1)
ck('whole five-span forward',cur.encode()==src)
for x in reversed(delta['spans']):
 ck('unique inverse '+x['private_proof'],cur.count(x['after'])==1);cur=cur.replace(x['after'],x['before'],1)
ck('whole five-span inverse',cur.encode()==old)
def declarations(t):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|lemma|def|instance)\s+([^\s(:]+)',t));return {m.group(1):t[m.start():ms[i+1].start() if i+1<len(ms) else len(t)] for i,m in enumerate(ms)}
aa,bb=declarations(old.decode()),declarations(src.decode());ck('same declaration names',set(aa)==set(bb));ck('only five private declarations changed',{n for n in aa if aa[n]!=bb[n]}=={'sixth_ports','first_nine_impossible','second_nine_impossible','seventh_lower','scalar_first_eighth'})
for n in aa:ck('unchanged declaration header '+n,aa[n].split(':=',1)[0]==bb[n].split(':=',1)[0])
endpoint=json.loads((B/'ENDPOINTS.json').read_text())['endpoints'][0];marker='theorem '+endpoint['endpoint'].rsplit('.',1)[1];s=src.decode();o=old.decode();full=s[s.index(marker):]
source_type=s.split(marker,1)[1].split(' := by',1)[0].lstrip('\n');audit_type=aud.decode().split('\nexample',1)[1].split(' :=',1)[0].lstrip('\n')
ck('full public suffix unchanged',full==o[o.index(marker):] and spec(full.encode())['sha256']=='fc78be481d6ac7d6963e9e2402b9fcb32eac3b30a3ce8c83ff91db8d4cc30e0f')
ck('exact original19/16 source and expanded audit types',endpoint['public_binders']==19 and endpoint['public_premises']==16 and source_type==endpoint['source_type'] and audit_type==endpoint['literal_type'] and aud.decode()==endpoint['full_literal_audit'])
ck('entire2197 audit unchanged',aud==(oldroot/'ImportedAudit.lean.txt').read_bytes() and len(aud)==2197 and spec(aud)['sha256']=='e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3')
ck('same imports/options and strict1024',re.findall(r'(?m)^(?:import|set_option) .+$',s)==re.findall(r'(?m)^(?:import|set_option) .+$',o) and s.count('set_option maxRecDepth 1024')==1)
ck('ordinary decide only no admitted proof',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s+aud.decode()) and s.count('  all_goals decide\n')==4)
put('draft/OuterElevenFiveNineEighthFirstSupport.lean.txt',src);put('draft/ImportedAudit.lean.txt',aud);put('PROOF_DELTA.json',(D/'PROOF_DELTA.json').read_bytes())
put('ACCEPTED_INPUTS38.json',(oldroot/'authority/ACCEPTED_INPUTS38.json').read_bytes());put('accepted_imports.json',(oldroot/'authority/accepted_imports.json').read_bytes());put('EXACT_SOURCE_CLOSURE.json',(B/'EXACT_SOURCE_CLOSURE.json').read_bytes())
cl=json.loads((O/'EXACT_SOURCE_CLOSURE.json').read_text());im=json.loads((O/'accepted_imports.json').read_text())
ck('closed38accepted39nodes68project5Std',len(im['imports'])==38 and cl['total_nodes']==39 and cl['total_project_edges']==68 and cl['standard_edges']==5 and cl['missing']==[] and cl['acyclic'] is True)
ck('closure contains no stale target source hash',delta['original_source']['sha256'] not in (O/'EXACT_SOURCE_CLOSURE.json').read_text())
prior_review=endpoint.pop('source_review');endpoint['prior_diagnostic_source_review']=prior_review;endpoint['current_source_review_status']='PENDING_INDEPENDENT_SOURCE_REVIEW';write('ENDPOINTS.json',{'schema':1,'endpoints':[endpoint]})
put('prior_source_review/INDEPENDENT_SOURCE_REVIEW.json',(oldroot/'INDEPENDENT_SOURCE_REVIEW.json').read_bytes());put('reference/Basic.lean.txt',(N/'evidence/imports/P196/Actual196NongrowthAdjacency/Basic.lean').read_bytes())
basic=(O/'reference/Basic.lean.txt').read_text();ck('accepted Compatible has constructive Decidable instance','instance (x y : Nat) : Decidable (Compatible x y) := by\n  unfold Compatible' in basic)
outcome=Path(A['outcome_path']).read_bytes();readback=Path(A['readback_path']).read_bytes()
ck('exact7775-byte genuine failure outcome',len(outcome)==7775 and spec(outcome)['sha256']=='623cbbb162c037671467c4e28a7c14c8efd29e48f12fc02707b43e1a19dab760')
ck('exact14945-byte genuine failure readback',len(readback)==14945 and spec(readback)['sha256']=='0e19c6339d30b02805503fc3ca266a5cdfb9b86102cc4ed27ad358fa196a495d')
put('original_failure/OUTCOME.json',outcome);put('original_failure/SOURCE_READBACK.json',readback);put('original_failure/run.json',(N/'evidence/run.json').read_bytes())
log=(N/'evidence/OuterElevenFiveNineEighthFirstSupport.compile.log').read_bytes();ck('exact original14226-byte compiler log',len(log)==14226 and spec(log)['sha256']=='c63bf251e6c0bf1257dc2789bdcf3c76744285983f2a8b523c36e9b7e3933dd8');put('original_failure/OuterElevenFiveNineEighthFirstSupport.compile.log',log)
write('PUBLIC_TYPES.json',{'schema':1,'endpoint':endpoint['endpoint'],'original_binders':19,'original_premises':16,'additional_premises':0,'literal_source_type':source_type,'literal_full_audit_type':audit_type,'full_public_suffix':spec(full.encode()),'source':spec(src),'audit':spec(aud)})
write('AUTHORITY_BINDINGS.json',{'schema':1,**A,'current_source':spec(src),'current_audit':spec(aud),'prior_diagnostic_source_commit':'0c9f9417e78e473966f052bcfeff9d3faeb0c668','prior_diagnostic_genuine_review_commit':'c41cb39d67297f12bbfd4144d2ec1cc808e60f36','source_author':'root64','independent_source_review_status':'PENDING','library_file_id':'libfile_d9f290c381988191adc30d69607423a0','library_version':0})
write('SOURCE_DESIGN.json',{'schema':1,'status':'UNCOMPILED_FIVE_SITE_PRIVATE_PROOF_REPAIR','observed_failure':'Four recursion-depth failures at78/100/110/203 and wrong substitution argument at165 in original run51881502003. Recovered sorryAx is rejected.','proof_change':'Retain exactly the original finite splits. Once every variable is numerically fixed, revert the needed closed hypotheses and prove the resulting closed implication with ordinary kernel decide. Rewrite the intended hy9 equality explicitly at hB and hz instead of letting subst y select another equality.','unchanged':['all26 theorem headers','all definitions and predicates','original19/16 public contract and entire public proof','entire2197 imported audit','all other private proofs','imports','maxRecDepth1024 and all other options','38 accepted dependency records and exact graph'],'Lean_processes':0,'model_censuses':0,'provider_original_requests':0})
write('STATUS.json',{'schema':1,'status':'PASS_STATIC_ONLY_UNCOMPILED','P196_status':'UNDECIDED','source':{'file':'draft/OuterElevenFiveNineEighthFirstSupport.lean.txt',**spec(src)},'audit':{'file':'draft/ImportedAudit.lean.txt',**spec(aud)},'endpoint':endpoint['endpoint'],'scope':{'accepted_inputs':38,'pending_inputs':0,'new_modules':1,'endpoints':1},'native_acceptance':False,'new_object':None})
put('README.md','# FiveNine first eighth support: targeted proof repair\n\nThe actual stricter diagnostic identified four global simplifier failures and one substitution mismatch. This packet changes exactly five private proof sites. The finite cases, all hypotheses, ten-pair result, original nineteen binders and sixteen premises, public proof and expanded audit remain unchanged. Closed propositions now use ordinary kernel decision; the chosen equality is rewritten explicitly. This source is uncompiled. Native compilation, official replay and the full-type imported audit remain mandatory. P196 is undecided.\n')
put('authoring/repair_proofs.py',Path('/home/agent/root_repair_five_nine_simp.py').read_bytes());put('authoring/freeze_packet.py',Path(__file__).read_bytes());write('AUTHOR_STATIC_CHECKS.json',{'schema':1,'all_pass':True,'check_count':len(C),'checks':C,'Lean_processes':0,'model_censuses':0,'provider_original_requests':0})
write('SOURCE_MANIFEST.json',{'schema':1,'root':ROOT,'sole_parent':A['failure_commit'],'excluded':['SOURCE_MANIFEST.json'],'files':{str(p.relative_to(O)):spec(p.read_bytes()) for p in sorted(O.rglob('*')) if p.is_file() and str(p.relative_to(O))!='SOURCE_MANIFEST.json'}})
rows=[{'path':ROOT+'/'+str(p.relative_to(O)),'mode':'100644','type':'blob','content':p.read_text()} for p in sorted(O.rglob('*')) if p.is_file()];payload=O.parent/'GIT_PAYLOAD.json';payload.write_text(json.dumps(rows,ensure_ascii=False));print(json.dumps({'files':len(rows),'checks':len(C),'payload_chars':len(payload.read_text()),'source':spec(src),'audit':spec(aud),'full_public_suffix':spec(full.encode())}))
