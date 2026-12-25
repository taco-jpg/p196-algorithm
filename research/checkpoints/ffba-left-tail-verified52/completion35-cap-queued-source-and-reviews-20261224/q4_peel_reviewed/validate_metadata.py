from pathlib import Path
import hashlib, json, re, shutil
B=Path('/workspace/scratch/ffba608bf883/p196-runtime')
P=B/'cap35/opening_phase4_peel_candidate/packet'
O=B/'q4_peel_3f460_independent_review'
O.mkdir(parents=True,exist_ok=True)
checks=[]
def ck(k,v):
 checks.append({'check':k,'pass':bool(v)})
 if not v: raise AssertionError(k)
def sha(b): return hashlib.sha256(b).hexdigest()
def j(p): return json.loads(p.read_text())
m=j(P/'manifest.json'); inv=[]
for p in sorted(P.rglob('*')):
 if p.is_file():
  b=p.read_bytes();b.decode('utf-8');inv.append({'path':str(p.relative_to(P)),'sha256':sha(b),'bytes':len(b)})
ck('exact34authorfiles',len(inv)==34)
for r in m['files']:
 b=(P/r['path']).read_bytes();ck('author:'+r['path'],sha(b)==r['sha256'] and len(b)==r['utf8_bytes'])
s=(P/m['source_path']).read_text()
ck('source',sha(s.encode())=='3f46008206ed2c1bfe894805fe532ff79f69ffc763f829c57ef58c0ac0b62684' and len(s.encode())==29706)
ck('directimport',re.findall(r'^import (.+)$',s,re.M)==['P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFour'])
for t in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000','open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge']:ck(t,t in s)
for t in ['sorry','admit','native_decide','run_tac','unsafe','axiom ']:ck('no '+t,re.search(r'\b'+re.escape(t),s) is None)
heads=j(P/'all_headers.json')
for n,r in heads.items():ck('header:'+n,r['header'] in s)
reg=j(P/'axiom_registry.json');ck('registry',reg['endpoints']==m['endpoints'] and len(reg['endpoints'])==3)
for n in reg['endpoints']:ck('print:'+n,'#print axioms '+n.removeprefix('UniformCapLeftTailDynamics.') in s)
dep=j(P/'dependency_bindings.json');core=j(B/'root35/original35_acceptance/accepted501_core.json');by={r['module']:r for r in core['pairs']}
for r in dep['accepted_api_tuples']:
 ck('tuple:'+r['module'],all(by[r['module']][k]==r[k] for k in ['source_sha256','object_sha256','imports']))
 ck('source:'+r['module'],len([p for p in (P/'adopted_parent/support').glob('*.lean') if sha(p.read_bytes())==r['source_sha256']])==1)
parent=(P/'adopted_parent/RootEightOpeningThirteenTwelvePhaseFour.lean').read_text()
ck('pending parent status',dep['direct_pending_source']['native_gate']=='PENDING')
ck('parent source',sha(parent.encode())=='d75586542a0f937f2d24b7e0f3ecf7cb31f055ad11d943550eb53f625b657387')
ck('parent review',sha((P/'adopted_reviews/phase4_env_review.json').read_bytes())=='98dfb750ac9c460433733dc63d1ee0816a8550c3cee0ec65522924fdfe6ac343')
api=j(P/'complete_api_contracts.json')
for r in api['private_aliases']:
 ck('private header:'+r['token'],sum(r['header'] in p.read_text() for p in (P/'adopted_parent/support').glob('*.lean'))==1)
 ck('private alias:'+r['token'],r['token'] in parent)
ph=api['parent_physical_header'];ck('parent header',ph in parent)
old=ph[ph.index('    ∃'):].rsplit(' :=',1)[0]
nh=heads['UniformCapLeftTailDynamics.returning_phase0_seven_thirteen_twelve_phase4_peel']['header']
ck('literal full prior conclusion',old+' ∧' in nh)
tr=j(P/'literal_prior_transport.json');phys=s[s.index('theorem returning_phase0_seven_thirteen_twelve_phase4_peel'):]
ob=re.search(r'obtain ⟨(.*?)⟩ :=\s*returning_phase0_seven_thirteen_twelve_phase4_front',phys,re.S)
ret=re.search(r'  exact ⟨(.*?)⟩\s*\n\n#print',phys,re.S)
parts=lambda x:[a.strip() for a in x.split(',')]
ck('actual obtain',parts(ob.group(1))==tr['prior_constructor']==tr['obtain'])
ck('actual return',parts(ret.group(1))==tr['output'])
ck('153 plus2 fields',len(tr['prior_constructor'])==153 and tr['output']==tr['prior_constructor']+['hseven','hthirteen'])
for call in ['D1 C2 1 0 8 3 1','D1 C2 1 0 17 8 0','D1 C2 1 1 8 13 1','D1 C2 1 1 17 18 0','D1 C2 1 1 0 9 1']:ck('ground inverse:'+call,'ffba_opening_phase3_aligned_head '+call in s)
for f in ['phase4Tail C2 9 1=J++[10]','phase4Tail C2 0 0=J++[10]','phase4Residual C2 17=J++[10]','phase2Residual E2 k=D2++[16]','exitCarry D2.reverse 1=0 ∧ exitCarry D2 0=1']:ck('word:'+f,f in s)
shutil.copytree(P,O/'author_packet',dirs_exist_ok=True)
for r in inv:ck('readback:'+r['path'],sha((O/'author_packet'/r['path']).read_bytes())==r['sha256'])
out={'status':'PASS','checks':checks,'check_count':len(checks),'lean_calls':0,'numeric_queries':0,'archive_reads':0,'remote_calls':0}
(O/'validation.json').write_text(json.dumps(out,indent=2)+'\n')
(O/'input_bindings.json').write_text(json.dumps({'author_packet':str(P),'files':inv,'accepted_core_sha256':sha((B/'root35/original35_acceptance/accepted501_core.json').read_bytes()),'accepted_api_tuples':dep['accepted_api_tuples']},indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(checks),'validation_sha256':sha((O/'validation.json').read_bytes()),'path':str(O)}))
