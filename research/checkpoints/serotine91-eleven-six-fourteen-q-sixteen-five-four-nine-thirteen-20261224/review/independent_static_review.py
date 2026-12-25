from pathlib import Path
import hashlib, json, re

ROOT = Path('/workspace/scratch/ab208c869d0b')
D = ROOT / 'research_cache/five_four_nine_complete'
P = ROOT / 'support_recovery_v14/five_four_incoming_thirteen'
M = ROOT / 'research_cache/mirrored_nine_tail'
OUT = ROOT / 'research_cache/five_four_nine_review'
source = (D / 'ElevenSixFourteenQSixteenFiveFourNineThirteen.lean.txt').read_text()
audit = (D / 'ImportedAudit.lean.txt').read_text()
meta = json.loads((D / 'ENDPOINTS.json').read_text())
construction = json.loads((D / 'CONSTRUCTION.json').read_text())
provenance = json.loads((D / 'PROVENANCE.json').read_text())
parent = (P / 'ElevenSixFourteenIncomingFiveFourThirteen.lean.txt').read_text()
parent_meta = json.loads((P / 'ENDPOINTS.json').read_text())
parent_audit = (P / 'ImportedAudit.lean.txt').read_text()
mirror = (M / 'Q1127161716MirroredNineTailStep.lean.txt').read_text()
mirror_meta = json.loads((M / 'ENDPOINTS.json').read_text())
partial = (ROOT / 'research_cache/five_four_nine_work/FiveFourNine.partial.lean.txt').read_text()
baseline = json.loads((ROOT / 'research_cache/q_four_tail_controller/nine-tail-step-baseline.json').read_text())
nine = baseline['files']['sources/Q1127161716NineTailStep.lean.txt']

def pin(s):
    b=s.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

checks=[]
def check(name, value, evidence=None):
    checks.append({'name':name,'pass':bool(value),**({'evidence':evidence} if evidence is not None else {})})

def signature(text,name):
    start=text.index('theorem '+name)
    stop=text.index(' := by\n',start)
    return text[start:stop]

def private_block(text,name):
    start=text.index('private theorem '+name)
    tail=text[start:]
    nxt=re.search(r'\n(?:private theorem|theorem|end|#print axioms) ',tail[1:])
    return tail[:nxt.start()+1].strip() if nxt else tail.strip()

def params_result(sig):
    tail=sig.split('\n',1)[1]
    return tail.split(' :\n',1)

def first_conj(result):
    s=result.strip(); assert s[0]=='('
    depth=0
    for i,c in enumerate(s):
        depth += (c=='(')-(c==')')
        if depth==0:
            assert s[i+1:].lstrip().startswith('∧')
            return s[1:i].strip(),s[i+1:].lstrip()[1:].strip()
    raise ValueError('No closing outer conjunct')

name='actual196_q_sixteen_five_four_nine_thirteen'
parent_name='actual196_five_four_incoming_thirteen'
sig=signature(source,name)
psig=signature(parent,parent_name)
params,result=params_result(sig)
pparams,presult=params_result(psig)
first,new=first_conj(result)
endpoint=meta['module']+'.'+name
args='t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal'
example='example'+sig[len('theorem '+name):]+' := by\n  exact '+endpoint+' '+args+'\n'
native_audit=meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in meta['endpoints'])
canonical_audit=meta['audit_header']+'\n\n'.join(x.rstrip() for x in meta['type_examples'])+'\n\n'+''.join('#print axioms '+x+'\n' for x in meta['endpoints'])
check('Exact source pin',pin(source)['bytes']==19607 and pin(source)['sha256']=='de08765455e1a99cf042e8629291447289401b600db73cf8acec60e4230deada')
check('Exact full1 audit pin',pin(audit)['bytes']==11555 and pin(audit)['sha256']=='31db3448a1821039f0ef7b23f2eddea9ccf5b5f2491c18c636790adc07481184')
check('Exact reviewed incoming parent source',pin(parent)['bytes']==28054 and pin(parent)['sha256']=='a6df85d9e9f9f3663b8800d7c0aaeef3e47e0b566262cb77c4ba8946d5313209')
check('Exact incoming parent full audit',pin(parent_audit)['bytes']==9800 and pin(parent_audit)['sha256']=='d34ac0d1e773f574a2f1e8cb0d19d0269b07474fe147ef6371bde5dcc4e68a50')
check('Exact reviewed mirrored parent source',pin(mirror)['bytes']==13183 and pin(mirror)['sha256']=='6e3c0a6143bf9525584183317ecc257dad23d2b157cfcd5b7998bf35095252f2')
check('Original public parameters byte-identical',params==pparams,pin(params))
check('Complete incoming parent is first conjunct',first==presult.strip(),pin(first))
check('Construction parent parameters exact',construction['parent_parameters']==pparams)
check('Construction complete parent exact',construction['parent_conclusion']==presult.strip())
check('Source has one public theorem',re.findall(r'^theorem (\w+)',source,re.M)==[name])
check('Source has exactly two private helpers',re.findall(r'^private theorem (\w+)',source,re.M)==['back_equation','actual_reflected_one_small_inlet'])
check('Only two declared project imports',re.findall(r'^import (\S+)',source,re.M)==meta['imports']==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourThirteen','P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep'])
check('Full1 endpoint list exact',meta['endpoints']==[endpoint])
check('Executable audit layout batched',meta['audit_layout']=='batched')
check('Full1 metadata regenerated from actual declaration',meta['type_examples']==[example])
check('Metadata source pin exact',meta['source']=={'path':'ElevenSixFourteenQSixteenFiveFourNineThirteen.lean.txt',**{k:v for k,v in pin(source).items() if k!='git_blob'}})
check('Metadata audit pin exact',meta['audit']=={'path':'ImportedAudit.lean.txt',**{k:v for k,v in pin(audit).items() if k!='git_blob'}})
check('Native expected_audit rendering exact',native_audit==audit)
check('Canonical trimEnd audit rendering exact',canonical_audit==audit)
check('One full type and one axiom audit',audit.count('\nexample\n')==1 and audit.count('#print axioms ')==1)
check('One terminal LF in source',source.endswith('\n') and not source.endswith('\n\n'))
check('One terminal LF in audit',audit.endswith('\n') and not audit.endswith('\n\n'))
check('Metadata example carries exactly one terminal LF',example.endswith('\n') and not example.endswith('\n\n'))
check('No proof escape or unsupported by_contra',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b',source))
check('Explicit automatic implicit and async guards','set_option autoImplicit false' in source and 'set_option Elab.async false' in source)
check('Finite recursion/heartbeat options retained','set_option maxRecDepth 100000' in source and 'set_option maxHeartbeats 4000000' in source)
check('Accepted NineTailStep back helper byte-exact',private_block(source,'back_equation')==private_block(nine,'back_equation'))
check('Private small-inlet helper unchanged from partial',private_block(source,'actual_reflected_one_small_inlet')==private_block(partial,'actual_reflected_one_small_inlet'))
check('Partial requested pin is exactly one terminal LF shorter',pin(partial[:-1])['bytes']==4623 and pin(partial[:-1])['sha256']=='26a83e413d74d58171b0b8c46da2caf56c5587077c9563894ba6cb25641da685')
check('Actual small-inlet has no public free bits',all(x not in signature(source,'actual_reflected_one_small_inlet').split(' :\n',1)[0] for x in ['(eta','(theta','(phi']))
check('Actual profile retains all ten clauses',construction['actual_profile'].count('∧')==9)
physical_result=params_result(signature(source,'actual_reflected_one_small_inlet'))[1]
physical_profile='    u i=9'+physical_result.split('    u i=9',1)[1]
check('Actual profile exact private-lemma substitution at13',construction['actual_profile'].strip()==re.sub(r'\bi\b','13',physical_profile).strip())
parent_review=(ROOT/'research_cache/incoming_five_four13_review/root_source_review.json').read_text()
mirror_review=(ROOT/'research_cache/mirrored_nine_tail_review/direct_source_review.json').read_text()
check('Incoming parent review matches pinned raw after one extra local LF',parent_review.endswith('\n\n') and pin(parent_review[:-1])['bytes']==5593 and pin(parent_review[:-1])['sha256']=='1cbaf49c65b2902d0c15137cfd5949926b7e6c8140ebf6e291790ff8db617001',{'observed_local':pin(parent_review),'pinned_original':pin(parent_review[:-1]),'difference':'Exactly one additional terminal LF in the local copy; no file edited.'})
check('Mirrored parent raw45-plus17 review pinned',pin(mirror_review)['bytes']==21520 and pin(mirror_review)['sha256']=='7d4ce4be6084be6e2f67eb9bae55566601983341f46e1085a37310d1e5a8ced6')
check('Parent metadata type equals actual parent declaration',parent_meta['type_examples'][0].rsplit(' :=\n',1)[0]=='example'+psig[len('theorem '+parent_name):])
parent_render=parent_meta['audit_header']+'\n'.join(parent_meta['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in parent_meta['endpoints'])
check('Exact parent API metadata renders retained audit',parent_render==parent_audit)
check('Whole declaration construction exact',construction['decl']==sig)
reconstructed=construction['header']+construction['helpers']+sig+' := by\n'+construction['body']+'\n#print axioms '+name+'\n\nend '+meta['module']+'\n'
check('Independent string construction equals whole source',reconstructed==source)
check('Construction example exact',construction['example']==example)
check('Construction audit header exact',construction['auditHeader']==meta['audit_header'])

point=signature(mirror,'growth_two_nongrowths_mirrored_nine_tail_step').split('    carry q (L-i)=1 ∧',1)[1]
point='    carry q (L-i)=1 ∧'+point
rename={'q':'Q','s':'S','t':'Z','r':'W','i':'13'}
subst=lambda s:re.sub(r'\b(q|s|t|r|i)\b',lambda m:rename[m.group()],s)
check('Entire mirrored point result exact at index13',construction['point_profile'].strip()==subst(point).strip())
finite=signature(mirror,'mirrored_nine_run_has_first_exit').split('    ∃ j,',1)[1]
finite=subst('    ∃ j,'+finite)
check('Finite exit only strengthens lower bound13 to14',construction['exit_profile'].strip()==finite.replace('13≤j','14≤j',1).strip())
check('Full mirrored point inserted unchanged',construction['point_profile'] in result)
check('Full first-exit state inserted unchanged',construction['exit_profile'] in result)
check('Only added conditions are original actual Q5/U10/Q11/Q12 tests','Q 5 = 16 → u 10 = 5 → Q 11 = 4 → Q 12 = 9 →' in new)
check('Complete parent returned directly','refine ⟨hparent,?_⟩' in construction['body'])
check('Parent applied to exact supplied parameters',args in construction['body'])
check('Q12-six branch uses third coefficient formula','(hActual12.2.2 hSix).2.2.1' in source)
check('Q12-five branch retains disjunction correlations','rcases hFive.2.2.2 with hZero | hOne' in source and 'exact hOne' in source)
check('Prior low12 extraction retains original tuple','⟨_hU11,_hQ11Cases,hUL12,hTL12,hRL12,_hElevenProfile⟩ := hNext.2.1' in source)
check('Upper13 obtained from same parent','(hparent.2 h16 hU10 hQ11).1' in source)
check('Room21 derived from retained attachment','(hAttachment.2.1 (Or.inl h16)).1' in source)
check('Small-inlet applied at actual index13','actual_reflected_one_small_inlet u L 13 hu' in source)
check('Mirrored entry uses previous QB12 rather than current QB13','⟨_hQB13,hQB12,hQL13,_hS12,hSB13,hZB13,_hZ12,_hW12,hZL13⟩' in source and source.count('hQ12 hQL13 hQB12 hSL13 hSB13 hZL13 hZB13')==2)
check('Uniform Wsmall inherited from original attachment','have hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1' in source)
check('Actual Q admissible from three unchanged NG widths',all(x in source for x in ['NormalizationBridge.admissible_next u L hu','NormalizationBridge.admissible_next T L hTAdm','NormalizationBridge.admissible_next R L hRAdm']))
check('Both generic calls preserve exact GNN carries',source.count('Q L 13 hQAdm (by decide) (by omega) hcQ hcS hcZ')==2)
check('Finite theorem receives all interior smallness','exact hSmall j (by omega)' in source)
check('First exit j13 contradicted by actual Q13nine','have hQ13 : Q 13=9 := hActual13.2.2.2.1' in source and 'by_cases hEq : j=13' in source)
check('Final full tuple preserves every exit field','exact ⟨j,hj14,hjlt,hCases,hPrev,hLow,hBack,hSL,hSB,hZL,hZB,hBefore⟩' in source)
check('Target provenance honestly source-only',provenance['status']=='SOURCE_ONLY_NOT_NATIVE_ACCEPTANCE' and provenance['new_native_executions']==0)
check('Both mathematical prerequisites remain native pending',provenance['incoming_parent']['native_pending'] is True and provenance['mirrored_parent']['native_pending'] is True)

files={p.name:pin(p.read_text()) for p in D.iterdir() if p.is_file()}
result={'schema':'SEROTINE91_Q12NINE_INDEPENDENT_STATIC_CHECKS_V1','status':'PASS' if all(x['pass'] for x in checks) else 'FAIL','check_count':len(checks),'checks':checks,'source_files':files,'parent_source':pin(parent),'parent_audit':pin(parent_audit),'mirror_source':pin(mirror),'partial_observed':pin(partial),'partial_requested':pin(partial[:-1]),'parent_review_observed':pin(parent_review),'parent_review_pinned':pin(parent_review[:-1]),'native_executions':0,'generator_executions':0,'inverse_orbit_queries':0,'ref_mutations':0}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'independent_static_checks.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':result['status'],'checks':len(checks),'failures':[x for x in checks if not x['pass']]}))
