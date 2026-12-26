from pathlib import Path
import hashlib,json,re,ast
ROOT=Path('/workspace/scratch/ab208c869d0b')
OUT=ROOT/'research_cache/after_four_center_core'
def dump(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(x):
 b=x.encode() if isinstance(x,str) else x
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def check(n,ok):
 checks.append({'check':n,'status':'PASS' if ok else 'FAIL'})
 if not ok:raise AssertionError(n)
pr=(OUT/'SOURCE_PACKET.json').read_text();p=json.loads(pr);f={r['path']:r['content'] for r in p['files']}
check('complete immutable packet identity',pin(pr)=={'bytes':29297,'sha256':'f95d5ae12f6ac5d88daf0c3493da5d377f1e3ee74305558a768a08556137424b','git_blob':'c1aa4891e7e6bd006864bfc15cb61dcb9a2cc1cc'})
for r in p['files']:check('packet body '+r['path'],all(pin(r['content'])[k]==r[k] for k in pin(r['content'])))
source=f['ElevenSixFourteenAfterFourCenterCore.lean.txt'];audit=f['ImportedAudit.lean.txt'];m=json.loads(f['ENDPOINTS.json']);prov=json.loads(f['PROVENANCE.json']);exp=json.loads(f['PREDICATE_EXPANSIONS.json'])
check('source exact7113',pin(source)==p['source']==m['source'] and pin(source)['sha256']=='db07660ccf4803f393edb509f95359554754b508a53569f3f68cfd991ea069c0')
check('audit exact2512',pin(audit)==p['audit']==m['audit'] and pin(audit)['sha256']=='66b7879cae91e6728489b5c4dbf327c58cb9040700bae738d46d6c408590a043')
oldp=json.loads((ROOT/'research_cache/after_four_center_gap_r1_review/SOURCE_PACKET.json').read_text());old={r['path']:r['content'] for r in oldp['files']}
helpers=old['HELPERS.lean.txt'];defs=json.loads(old['context/HELPER_INPUTS.json'])['defs']
check('exact independently reviewed R1 helper file',helpers==f['EXACT_R1_HELPERS.lean.txt'] and pin(helpers)==prov['copied_helpers'])
check('helper block appears once without changes',source.count(helpers)==1)
for key in ['outDef','eDef']:
 check('copied definition exact '+key,pin(defs[key])==prov['copied_definitions'][key] and source.count(defs[key])==1)
check('exact helper and definition concatenation',defs['outDef']+'\n'+defs['eDef']+'\n'+helpers in source)
check('two definitions only',re.findall(r'^def (\w+)',source,re.M)==['AfterFourOutgoingProfile','AfterFourEProfile'])
check('three exact private lemmas only',re.findall(r'^private theorem (\w+)',source,re.M)==['even_width_outgoing_impossible','even_e_center_value','odd_width_after_four_impossible'])
check('one public full1 theorem',re.findall(r'^theorem (\w+)',source,re.M)==['exact_after_four_profiles_force_center_gap'] and len(m['endpoints'])==len(m['type_examples'])==p['full_public_types']==1)
public=source.split('theorem exact_after_four_profiles_force_center_gap\n',1)[1].split('\n#print axioms',1)[0]
params,body=public.split(' := by\n',1);body=body.rstrip('\n')+'\n'
expected='''    (e u : Nat → Nat) (A E L j : Nat)
    (he : Admissible E e) (hAE : E=A+1) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ q, q<L → nextColumns e E q=u q)
    (hU0 : carry u L=0)
    (hLow : carry e (j+1)=1)
    (hOut : AfterFourOutgoingProfile u L (j+1))
    (hEP : AfterFourEProfile e u E (j+1))
    (hHalf : j<A/2) :
    j+1<A/2'''
check('entire public statement exact',params==expected)
check('public proof separately saved exact',body==f['PUBLIC_PROOF.lean.txt'])
check('no actual-orbit or A-row premise',not any(t in params for t in ['orbit','Canonical','Palindrome','(a :','Admissible A','Age','FirstHit']))
check('same supplied rows agreement explicit','(heu : ∀ q, q<L → nextColumns e E q=u q)' in params)
check('generic profiles use current supplied row',source.count('def AfterFourOutgoingProfile (u : Nat → Nat) (L z : Nat) : Prop :=')==1 and source.count('def AfterFourEProfile (e u : Nat → Nat) (E z : Nat) : Prop :=')==1)
expanded=params
for key,expression in [('outDef','AfterFourOutgoingProfile u L (j+1)'),('eDef','AfterFourEProfile e u E (j+1)')]:
 definition=defs[key].split(' : Prop :=',1)[1].strip();definition=re.sub(r'\bz\b','(j+1)',definition)
 check('unique expanded predicate use '+key,expanded.count(expression)==1)
 expanded=expanded.replace(expression,'('+definition+')')
 check('saved predicate expansion '+key,any(row['source']==expression and row['expanded']==definition for row in exp))
example='example\n'+expanded+' := by\n  exact '+m['endpoints'][0]+' e u A E L j he hAE hEL heg heu hU0 hLow hOut hEP hHalf\n'
check('complete full1 example expansion exact',example==m['type_examples'][0]==prov['full_imported_example'])
check('both profile names fully expanded in audit example','AfterFourOutgoingProfile' not in example and 'AfterFourEProfile' not in example)
prints=''.join('#print axioms '+n+'\n' for n in m['endpoints'])
check('native batched audit renderer exact',m['audit_layout']=='batched' and m['audit_header']+'\n'.join(m['type_examples'])+'\n'+prints==audit)
check('canonical audit renderer exact',m['audit_header']+'\n\n'.join(t.rstrip('\n') for t in m['type_examples'])+'\n\n'+prints==audit)
guard={};exec(compile(old['lean_source.py'],'unchanged_lexical_guard.py','exec'),guard)
for name,text in [('source',source),('audit',audit)]:
 clean=guard['strip'](text);check('protected lexical guard '+name,not list(guard['banned_matches'](clean)) and not list(guard['meta_matches'](clean)))
check('sole Foundation project import',guard['imports'](source)==m['imports']==['P196.Foundations.LychrelDigitSums'])
check('audit imports the new module only',guard['imports'](audit)==[m['module']])
foundation=(ROOT/'research_cache/r5_review_dependencies/LychrelDigitSums.lean.txt').read_text()
check('genuine Foundation exact source',pin(foundation)['bytes']==218799 and pin(foundation)['sha256']=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')
check('Foundation standard import only',guard['imports'](foundation)==['Std'])
for name in ['DecimalDigits','FoldedDecimal','Lychrel196','OverflowCarryNormalization','CarryHistory']:check('opened Foundation namespace '+name,('namespace '+name+'\n') in foundation)
for name in ['even_center_overflow','odd_center_no_overflow']:check('copied helper API exists '+name,re.search(r'^(?:theorem|lemma) '+name+r'\b',foundation,re.M) is not None)
check('no unavailable extra namespace','DecimalPrefixObstruction' not in source and 'DecimalPrefixObstruction' not in audit)
check('four inherited source options exact',re.findall(r'^set_option .*$',source,re.M)==['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000'])
check('wrapper exact quotient boundary','have hCenter : j+1=A/2 := by omega' in body and 'have hParity : A=2*(j+1) ∨ A=2*(j+1)+1 := by omega' in body)
check('even A calls even L helper at same j+1','even_width_outgoing_impossible u L (j+1)\n      (by omega) hOut' in body)
check('odd A calls even E helper at same j+1','odd_width_after_four_impossible e u E L (j+1)\n      he hEL heg heu hU0 (by omega) hLow hOut hEP' in body)
check('imported helper R1 numeric fixes preserved',source.count('      simp only [hTC,hTL]\n')==2 and 'simpa only [hTC,hTL] using' not in source)
check('full endpoint axiom print exact',source.count('#print axioms exact_after_four_profiles_force_center_gap')==1 and audit.count('#print axioms '+m['endpoints'][0])==1)
ast.parse(f['build_source.py']);check('text builder Python AST only',True)
findings=[
 {'finding':'Minimal closure','detail':'The module imports only the exact accepted Foundation source. Every opened namespace and the two center APIs used by the copied helpers occur there.'},
 {'finding':'Exact helper reuse','detail':'All three private helpers are byte-identical to the independently reviewed R1 block. No scalar arithmetic or carry relation is reauthored.'},
 {'finding':'Exact predicate reuse','detail':'Both definitions retain all seven outgoing alternatives and the five E-coefficient aliases, with the same actual low/reflected carries.'},
 {'finding':'Public scope','detail':'The new endpoint accepts supplied e/u rows and explicit profiles. A is a width parameter, not a selected predecessor word. The statement makes no actual196, age, orbit, palindrome or first-hit claim.'},
 {'finding':'Half-width boundary','detail':'If j<A/2 but j+1 is not strictly below A/2, natural-number arithmetic forces j+1=A/2. Quotient/remainder by two gives exactly A=2(j+1) or A=2(j+1)+1.'},
 {'finding':'Even A attachment','detail':'With E=A+1 and L=E+1, even A makes L=2((j+1)+1). The retained outgoing profile is passed to the existing even-width contradiction at z=j+1.'},
 {'finding':'Odd A attachment','detail':'Odd A makes E=2((j+1)+1). The existing odd-width helper receives the same e/u rows, growth, agreement, U nongrowth, low E carry and both profiles at z=j+1.'},
 {'finding':'No replaced carry witnesses','detail':'Both branches use the supplied carry functions directly. The wrapper introduces no replacement coefficient word or independent boolean carry variables.'},
 {'finding':'Full1 audit','detail':'The imported example is reconstructed by expanding both definitions at z=j+1. Every nested reflected index is preserved, and the exact public argument order matches.'},
 {'finding':'Validation boundary','detail':'Static byte/API/type-envelope review passes without source changes. Root-reported isolated local compilation does not replace the pending canonical gate and is not counted as reviewer execution.'}]
review={'schema':'p196-r91-after-four-center-core-independent-source-review-v1','reviewer':'support_witness_lean','verdict':'PASS_SOURCE_API_FULL1_NO_CORRECTION','module':m['module'],'packet':pin(pr),'source':pin(source),'audit':pin(audit),'metadata':pin(f['ENDPOINTS.json']),'full_public_statement':params,'complete_imported_example':example,'copied_helpers':pin(helpers),'copied_definitions':prov['copied_definitions'],'foundation':pin(foundation),'prior_helper_review':{'git_blob':'41a8bfb3c2483f1b49d9c0972f7631f88dc0ebf7','bytes':13685,'sha256':'c3e7d3d998ec85c692aa73fc5acb94630c69dc229da3ef0b088fb8fbf8cb50a9','checks':71,'findings':8},'checks':checks,'check_count':len(checks),'findings':findings,'finding_count':len(findings),'validation':{'python_static_checks_executed':True,'lexical_guard_executed':True,'generator_ast_parsed':True,'native_executions':0,'ref_mutations':0,'source_corrections':0,'canonical_native_acceptance_asserted':False}}
rr=dump(review);(OUT/'support_source_review.json').write_text(rr);(OUT/'SUPPORT_REVIEW_PIN.json').write_text(dump(pin(rr)));print(dump({'checks':len(checks),'findings':len(findings),'review':pin(rr)}))
