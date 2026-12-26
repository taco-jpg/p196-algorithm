from pathlib import Path
import ast,hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
PARENT=BASE/'actual_swapped_r_nine_run'
GENERIC=BASE/'swapped_r_five_return'
PARENT_MOD='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRRun'
PARENT_NAME='actual196_q_sixteen_five_nine_swapped_r_run'
GENERIC_MOD='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn'
MOD='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveReturn'
NAME='actual196_q_sixteen_five_nine_swapped_r_five_return'
SOURCE_NAME='ElevenSixFourteenQSixteenFiveNineSwappedRFiveReturn.lean.txt'
ENDPOINT=MOD+'.'+NAME


def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
         'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}


def dump(n,d):(ROOT/n).write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')


def atom(s,p):
 while s[p].isspace():p+=1
 begin=p
 if s[p]=='(':
  level=0
  while True:
   level+=(s[p]=='(')-(s[p]==')');p+=1
   if level==0:return s[begin:p],p
   assert p<len(s)
 m=re.match(r"[A-Za-z_][A-Za-z0-9_']*|[0-9]+",s[p:]);assert m,s[p:p+80]
 return m.group(),p+len(m.group())


def expand(s,defs):
 s=s.replace('ElevenSixFourteenSwappedRFiveNineReturn.FiveNineReturnProfile','FiveNineReturnProfile')
 rx=re.compile(r'\b('+'|'.join(sorted(defs,key=len,reverse=True))+r')\b');uses=[]
 while m:=rx.search(s):
  assert len(uses)<300
  d=defs[m.group()];args=[];end=m.end()
  for _ in d['parameters']:
   a,end=atom(s,end);args.append(a)
  body='(\n'+''.join('let '+p+' := '+a+';\n' for p,a in zip(d['parameters'],args))
  body+=re.sub(r'^(\s*let [^\n]+)$',r'\1;',d['body'],flags=re.M)+'\n)'
  uses.append({'name':m.group(),'arguments':args})
  s=s[:m.start()]+body+s[end:]
 return s,uses


parent=(PARENT/'ElevenSixFourteenQSixteenFiveNineSwappedRRun.lean.txt').read_text()
parent_meta_raw=(PARENT/'ENDPOINTS.json').read_text()
parent_meta=json.loads(parent_meta_raw)
parent_audit=(PARENT/'ImportedAudit.lean.txt').read_text()
parent_con_raw=(PARENT/'CONSTRUCTION.json').read_text()
parent_con=json.loads(parent_con_raw)
generic=(GENERIC/'ElevenSixFourteenSwappedRFiveNineReturn.lean.txt').read_text()
generic_meta_raw=(GENERIC/'ENDPOINTS.json').read_text()
generic_audit=(GENERIC/'ImportedAudit.lean.txt').read_text()
generic_types_raw=(GENERIC/'TYPE_EXPANSIONS.json').read_text()
defs=json.loads(generic_types_raw)['definitions']
assert pin(parent)['sha256']=='bc247bd04fe16af38925a356a71aa786802e4eae2d1e8dd79497c7e1b5a66ff2'
assert pin(parent_audit)['sha256']=='a8477a7988c2e59c6d509328a3b0e1e3e72b48a9e4adacec66d92af0fc90d77a'
assert pin(generic)['sha256']=='17be3672c9378a93d601f2fd9d4c3d5d274d320a420cc5c32edc238ca86c1fbb'
assert pin(generic_audit)['sha256']=='334984cbff81cce275a9f3a734e2d975530e59adc3f96b0c3f173d9a34c6ec04'
parent_type=parent.split('theorem '+PARENT_NAME+'\n',1)[1].split(' := by\n',1)[0]
premises,parent_goal=parent_type.split(' :\n',1)
parent_exp=parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n',1)[0]
epremises,expanded_parent_goal=parent_exp.split(' :\n',1)
assert premises==epremises
extra=(ROOT/'NEW_CONSEQUENCE.lean.txt').read_text().rstrip()
expanded_extra,replacements=expand(extra,defs)
old_inner=parent_con['new_piece']
old_expanded_inner=parent_con['expanded_new_piece']
assert parent_con['added_conclusion'].endswith(old_inner)
assert parent_con['expanded_added_conclusion'].endswith(old_expanded_inner)
assert old_inner.endswith(')') and old_expanded_inner.endswith(')')
new_inner=old_inner[:-1]+' ∧\n'+extra+')'
new_expanded_inner=old_expanded_inner[:-1]+' ∧\n'+expanded_extra+')'
added=parent_con['added_conclusion'][:-len(old_inner)]+new_inner
expanded_added=parent_con['expanded_added_conclusion'][:-len(old_expanded_inner)]+new_expanded_inner
goal='    (\n'+parent_goal+'\n    ) ∧ (\n'+added+'\n    )'
expanded_goal='    (\n'+expanded_parent_goal+'\n    ) ∧ (\n'+expanded_added+'\n    )'
opens=parent_meta['audit_header'].split('\n',1)[1]
prelude=('import '+PARENT_MOD+'\nimport '+GENERIC_MOD+'\n\n'
 '/-! SAME selected actual witness and the conditional five-exit return.\n'
 'All prior x/r/n fields and every other branch remain retained. Only the\n'
 'existing U5/Q9 arm receives the original phase-4 state and internal center room. -/\n'
 'namespace '+MOD+'\n'+opens)
helpers=(ROOT/'INTERIOR_PROJECTION.lean.txt').read_text()
proof=(ROOT/'PUBLIC_PROOF.lean.txt').read_text()
public_header='theorem '+NAME+'\n'+premises+' :\n'+goal+' := by\n'
sections=[prelude,helpers,public_header,proof,'\n#print axioms '+NAME+'\n\nend '+MOD+'\n']
source=''.join(sections)
audit_header='import '+MOD+'\n'+opens
example='example\n'+premises+' :\n'+expanded_goal+' := by\n  exact '+ENDPOINT+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit=audit_header+example+'\n#print axioms '+ENDPOINT+'\n'
meta={'module':MOD,'imports':[PARENT_MOD,GENERIC_MOD],'endpoints':[ENDPOINT],
      'audit_layout':'batched','audit_header':audit_header,'type_examples':[example],
      'source':pin(source),'audit':pin(audit),'status':'SOURCE_ONLY_CONDITIONAL_RETURN_SAME_SELECTED_X_R_N_NATIVE_PENDING'}
(ROOT/SOURCE_NAME).write_text(source)
(ROOT/'ImportedAudit.lean.txt').write_text(audit)
(ROOT/'ADDED_CONCLUSION.lean.txt').write_text(added+'\n')
(ROOT/'PARENT_PUBLIC_TYPE.lean.txt').write_text(parent_type+'\n')
dump('ENDPOINTS.json',meta)
dump('TYPE_EXPANSIONS.json',{'definition_source':pin(generic),'definitions':defs,
                           'new_consequence':extra,'expanded_new_consequence':expanded_extra,
                           'replacements':replacements})
guard_raw=(PARENT/'lean_source.py').read_text();(ROOT/'lean_source.py').write_text(guard_raw)
spec=importlib.util.spec_from_file_location('actual_five_return_guard',ROOT/'lean_source.py')
guard=importlib.util.module_from_spec(spec);spec.loader.exec_module(guard)
checks=[]


def check(n,ok):checks.append({'name':n,'passed':bool(ok)})


check('exact actual parent source',pin(parent)['bytes']==32343)
check('exact actual parent full audit',pin(parent_audit)['bytes']==108304)
check('exact generic return source',pin(generic)['bytes']==14688)
check('exact generic return full audit',pin(generic_audit)['bytes']==6234)
check('public premises unchanged',source.split('theorem '+NAME+'\n',1)[1].split(' :\n',1)[0]==premises)
check('whole original parent first conjunct',goal.startswith('    (\n'+parent_goal+'\n    ) ∧ (\n'))
check('whole expanded original parent first conjunct',expanded_goal.startswith('    (\n'+expanded_parent_goal+'\n    ) ∧ (\n'))
check('all original selected fields retained before last existential strengthening',added.startswith(parent_con['added_conclusion'][:-1]+' ∧\n'))
check('all expanded selected fields retained before last existential strengthening',expanded_added.startswith(parent_con['expanded_added_conclusion'][:-1]+' ∧\n'))
check('only final outer closing parenthesis is moved',new_inner==old_inner[:-1]+' ∧\n'+extra+')')
check('same x r selected once',proof.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he')==1)
check('same n selected once',proof.count('hRun hQNextNine hThirteen')==1)
check('same x r returned with all old fields','hNo,hNext,hSecondGap,hNoSecond,?_⟩' in proof)
check('same n returned with all old finite fields','n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,?_⟩' in proof)
check('no new selection or changed witness',not re.search(r'\bchoose\b|Classical\.choose',proof))
check('every odd terminal profile remains in the original strengthened body','OddCenterExitProfile' in new_inner and 'hTerminal' in proof)
check('all three original F profiles remain in expanded strengthened body',new_expanded_inner.count('f (i-1)=')==3)
check('new consequence conditional on same U5 and following Q9',extra.startswith('            (u (((x+2)+n)+1)=5 →\n              Q ((((x+2)+n)+1)+1)=9 →'))
check('no new actual premise added',all(s not in premises for s in ['hFive','hFollowingQ','hBeforeExit']))
check('U5 strict exit room derived from actual odd U4 profile','five_exit_is_interior' in proof and 'hTerminal hFive' in proof)
check('odd terminal U4 extracted at exact tenth profile field','_hACoefficient,_hECoefficient,_hENext,hFour,_hRest' in helpers)
check('same A E U admissibility derived from original canonical witnesses',proof.count('NormalizationBridge.canonical_admissible')==3)
check('no new canonical row selected','canonical_exists' not in proof and 'representation_next' not in proof)
check('global smallness follows original same-row projection','hContinuationParent := hparent.1.1.1' in proof and 'hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1' in proof)
check('one public generic return application',proof.count('same_rows_five_nine_returns_original_state')==1)
check('actual calls retain original clocks and growth agreements','haAdm heAdm hu hEA hLE hag heg hae heu hcU hcT hcR hcQ hcS hcZ' in proof)
check('actual calls reuse exact preceding full profile','hSmall hBeforeExit (hFiveFollowing hFive)' in proof)
check('complete original return state expanded','a i = k + 9 * carry a (A-i)' in expanded_extra)
check('same returned U14 T9 R9 Q9 full profile expanded','u m=14 ∧ T m=9 ∧ R m=9 ∧ Q m=9' in expanded_extra)
check('returned strict half room included','m<A/2' in expanded_extra)
check('ordinary Q ports and point profile fully expanded','q (i-1)=9' in expanded_extra and 'w i=9' in expanded_extra)
check('same selected n used by return profile','u A E L ((x+2)+n)' in extra)
check('no scalar reproof or assignment search',not re.search(r'#eval|native_decide|interval_cases',source))
check('no new finite induction','induction ' not in source)
check('only parent and generic module imports',guard.imports(source)==[PARENT_MOD,GENERIC_MOD])
check('single public endpoint',re.findall(r'^theorem (\w+)',source,re.M)==[NAME])
check('single expanded imported type',len(re.findall(r'^example$',audit,re.M))==1)
check('all new predicates expanded',all(not re.search(r'\b'+n+r'\b',expanded_extra) for n in defs))
check('all inherited predicates expanded',not re.search(r'\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile|SwappedRFrame|SwappedRPoint|OddCenterExitProfile|FiveFollowingProfile)\b',example))
check('native renderer exact',audit==audit_header+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints']))
check('trimmed renderer exact',audit==audit_header+example.rstrip()+'\n\n#print axioms '+ENDPOINT+'\n')
check('example ends in one LF',example.endswith('\n') and not example.endswith('\n\n'))
check('balanced parentheses',source.count('(')==source.count(')') and audit.count('(')==audit.count(')'))
check('source lexical guard',not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical guard',not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
ast.parse(Path(__file__).read_text());check('generator syntax parsed',True)
assert all(c['passed'] for c in checks),[c['name'] for c in checks if not c['passed']]
activity={'compiler_processes':0,'checker_processes':0,'old_native_executions':0,
          'assignment_searches':0,'inverse_orbit_queries':0,'ref_mutations':0,'canonical_acceptance_claim':False}
dump('AUTHOR_CHECKS.json',{'status':'PASS_STATIC_ONLY_NATIVE_PENDING','count':len(checks),
                         'checks':checks,'source':pin(source),'audit':pin(audit),**activity})
dump('CONSTRUCTION.json',{'module':MOD,'original_public_arguments':premises,
 'retained_parent_goal':parent_goal,'retained_expanded_parent_goal':expanded_parent_goal,
 'added_conclusion':added,'expanded_added_conclusion':expanded_added,
 'new_piece':new_inner,'expanded_new_piece':new_expanded_inner,'new_consequence':extra,
 'expanded_new_consequence':expanded_extra,'source_sections':sections,'source':pin(source),'audit':pin(audit)})
dump('PROVENANCE.json',{'status':'SOURCE_ONLY_REVIEW_AND_CANONICAL_NATIVE_PENDING','author':'direct196_frontier',
 'source':pin(source),'audit':pin(audit),'dependencies':[
  {'module':PARENT_MOD,'packet_blob':'bf63a5281d11bb931970c1002615beae1807ea8a','source':pin(parent),
   'audit':pin(parent_audit),'independent_review':'PENDING_FULL1','canonical_status':'PENDING'},
  {'module':GENERIC_MOD,'packet_blob':'4e469d3573aacf27cc63099df2b7fa5ce5c99b3a','source':pin(generic),
   'audit':pin(generic_audit),'independent_review':'PENDING_FULL1','canonical_status':'PENDING'}],
 'scope':'Original actual hypotheses and whole parent retained. SAME x/r/n, full modified finite run and all odd/Q2/Q4 arms retained. The existing U5 and following Q9 arm gains the original phase4 state strictly before the SAME center.',
 **activity})
contexts={'ActualSwappedRRun.lean.txt':parent,'ActualSwappedRRun.ENDPOINTS.json':parent_meta_raw,
 'ActualSwappedRRun.ImportedAudit.lean.txt':parent_audit,'ActualSwappedRRun.CONSTRUCTION.json':parent_con_raw,
 'GenericFiveReturn.lean.txt':generic,'GenericFiveReturn.ENDPOINTS.json':generic_meta_raw,
 'GenericFiveReturn.ImportedAudit.lean.txt':generic_audit,'GenericFiveReturn.TYPE_EXPANSIONS.json':generic_types_raw}
(ROOT/'context').mkdir(exist_ok=True)
for n,s in contexts.items():(ROOT/'context'/n).write_text(s)
names=[SOURCE_NAME,'ImportedAudit.lean.txt','ENDPOINTS.json','PUBLIC_PROOF.lean.txt',
 'INTERIOR_PROJECTION.lean.txt','NEW_CONSEQUENCE.lean.txt','ADDED_CONCLUSION.lean.txt',
 'PARENT_PUBLIC_TYPE.lean.txt','TYPE_EXPANSIONS.json','AUTHOR_CHECKS.json','CONSTRUCTION.json',
 'PROVENANCE.json','PROOF.md','build_source.py','lean_source.py']+['context/'+n for n in contexts]
files={n:(ROOT/n).read_text() for n in names}
dump('SOURCE_PACKET.json',{'schema':'p196-actual-selected-swapped-r-five-return-v1',
 'status':'SOURCE_ONLY_REVIEW_AND_NATIVE_PENDING','module':MOD,'files':files,
 'pins':{n:pin(s) for n,s in files.items()},'file_count':len(files),'author_check_count':len(checks),
 'source':pin(source),'audit':pin(audit),**activity})
dump('FREEZE.json',{'module':MOD,'source':pin(source),'audit':pin(audit),
 'metadata':pin((ROOT/'ENDPOINTS.json').read_bytes()),'packet':pin((ROOT/'SOURCE_PACKET.json').read_bytes()),
 'files':len(files),'checks':len(checks),**activity})
print((ROOT/'FREEZE.json').read_text())
