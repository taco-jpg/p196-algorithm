from pathlib import Path
import ast,hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parent
WORKSPACE=Path('/workspace/scratch/ab208c869d0b')
PARENT=WORKSPACE/'research_cache/actual_swapped_r_five_return'
PARENT_MOD='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveReturn'
PARENT_NAME='actual196_q_sixteen_five_nine_swapped_r_five_return'
MOD='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRReturnWidth'
NAME='actual196_q_sixteen_five_nine_swapped_r_return_width'
SOURCE_NAME='ElevenSixFourteenQSixteenFiveNineSwappedRReturnWidth.lean.txt'
ENDPOINT=MOD+'.'+NAME
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
         'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(n,d):(ROOT/n).write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
parent=(PARENT/'ElevenSixFourteenQSixteenFiveNineSwappedRFiveReturn.lean.txt').read_text()
parent_meta_raw=(PARENT/'ENDPOINTS.json').read_text()
parent_meta=json.loads(parent_meta_raw)
parent_audit=(PARENT/'ImportedAudit.lean.txt').read_text()
parent_con_raw=(PARENT/'CONSTRUCTION.json').read_text()
parent_con=json.loads(parent_con_raw)
assert pin(parent)=={'bytes':29569,'sha256':'6ff5b12988b915fd3d7a28f5bb1530f83da09cd29c4281bc2348bd0f63fb511b','git_blob':pin(parent)['git_blob']}
assert pin(parent_audit)['sha256']=='36d2fe82b93414d1cd1263b3b46ca4fcc4fdf9238127ec2b493ff21943da289c'
parent_type=parent.split('theorem '+PARENT_NAME+'\n',1)[1].split(' := by\n',1)[0]
premises,parent_goal=parent_type.split(' :\n',1)
parent_exp=parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n',1)[0]
epremises,expanded_parent_goal=parent_exp.split(' :\n',1)
assert premises==epremises
extra=(ROOT/'NEW_CONSEQUENCE.lean.txt').read_text().rstrip()
old_inner=parent_con['new_piece']
old_expanded_inner=parent_con['expanded_new_piece']
assert parent_con['added_conclusion'].endswith(old_inner)
assert parent_con['expanded_added_conclusion'].endswith(old_expanded_inner)
assert old_inner.endswith(')') and old_expanded_inner.endswith(')')
new_inner=old_inner[:-1]+' ∧\n'+extra+')'
new_expanded_inner=old_expanded_inner[:-1]+' ∧\n'+extra+')'
added=parent_con['added_conclusion'][:-len(old_inner)]+new_inner
expanded_added=parent_con['expanded_added_conclusion'][:-len(old_expanded_inner)]+new_expanded_inner
goal='    (\n'+parent_goal+'\n    ) ∧ (\n'+added+'\n    )'
expanded_goal='    (\n'+expanded_parent_goal+'\n    ) ∧ (\n'+expanded_added+'\n    )'
opens=parent_meta['audit_header'].split('\n',1)[1]
prelude=('import '+PARENT_MOD+'\n\n'
 '/-! SAME selected conditional return: exact width and parity consequence.\n'
 'Every original branch, x/r/n field, and full returned state remains retained. -/\n'
 'namespace '+MOD+'\n'+opens)
helpers=(ROOT/'ARITHMETIC_HELPERS.lean.txt').read_text()
proof=(ROOT/'PUBLIC_PROOF.lean.txt').read_text()
public_header='theorem '+NAME+'\n'+premises+' :\n'+goal+' := by\n'
sections=[prelude,helpers,public_header,proof,'\n#print axioms '+NAME+'\n\nend '+MOD+'\n']
source=''.join(sections)
audit_header='import '+MOD+'\n'+opens
example='example\n'+premises+' :\n'+expanded_goal+' := by\n  exact '+ENDPOINT+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit=audit_header+example+'\n#print axioms '+ENDPOINT+'\n'
meta={'module':MOD,'imports':[PARENT_MOD],'endpoints':[ENDPOINT],
      'audit_layout':'batched','audit_header':audit_header,'type_examples':[example],
      'source':pin(source),'audit':pin(audit),'status':'SOURCE_ONLY_SAME_SELECTED_RETURN_WIDTH_PARITY_NATIVE_PENDING'}
(ROOT/SOURCE_NAME).write_text(source)
(ROOT/'ImportedAudit.lean.txt').write_text(audit)
(ROOT/'ADDED_CONCLUSION.lean.txt').write_text(added+'\n')
(ROOT/'PARENT_PUBLIC_TYPE.lean.txt').write_text(parent_type+'\n')
dump('ENDPOINTS.json',meta)
guard_raw=(PARENT/'lean_source.py').read_text();(ROOT/'lean_source.py').write_text(guard_raw)
spec=importlib.util.spec_from_file_location('actual_return_width_guard',ROOT/'lean_source.py')
guard=importlib.util.module_from_spec(spec);spec.loader.exec_module(guard)
checks=[]
def check(n,ok):checks.append({'name':n,'passed':bool(ok)})
check('exact actual return parent source',pin(parent)['bytes']==29569)
check('exact full parent audit',pin(parent_audit)['bytes']==139135)
check('public premises unchanged',source.split('theorem '+NAME+'\n',1)[1].split(' :\n',1)[0]==premises)
check('whole original parent first conjunct',goal.startswith('    (\n'+parent_goal+'\n    ) ∧ (\n'))
check('whole expanded original parent first conjunct',expanded_goal.startswith('    (\n'+expanded_parent_goal+'\n    ) ∧ (\n'))
check('all old selected fields retained before final strengthening',added.startswith(parent_con['added_conclusion'][:-1]+' ∧\n'))
check('all expanded old selected fields retained',expanded_added.startswith(parent_con['expanded_added_conclusion'][:-1]+' ∧\n'))
check('only final outer closing parenthesis moved',new_inner==old_inner[:-1]+' ∧\n'+extra+')')
check('same x r selected once',proof.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he')==1)
check('same n selected once',proof.count('hRun hQNextNine hThirteen')==1)
check('all x r fields returned','hNo,hNext,hSecondGap,hNoSecond,?_⟩' in proof)
check('all n fields including complete return returned','n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned,?_⟩' in proof)
check('no alternative witness selection',not re.search(r'\bchoose\b|Classical\.choose',proof))
check('odd terminal and all original F profiles preserved','OddCenterExitProfile' in new_inner and new_expanded_inner.count('f (i-1)=')==3)
check('new consequence uses only existing U5 following Q9 guard',extra.startswith('            (u (((x+2)+n)+1)=5 →\n              Q ((((x+2)+n)+1)+1)=9 →'))
check('exact bound includes r and n','40+2*r+2*n≤L' in extra)
check('exact x-index bound retained','2*x+2*n+14≤L' in extra)
check('r n parity retained','r%2=0 ∧ n%2=0' in extra)
check('return index parity is exactly i plus3','(((((x+2)+n)+1)+1)+1)%2=0' in extra)
check('new bound derives from return profile', 'have hReturn := hReturned hFive hFollowingQ' in proof and 'have hm := hReturn.1' in proof)
check('Nat width arithmetic isolated',helpers.count('private theorem return_width')==1 and 'omega' not in proof)
check('width uses only retained exact widths and room','return_width A E L x r n hxr hEA hLE hm' in proof)
check('old phase transferred by exact recursion equivalence','(uniform_phase_eq 4 r).symm.trans hPhaseFour' in proof)
check('selected modified point used exactly','hPoints n (Nat.le_refl n)' in proof)
check('phase5 derived from seventh point field','_hFourProfile,hIncomingFive,_hNine' in proof and 'hIncomingFive hFive' in proof)
check('n parity uses actual incoming phase equality','phase_five_even n hFiveProfile.1' in proof)
check('return parity uses same x r n','return_parity x r n hxr hrEven hnEven' in proof)
check('only two private arithmetic inductions',helpers.count('induction n with')==2 and 'induction ' not in proof)
check('original physical state is not re-proved','carry ' not in helpers and 'Admissible' not in helpers)
check('no source-side new physical premise',all(s not in premises for s in ['hFive','hFollowingQ','hReturn','hxr','hrEven']))
check('no changed actual-orbit premise',premises==parent_con['original_public_arguments'])
check('no new canonical row selected','canonical_exists' not in proof and 'representation_next' not in proof)
check('no new orbit or inverse query',not re.search(r'#eval|native_decide|interval_cases',source))
check('sole direct parent import',guard.imports(source)==[PARENT_MOD])
check('single public endpoint',re.findall(r'^theorem (\w+)',source,re.M)==[NAME])
check('single full imported example',len(re.findall(r'^example$',audit,re.M))==1)
check('inherited predicates fully expanded',not re.search(r'\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile|SwappedRFrame|SwappedRPoint|OddCenterExitProfile|FiveFollowingProfile|FiveNineReturnProfile)\b',example))
check('native audit renderer exact',audit==audit_header+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints']))
check('trimmed audit renderer exact',audit==audit_header+example.rstrip()+'\n\n#print axioms '+ENDPOINT+'\n')
check('example has one terminal LF',example.endswith('\n') and not example.endswith('\n\n'))
check('parentheses balanced',source.count('(')==source.count(')') and audit.count('(')==audit.count(')'))
check('source lexical guard',not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical guard',not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
ast.parse(Path(__file__).read_text());check('generator syntax parsed',True)
assert all(c['passed'] for c in checks),[c['name'] for c in checks if not c['passed']]
activity={'compiler_processes':0,'checker_processes':0,'old_native_executions':0,'assignment_searches':0,
          'inverse_orbit_queries':0,'ref_mutations':0,'canonical_acceptance_claim':False}
dump('AUTHOR_CHECKS.json',{'status':'PASS_STATIC_ONLY_NATIVE_PENDING','count':len(checks),'checks':checks,
                         'source':pin(source),'audit':pin(audit),**activity})
dump('CONSTRUCTION.json',{'module':MOD,'original_public_arguments':premises,
 'retained_parent_goal':parent_goal,'retained_expanded_parent_goal':expanded_parent_goal,
 'added_conclusion':added,'expanded_added_conclusion':expanded_added,
 'new_piece':new_inner,'expanded_new_piece':new_expanded_inner,'new_consequence':extra,
 'source_sections':sections,'source':pin(source),'audit':pin(audit)})
reviewpath=WORKSPACE/'research_cache/actual_swapped_r_five_return_review/support_source_review.json'
review=reviewpath.read_text()
assert pin(review)['sha256']=='c866185f6f4176276df271998a76ad8a124ed3f853ba620a79103cbfa1c70545'
dump('PROVENANCE.json',{'status':'SOURCE_ONLY_REVIEW_AND_CANONICAL_NATIVE_PENDING','author':'direct196_frontier',
 'source':pin(source),'audit':pin(audit),'dependencies':[
 {'module':PARENT_MOD,'packet_blob':'a0b636bf23a2a86761664d2652c198acb72abc7c','source':pin(parent),'audit':pin(parent_audit),
  'independent_review':{'status':'PASS165+16','blob':'e6ffb705f646ea787e420487a1d51515052f3875',**pin(review)},'canonical_status':'PENDING'}],
 'source_corpora_owner_for_earlier_modified_run':'bc04edfb8ee8017a204a0261868aa49416c92206',
 'symbolic_ordering_bundle':'e50e04df23ef4a9d08ff7ef422e41be6e3261f6c',
 'scope':'Original actual premises and whole parent retained. SAME x/r/n. Only the existing modified-U5/following-Q9 return arm gains exact width and parity consequences. No conflict with the earlier x+2 exclusion is asserted.',
 **activity})
contexts={'ActualFiveReturn.lean.txt':parent,'ActualFiveReturn.ENDPOINTS.json':parent_meta_raw,
 'ActualFiveReturn.ImportedAudit.lean.txt':parent_audit,'ActualFiveReturn.CONSTRUCTION.json':parent_con_raw,
 'ActualFiveReturn.support_source_review.json':review}
(ROOT/'context').mkdir(exist_ok=True)
for n,s in contexts.items():(ROOT/'context'/n).write_text(s)
names=[SOURCE_NAME,'ImportedAudit.lean.txt','ENDPOINTS.json','PUBLIC_PROOF.lean.txt','ARITHMETIC_HELPERS.lean.txt',
 'NEW_CONSEQUENCE.lean.txt','ADDED_CONCLUSION.lean.txt','PARENT_PUBLIC_TYPE.lean.txt','AUTHOR_CHECKS.json',
 'CONSTRUCTION.json','PROVENANCE.json','PROOF.md','build_source.py','lean_source.py']+['context/'+n for n in contexts]
files={n:(ROOT/n).read_text() for n in names}
dump('SOURCE_PACKET.json',{'schema':'p196-actual-selected-swapped-r-return-width-v1',
 'status':'SOURCE_ONLY_REVIEW_AND_NATIVE_PENDING','module':MOD,'files':files,
 'pins':{n:pin(s) for n,s in files.items()},'file_count':len(files),'author_check_count':len(checks),
 'source':pin(source),'audit':pin(audit),**activity})
dump('FREEZE.json',{'module':MOD,'source':pin(source),'audit':pin(audit),
 'metadata':pin((ROOT/'ENDPOINTS.json').read_bytes()),'packet':pin((ROOT/'SOURCE_PACKET.json').read_bytes()),
 'files':len(files),'checks':len(checks),**activity})
print((ROOT/'FREEZE.json').read_text())
