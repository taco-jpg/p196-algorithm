from pathlib import Path
import ast, hashlib, importlib.util, json, re

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
GENERIC=BASE/'swapped_r_nine_run'
UNIFORM=BASE.parent/'support_recovery_v16/uniform_nine_run_center_review/context/ElevenSixFourteenUniformNineRun.lean.txt'
MOD='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn'
NAME='same_rows_five_nine_returns_original_state'
ENDPOINT=MOD+'.'+NAME
SOURCE_NAME='ElevenSixFourteenSwappedRFiveNineReturn.lean.txt'
IMPORTS=['P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun',
         'P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun']


def pin(raw):
    b=raw.encode() if isinstance(raw,str) else raw
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}


def dump(name,value):
    (ROOT/name).write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')


def atom(s,p):
    while s[p].isspace(): p+=1
    start=p
    if s[p]=='(':
        level=0
        while True:
            level+=(s[p]=='(')-(s[p]==')');p+=1
            if level==0: return s[start:p],p
            assert p<len(s)
    m=re.match(r"[A-Za-z_][A-Za-z0-9_']*|[0-9]+",s[p:])
    assert m,s[p:p+80]
    return m.group(),p+len(m.group())


def expand(raw,defs):
    rx=re.compile(r'\b('+'|'.join(sorted(defs,key=len,reverse=True))+r')\b')
    used=[]
    while m:=rx.search(raw):
        assert len(used)<300
        d=defs[m.group()]; args=[];end=m.end()
        for _ in d['parameters']:
            a,end=atom(raw,end);args.append(a)
        body='(\n'+''.join('let '+p+' := '+a+';\n' for p,a in zip(d['parameters'],args))
        body+=re.sub(r'^(\s*let [^\n]+)$',r'\1;',d['body'],flags=re.M)+'\n)'
        used.append({'name':m.group(),'arguments':args})
        raw=raw[:m.start()]+body+raw[end:]
    return raw,used


generic=(GENERIC/'ElevenSixFourteenSwappedRNineRun.lean.txt').read_text()
gmeta_raw=(GENERIC/'ENDPOINTS.json').read_text()
uniform=UNIFORM.read_text()
assert pin(generic)['sha256']=='b152915a56d9e3a3963c3b0df4547edf98c01955965d82bb2538b5981dd16446'
assert pin(uniform)['sha256']=='b7061b76884f419d0beb6193a55475b2ebc5e37d596f033ceb4a78586c15f921'
copied=(GENERIC/'fragment_baseHelpers.lean.txt').read_text().split('private theorem next_room_of_zero_low',1)[0]
(ROOT/'COPIED_HELPERS.lean.txt').write_text(copied)
scalar=(ROOT/'SCALAR_AND_OUTGOING.lean.txt').read_text()
incoming=(ROOT/'INCOMING_AND_CENTER.lean.txt').read_text()
profile=(ROOT/'PROFILE_DEFINITION.lean.txt').read_text()
endpoint=(ROOT/'PUBLIC_ENDPOINT.lean.txt').read_text()
opens=('open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n'
       'open DecimalPrefixObstruction\n'
       'open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun\n'
       'open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun\n'
       'open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix\n'
       'set_option autoImplicit false\nset_option Elab.async false\n'
       'set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n')
prelude=(''.join('import '+m+'\n' for m in IMPORTS)+'\n'
         '/-! Conditional return after the modified-R five exit.\n'
         'The complete preceding profile is retained. Q=9 returns the SAME A/E/U\n'
         'rows to the original phase-4 NineRunState strictly before the center.\n'
         'The Q=2/4 alternatives and the separate odd U4/Q1 terminal family are not removed. -/\n'
         'namespace '+MOD+'\n'+opens)
sections=[prelude,copied,scalar,incoming,profile,endpoint,
          '#print axioms '+NAME+'\n\nend '+MOD+'\n']
source=''.join(sections)
original_type=endpoint.split('theorem '+NAME+'\n',1)[1].split(' := by\n',1)[0]
premises=original_type.split(' :\n',1)[0]
names=[];p=0
while p<len(premises):
    while p<len(premises) and premises[p].isspace():p+=1
    if p==len(premises):break
    group,p=atom(premises,p)
    names+=group[1:-1].split(':')[0].split()
defs=json.loads((GENERIC/'TYPE_EXPANSIONS.json').read_text())['definitions']
state_decl='def NineRunState '+uniform.split('def NineRunState ',1)[1].split('\n\n',1)[0]
defs['NineRunState']={'parameters':['a','e','u','A','E','L','i','k'],
                      'body':state_decl.split(' : Prop :=\n',1)[1],'declaration':state_decl}
defs['FiveNineReturnProfile']={'parameters':['a','e','u','A','E','L','i'],
                              'body':profile.split(' : Prop :=\n',1)[1].rstrip(),
                              'declaration':profile.rstrip()}
expanded,used=expand(original_type,defs)
audit_header='import '+MOD+'\n'+opens
example='example\n'+expanded+' := by\n  exact '+ENDPOINT+' '+' '.join(names)+'\n'
audit=audit_header+example+'\n#print axioms '+ENDPOINT+'\n'
meta={'module':MOD,'imports':IMPORTS,'endpoints':[ENDPOINT],
      'audit_layout':'batched','audit_header':audit_header,'type_examples':[example],
      'source':pin(source),'audit':pin(audit),
      'status':'SOURCE_ONLY_CONDITIONAL_RETURN_SAME_ROWS_ALL_OTHER_ARMS_RETAINED'}
(ROOT/SOURCE_NAME).write_text(source)
(ROOT/'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json',meta)
dump('TYPE_EXPANSIONS.json',{'definitions':defs,'original_type':original_type,
                           'expanded_type':expanded,'replacements':used,'arguments':names})
guard_raw=(BASE/'after_four_no_second_return/lean_source.py').read_text()
(ROOT/'lean_source.py').write_text(guard_raw)
spec=importlib.util.spec_from_file_location('five_return_guard',ROOT/'lean_source.py')
guard=importlib.util.module_from_spec(spec);spec.loader.exec_module(guard)
checks=[]


def check(label,ok):checks.append({'name':label,'passed':bool(ok)})


check('exact full3 generic source used',pin(generic)['bytes']==51722)
check('exact original state source used',pin(uniform)['bytes']==19288)
check('three helpers copied without body changes',all(copied.split('private theorem '+n,1)[1].split('private theorem ',1)[0].rstrip() in generic for n in ['back_equation','growth_identity','middle_phase_of_nine']))
check('original NineRunState definition copied into type expansion literally',defs['NineRunState']['declaration'] in uniform)
check('only two existing direct imports',guard.imports(source)==IMPORTS)
check('sole public full1 endpoint',re.findall(r'^theorem (\w+)',source,re.M)==[NAME])
check('no new free-bit public replacement',not any(s in premises for s in ['eta','theta','phi','hBound','hUB :','hTL :']))
check('all public carries belong to actual rows',all(s in premises for s in ['carry u L=0','carry (nextColumns u L) L=0','carry (nextColumns (nextColumns u L) L) L=0']))
check('public upper bound not assumed','u (j+1)≤14' not in premises and '(hBound' not in premises)
check('upper bound derived from E growth and decimal output','hUBound : u (j+1)≤14 := by omega' in incoming and 'output_bounded e (j+1)' in incoming)
check('complete FiveFollowingProfile retained first','FiveFollowingProfile a e u A E L i ∧\n    (' in original_type)
check('new result is explicitly conditional on same Q9','L ((i+1)+1)=9 →' in original_type)
check('Q2 Q4 original output arms remain in imported profile',defs['FiveFollowingProfile']['body'].count('(Q j=2 ∨ Q j=4)')==1)
check('existing Q2 Q4 arm excluded only inside Q9 proof','change Q j=2 ∨ Q j=4 at hBad' in endpoint and endpoint.index('intro hQNine')<endpoint.index('rcases hOutputs'))
check('scalar uses three actual reflected equations',all(s in scalar for s in ['1=(x+eta)/10','1=(t+theta)/10','1=(r+phi)/10']))
check('scalar states exact U14 T9 R9 Q9 return','x=14 ∧ eta=0 ∧ t=9 ∧ theta=1 ∧ r=9 ∧ phi=1 ∧ q=9' in scalar)
check('scalar excludes x9 then bounds x from T-back equation','have hxTen' in scalar and 'have hTBalance : t+20=2*x+1+eta' in scalar)
check('no assignment loop or exhaustive carry census',not re.search(r'#eval|native_decide|interval_cases|List\\.range',source))
check('outgoing wrapper derives admissible T and R',scalar.count('NormalizationBridge.admissible_next')==2)
check('outgoing wrapper applies original nongrowth emission three times',scalar.count('folded_emission_no_overflow')==3)
check('all scalar bits supplied by actual carry_bounded',scalar.count('carry_bounded')==3)
check('E9 and both reflected cuts one derived from SAME E','hENine : e (j+1)=9' in incoming and 'hEBOne : carry e (E-(j+1))=1' in incoming and 'hEBNextOne : carry e (E-((j+1)+1))=1' in incoming)
check('A phase4 uses copied middle_phase lemma at phase5','middle_phase_of_nine\n    (a (j+1)) 5' in incoming)
check('original 13 state fields constructed in order','Or.inl rfl,hAState,hALN,hENine,hELN,hEBOne,hEBNextOne,\n    hULN,hUBN,hTLN,hTBN,hRLN,hRBN' in incoming)
check('following column room derived from half bound','return_room A i hBefore' in endpoint)
check('even previous-center obstruction uses actual A0 A1 cut','rw [hIndex] at hAB' in incoming)
check('odd previous-center obstruction uses E4 E9 reflection','rw [hIndex,hE4,hENine] at hReflect' in incoming)
check('original state equality at center uses exact R or E ports','rw [hIndex] at hRB' in incoming and 'rw [hIndex] at hEBackNext' in incoming)
check('strict returned room concluded internally','have hMBefore : j+1<A/2 := by omega' in endpoint)
check('same ordinary Q ports propagated from original Q9','ordinary_nine_prefix_boundary Q L j hQAdm hj0 hQg hS0 hZ0' in endpoint)
check('prefix call uses one existing next column','hSmall hPorts 1 hML' in endpoint)
check('complete returned ordinary profile included','OrdinaryNinePorts Q L m ∧ OrdinaryNineStepProfile Q L m' in profile)
check('no producer-to-F or GrowingBoundary dependency','GrowingBoundary' not in source and 't-4' not in source)
check('no new original-state finite induction','induction ' not in source)
check('no universal branch elimination claim','theorem False' not in source and 'SOURCE_ONLY' in meta['status'])
check('all Prop abbreviations expanded in audit',all(not re.search(r'\b'+n+r'\b',expanded) for n in defs))
check('all public binders passed in original order',example.endswith(' '.join(names)+'\n'))
check('one imported full type and axiom audit',len(re.findall(r'^example$',audit,re.M))==1 and len(re.findall(r'^#print axioms',audit,re.M))==1)
check('native renderer exact',audit==audit_header+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints']))
check('trimmed renderer exact',audit==audit_header+example.rstrip()+'\n\n#print axioms '+ENDPOINT+'\n')
check('single terminal example LF',example.endswith('\n') and not example.endswith('\n\n'))
check('parentheses balanced',source.count('(')==source.count(')') and audit.count('(')==audit.count(')'))
check('source lexical guard',not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical guard',not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
ast.parse(Path(__file__).read_text());check('generator syntax parsed',True)
assert all(c['passed'] for c in checks),[c['name'] for c in checks if not c['passed']]
activity={'compiler_processes':0,'checker_processes':0,'old_native_executions':0,'assignment_searches':0,
          'inverse_orbit_queries':0,'ref_mutations':0,'canonical_acceptance_claim':False}
dump('AUTHOR_CHECKS.json',{'status':'PASS_STATIC_ONLY_NATIVE_PENDING','count':len(checks),
                         'checks':checks,'source':pin(source),'audit':pin(audit),**activity})
dump('CONSTRUCTION.json',{'module':MOD,'source_sections':sections,'original_type':original_type,
                         'expanded_type':expanded,'source':pin(source),'audit':pin(audit)})
dump('PROVENANCE.json',{'status':'SOURCE_ONLY_REVIEW_AND_CANONICAL_NATIVE_PENDING',
                       'author':'direct196_frontier','source':pin(source),'audit':pin(audit),
                       'dependencies':[
                        {'module':IMPORTS[0],'packet_blob':'dbd24bf362de0f3a33443e4ab8bbd1a3d4d37aa3',
                         'source':pin(generic),'canonical_status':'PENDING',
                         'independent_review':{'blob':'f1b256cec5cccd3e68c1e92d774cee9341adde21',
                          'bytes':101991,'sha256':'07df1581002f6e0ebd564cc2483183bcebafba47f435852d61c9bf53fbb321bf','checks':'258+32'}},
                        {'module':IMPORTS[1],'owner':'f38cc3bbc436d84ccf8efccb9afcfcb078ae8c8f',
                         'source':pin(uniform),'use':'Exact public NineRunState definition; no old proof replay',
                         'canonical_status':'PENDING'}],
                       'scope':'Conditional Q9 return only. Full FiveFollowingProfile keeps the Q2/Q4 alternatives. No claim eliminates the separate odd U4/Q1 terminal family.',
                       **activity})
contexts={'SwappedRNineRun.lean.txt':generic,'SwappedRNineRun.ENDPOINTS.json':gmeta_raw,
          'UniformNineRun.lean.txt':uniform}
(ROOT/'context').mkdir(exist_ok=True)
for n,s in contexts.items():(ROOT/'context'/n).write_text(s)
names=[SOURCE_NAME,'ImportedAudit.lean.txt','ENDPOINTS.json','COPIED_HELPERS.lean.txt',
       'SCALAR_AND_OUTGOING.lean.txt','INCOMING_AND_CENTER.lean.txt','PROFILE_DEFINITION.lean.txt',
       'PUBLIC_ENDPOINT.lean.txt','ARGUMENT.md','INPUTS.json','OVERLAP.json',
       'TYPE_EXPANSIONS.json','AUTHOR_CHECKS.json','CONSTRUCTION.json','PROVENANCE.json',
       'build_source.py','lean_source.py']+['context/'+n for n in contexts]
files={n:(ROOT/n).read_text() for n in names}
dump('SOURCE_PACKET.json',{'schema':'p196-swapped-r-five-nine-return-v1',
                          'status':'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING',
                          'module':MOD,'files':files,'pins':{n:pin(s) for n,s in files.items()},
                          'file_count':len(files),'author_check_count':len(checks),
                          'source':pin(source),'audit':pin(audit),**activity})
dump('FREEZE.json',{'module':MOD,'source':pin(source),'audit':pin(audit),
                   'metadata':pin((ROOT/'ENDPOINTS.json').read_bytes()),
                   'packet':pin((ROOT/'SOURCE_PACKET.json').read_bytes()),
                   'files':len(files),'checks':len(checks),**activity})
print((ROOT/'FREEZE.json').read_text())
