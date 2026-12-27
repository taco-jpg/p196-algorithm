from pathlib import Path
import importlib.util, json, re, subprocess, sys

P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('builder',P/'build_source.py')
B=importlib.util.module_from_spec(spec)
spec.loader.exec_module(B)
U=B.U

def read(n): return (P/n).read_text()
checks=[]
def check(name,condition,detail=None):
    assert condition,name
    checks.append({'name':name,'pass':True,**({'detail':detail} if detail is not None else {})})

B.main()
source=read(B.SOURCE)
audit=read('ImportedAudit.lean.txt')
meta=json.loads(read('ENDPOINTS.json'))
construction=json.loads(read('CONSTRUCTION.json'))
ep=meta['endpoints'][0]
args,goal=U.split_type(ep['source_type'])
names=U.binders(args)
expected=['a','e','u','A','E','L','selected','v','ha','hEA','hag','hae',
          'hRoom','hEPrevious','hAPrevious','hABackPrevious',
          'hAInnerPrevious','hALow','hPair']
check('one public endpoint',len(meta['endpoints'])==1)
check('complete19 actual input order',names==expected,names)
check('literal public type',U.theorem(source,B.ENDPOINT)==ep['source_type'])
check('source pin',meta['source']==U.pin(source))
check('audit pin',meta['audit']==U.pin(audit))
check('only accepted paired semantic import',meta['imports']==[
    'P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit'])
check('source-only status',meta['status']=='SOURCE_ONLY_NATIVE_PENDING')
check('whole selected pair premise','(hPair : MirroredPairRecord e u E L selected v)' in args)
check('whole identical selected pair returned',goal.startswith('MirroredPairRecord e u E L selected v ∧'))
check('older room remains exact','(hRoom : v+2<A)' in args)
check('exact five entry facts retained','(e v=8 ∧ a v=9 ∧ carry a (A-v)=0 ∧\n      carry a (A-(v+1))=0 ∧ carry a (v+1)=1)' in goal)
check('actual mismatch reflected premise','(hAInnerPrevious : carry a (A-(v+1))=0)' in args)
check('actual mismatch low premise','(hALow : carry a (v+1)=1)' in args)
check('new next frame is same v+2','MirroredPairFrame e u E L (v+2)' in goal)
check('no new U9 input','hUNine' not in args and 'u (v+1)=9' not in args)
check('no new E-next cover input','hCover' not in args and 'hFirstE' not in args)
check('no new witness',not re.search(r'∃|\bchoose\b|Classical\.choose',goal+read('PublicPoint.lean.inc')))
check('no selected interior strengthening','selected<E' not in args and 'selected < E' not in args)
check('no final point strictness added','v+3<selected' not in goal and 'v+3 < selected' not in goal)
check('new work excludes native or tactic execution commands',not re.search(r'\b(native_decide|run_tac|implemented_by|unsafe)\b',source))
check('no proof holes/custom axioms',not re.search(r'\b(sorry|admit|axiom)\b',source))
check('no forced trust options',not re.search(r'set_option\s+.*(?:sorry|warningAsError|linter)',source))
paired=read('context/PairedFirstExit.lean.txt')
check('options literal from accepted paired source',re.findall(r'(?m)^set_option .+$',source)==re.findall(r'(?m)^set_option .+$',paired))
copies=json.loads(read('COPIED_HELPERS.json'))
check('eleven exact private copies',len(copies)==11)
for name,c in copies.items():
    original=B.declaration(read(c['origin']),name)
    copied=B.declaration(source,name)
    check('private literal:'+name,copied==original==c['declaration'])
    check('private pin:'+name,U.pin(copied)==c['pin'])
check('copied private ordering',read('CopiedHelpers.lean.inc')==''.join(c['declaration'] for c in copies.values()))
for name in ['nine_shift_selects_ten','one_output_back_zero']:
    check('new narrow deduction exists:'+name,'private theorem '+name in source)
check('first coefficient proof uses exact quotient/remainder','Nat.mod_add_div (a+1) 10' in read('NewHelpers.lean.inc'))
check('first reflected quotient actually supplied','(carry a (A-(p+1))) hReflectedP hOutputAtP' in source)
proof=read('PublicPoint.lean.inc')
check('pair data projected from fourth retained field','hPair.2.2.2' in proof)
check('first E case uses complete existing cases','hFirstECases' in proof and 'hProfile.2.1' in proof)
check('second E case uses complete existing cases','hSecondECases' in proof and 'hProfile.2.2' in proof)
check('actual first low typed before rewrite','have hLowP : carry a p=1 := hALow' in proof)
check('actual second low typed before rewrite','have hLowQ : carry a q=0 := hALowQ' in proof)
check('first growth binds same predecessor','rw [hpPrevious,hae p hpE,hAPrevious,hABackPrevious,hBackP] at hGrowthP' in proof)
check('second growth binds same predecessor','rw [hqPrevious,hae q hqE,hAFirst,hBackP] at hGrowthQ' in proof)
check('first original A column retained','incoming_column_balance a e A E v ha hEA hag hae hpA' in proof)
check('second original A column retained','incoming_column_balance a e A E p ha hEA hag hae hqA' in proof)
check('same copied pair frame result','(pair_supplies_next_frame e u E L v hProfile).2.2' in proof)
check('whole pair exact in final constructor','exact ⟨hPair,' in proof)
definition=construction['own_definitions']['OppositeNinePairAncestorProfile']
check('same local p and q','let p := v+1\n  let q := p+1' in definition['body'])
check('first E10 with actual cuts','e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1' in definition['body'])
check('first A0 with actual cuts','a p=0 ∧ carry a (A-p)=0 ∧ carry a (p+1)=0' in definition['body'])
check('second E8 with actual cuts','e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0' in definition['body'])
check('second A matched base8','a q=8+9*carry a (A-q)' in definition['body'] and 'carry a (q+1)=carry a (A-q)' in definition['body'])
check('both terminal A aliases retained','carry a (A-q)≤1' in definition['body'] and 'carry a (A-q)=0' not in definition['body'])
check('no arbitrary first inner carry set','carry a (A-(p+1))=0' not in definition['body'])
check('both original balances returned',definition['body'].count('e p+10*carry a (A-v)')==1 and definition['body'].count('e q+10*carry a (A-p)')==1)
ea,ua=U.expand(args,construction['audit_definitions'])
er,ur=U.expand(goal,construction['audit_definitions'])
expanded=ea+' :\n    '+er
check('complete audit expansion exact',expanded==ep['expanded_type'])
example='example'+expanded+' := by\n  exact '+B.MODULE+'.'+B.ENDPOINT+' '+' '.join(names)+'\n'
check('literal full19 example',example==ep['complete_audit_example'] and example in audit)
for n in ep['unfolded_definitions']:
    check('predicate expanded:'+n,re.search(r'\b'+re.escape(n)+r'\b',expanded) is None)
check('full audit retains selected parameter','(A E L selected v : Nat)' in expanded)
check('audit scope inherited','open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit' in audit)
check('full axiom request exact',audit.count('#print axioms '+B.MODULE+'.'+B.ENDPOINT)==1)
lookup=json.loads(read('SUPPLIER_LOOKUP.json'))
for key,item in lookup['suppliers'].items():
    s=read(item['source_path'])
    typ=U.theorem(s,item['endpoint'])
    aa,gg=U.split_type(typ)
    check('lookup source pin:'+key,U.pin(s)==item['source'])
    check('lookup whole type:'+key,typ==item['complete_source_type'])
    check('lookup full args:'+key,U.binders(aa)==item['argument_names'] and len(item['argument_names'])==item['argument_count'])
check('NineAdvance count corrected',lookup['suppliers']['first_cycle']['argument_count']==31)
check('Modes first E3/E12 remains incompatible','(hEB : e (y+1)=3 ∨ e (y+1)=12)' in lookup['suppliers']['modes_mismatch']['input_type'])
check('base1 supplier keeps exceptional output','a z=9 ∧ carry a (A-z)=0 ∧ carry a (A-(z+1))=0 ∧ carry a (z+1)=1' in lookup['suppliers']['base1_pair']['conclusion_type'])
check('regular pair bounded4..9 guard','(hBase : 4≤base ∧ base≤9)' in lookup['suppliers']['regular_pair']['input_type'])
check('opposite E17 requires inner1','(hABack : carry a (A-(m+1))=1)' in lookup['suppliers']['opposite_e17']['input_type'])
check('following OneEleven same ports','(hTL : carry (nextColumns u L) (m+1)=1)' in lookup['suppliers']['one_eleven']['input_type'])
check('lookup does not claim exhaustive absence','No exhaustive repository/public supplier nonexistence claim.' in lookup['bounded_scope'])
for n,pin in json.loads(read('CONTEXT_MANIFEST.json')).items():
    check('context pin:'+n,U.pin(read('context/'+n))==pin)
findings=[
 'The only new public theorem is the full19 opposite E8/A9 ancestor transition on an existing all-nine pair.',
 'The complete original pair record and SAME selected index are preserved verbatim.',
 'No first-U9 or second-U9 input is introduced; both complete nine points are already part of the supplied record.',
 'The older-A room v+2<A is explicit and is supplied in the intended prior-pair caller by the independently reviewed strong-stop bound.',
 'At p=v+1 the actual growing A equation and pair E1/E10 alternatives force E10.',
 'Actual A-back0 bounds A(p) by9; actual low1 and output1 force A(p)=0 using the quotient/remainder identity.',
 'The next A low is0. Its following reflected carry is not fixed arbitrarily.',
 'At q=p+1 the actual A0 predecessor bounds E(q) by10; the pair E8/E17 alternatives force E8.',
 'The existing base8 helper returns A(q)=8+9*back and nextlow=back, retaining A8 and A17.',
 'The copied accepted pair-to-frame helper preserves all actual mirrored010/101 outgoing ports.',
 'Both original A column balances are retained in the new profile.',
 'The base1 preceding branch has an existing full33 source supplier; the E17 preceding branch has an existing accepted33 plus source-only32 composition.',
 'The Modes13 input requires nextE3/E12, so it is not silently substituted for this pair firstE1/E10 case.',
 'The historical regular base4..9 theorem is not promoted to a universally decreasing A invariant.',
 'The saved literal NineAdvance contract has31 inputs; earlier informal30 was corrected only in lookup metadata.',
 'These are Python DATA/source checks and a written proof argument. No Lean compilation, native replay, new admission, original acquisition, ref action, or assignment search is claimed.'
]
report={'schema':'p196-opposite-nine-pair-author-data-checks-v1','status':'AUTHOR_SOURCE_DATA_CHECKS_PASS_NATIVE_PENDING',
        'module':B.MODULE,'source':U.pin(source),'audit':U.pin(audit),
        'checks_passed':len(checks),'findings_count':len(findings),'checks':checks,'findings':findings,
        'actions':{'python_data':True,'lean':0,'native_replay':0,'provider_original':0,'ref_main':0,'assignment_search':0}}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'checks_passed':len(checks),'findings_count':len(findings),'source':U.pin(source),'audit':U.pin(audit)}))
