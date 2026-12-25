from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
PARENT_DIR = BASE / 'actual_first_four_q_cover'
AFTER_DIR = BASE / 'after_first_four/final'
FIRST_DIR = BASE / 'actual_uniform_center'
PARENT_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFourQCover'
PARENT_NAME = 'actual196_q_sixteen_five_nine_first_four_next_q_profile'
AFTER_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour'
MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFour'
NAME = 'actual196_q_sixteen_five_nine_after_first_four'
ENDPOINT = MOD + '.' + NAME
SOURCE_NAME = 'ElevenSixFourteenQSixteenFiveNineAfterFirstFour.lean.txt'

def pin(raw):
    b = raw.encode('utf-8') if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def dump(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')

parent = (PARENT_DIR / 'ElevenSixFourteenQSixteenFiveNineFirstFourQCover.lean.txt').read_text()
parent_meta = json.loads((PARENT_DIR / 'ENDPOINTS.json').read_text())
parent_construction = json.loads((PARENT_DIR / 'CONSTRUCTION.json').read_text())
after = (AFTER_DIR / 'ElevenSixFourteenAfterFirstFour.lean.txt').read_text()
after_meta = json.loads((AFTER_DIR / 'ENDPOINTS.json').read_text())
after_inputs = json.loads((AFTER_DIR / 'HELPER_INPUTS.json').read_text())
first_construction = json.loads((FIRST_DIR / 'CONSTRUCTION.json').read_text())
assert pin(parent)['sha256'] == 'cf562b86d93f6d440bc561eac84aeff874c9254352447e0df2e0c15c41f3feed'
assert pin(after)['sha256'] == '5f6c2678bee2d50483bb71b7298109587eb9bc8e8619097fa3c6144d8550142c'

parent_decl = parent.split('theorem ' + PARENT_NAME + '\n', 1)[1].split(' := by\n', 1)[0]
premises, parent_goal = parent_decl.split(' :\n', 1)
audit_decl = parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n', 1)[0]
audit_premises, expanded_parent_goal = audit_decl.split(' :\n', 1)
assert premises == audit_premises

after_profile = '''        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)'''
no_state = '''        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase)'''
added = parent_construction['added_conclusion'].rstrip() + ' ∧\n        (\n' + after_profile + '\n        ) ∧\n' + no_state
expanded_added = parent_construction['expanded_added_conclusion'].rstrip() + ' ∧\n        (\n' + after_profile + '\n        ) ∧\n' + no_state

def expression(declaration):
    return declaration.split(' : Prop :=', 1)[1].strip()

def subst(body, mapping):
    pattern = r'\b(?:' + '|'.join(re.escape(k) for k in mapping) + r')\b'
    return re.sub(pattern, lambda m: mapping[m.group(0)], body)

args = {'a':'(columnSum a A)', 'e':'(columnSum e E)', 'i':'(12+r)', 'k':'(alternatingPhase 4 r)'}
expansions = [
    ('NineRunState (columnSum a A) (columnSum e E) u A E L\n          (x+1) nextPhase',
     subst(expression(after_inputs['parentDefs']['run']), {'a':'(columnSum a A)', 'e':'(columnSum e E)', 'i':'(x+1)', 'k':'nextPhase'})),
    ('NineRunState (columnSum a A) (columnSum e E) u A E L\n            (12+r) (alternatingPhase 4 r)',
     subst(expression(after_inputs['parentDefs']['run']), args)),
    ('OutgoingNineProfile u L x', subst(expression(after_inputs['parentDefs']['out']), {'j':'x'})),
    ('FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E\n            (12+r) (alternatingPhase 4 r)',
     subst(expression(after_inputs['parentDefs']['first']), args)),
    ('AfterFourOutgoingProfile u L (x+1)', subst(expression(after_inputs['defs']['outDef']), {'z':'(x+1)'})),
    ('AfterFourEProfile (columnSum e E) u E (x+1)', subst(expression(after_inputs['defs']['eDef']), {'e':'(columnSum e E)', 'z':'(x+1)'})),
    ('AfterFourAProfile (columnSum a A) (columnSum e E) u A\n          (12+r) (alternatingPhase 4 r)', subst(expression(after_inputs['defs']['aDef']), args)),
]
for old, body in expansions:
    assert expanded_added.count(old) == 1, old
    expanded_added = expanded_added.replace(old, '(' + body + ')')

imports = [PARENT_MOD, AFTER_MOD]
opens = '''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
open P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition
open P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
header = '\n'.join('import ' + m for m in imports) + '''

/-! Actual after-first-four profiles on the exact retained selected x/r and canonical A/E/U rows.
The entire Q-cover parent remains the first conjunct; no new actual-orbit premise is added. -/
namespace ''' + MOD + '\n' + opens + '\n'
copied_helpers = first_construction['sections'][1] + first_construction['sections'][2]
assert copied_helpers.startswith('private theorem next_agrees\n')
index_helper = '''private theorem selected_first_four_index (x r : Nat) (hxr : x=13+r) :
    (12+r)+1=x := by
  omega

'''
body = '''  have hparent := ElevenSixFourteenQSixteenFiveNineFirstFourQCover.actual196_q_sixteen_five_nine_first_four_next_q_profile
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  refine ⟨hparent,?_⟩
  intro h16 hU10 hQ11 f a e F A E hf ha he
  change Q 5=16 at h16
  change u 10=5 at hU10
  change Q 11=9 at hQ11
  obtain ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,
    hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile⟩ :=
    hparent.2 h16 hU10 hQ11 f a e F A E hf ha he
  have hL26 : 26≤L := Nat.le_trans (by decide : 26≤30) hL30
  obtain ⟨_hEA,_hLE,hag,heg,hae,heu⟩ :=
    canonical_growth_context t f a e d F A E L hf ha he hd hL26 hp
  have haAdm : Admissible A (columnSum a A) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha
  have heAdm : Admissible E (columnSum e E) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hIndex : (12+r)+1=x := selected_first_four_index x r hxr
  have hxA : x<A := Nat.lt_trans (Nat.lt_succ_self x) hroomA
  have hRoom : (12+r)+1<A := by simpa only [hIndex] using hxA
  have hFourAt : u ((12+r)+1)=4 := by simpa only [hIndex] using hFour
  have hNextRoom : ((12+r)+1)+1<A := by simpa only [hIndex] using hroomA
  have hCover : Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9 :=
    hQProfile.1
  have hNextQ : Q (((12+r)+1)+1)=0 ∨ Q (((12+r)+1)+1)=1 ∨
      Q (((12+r)+1)+1)=2 ∨ Q (((12+r)+1)+1)=4 ∨ Q (((12+r)+1)+1)=9 := by
    simpa only [hIndex] using hCover
  have hAfter := ElevenSixFourteenAfterFirstFour.same_rows_after_first_four_with_ordinary_cover
    (columnSum a A) (columnSum e E) u A E L (12+r) (alternatingPhase 4 r)
    haAdm heAdm hu hEA hLE hag heg hae heu hcU hcT hcR hRoom hState hFourAt
    hNextRoom hNextQ
  have hNo := ElevenSixFourteenAfterFirstFour.same_rows_first_four_precludes_immediate_nine_state
    (columnSum a A) (columnSum e E) u A E L (12+r) (alternatingPhase 4 r)
    haAdm heAdm hu hEA hLE hag heg hae heu hcU hcT hcR hRoom hState hFourAt
  have hAfterAt :
    (NineRunState (columnSum a A) (columnSum e E) u A E L
        (12+r) (alternatingPhase 4 r) ∧
      OutgoingNineProfile u L x ∧
      FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
        (12+r) (alternatingPhase 4 r)) ∧
    AfterFourOutgoingProfile u L (x+1) ∧
    AfterFourEProfile (columnSum e E) u E (x+1) ∧
    AfterFourAProfile (columnSum a A) (columnSum e E) u A
      (12+r) (alternatingPhase 4 r) := by
    simpa only [hIndex] using hAfter
  have hNoAt : ∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
      (x+1) nextPhase := by
    simpa only [hIndex] using hNo.2
  exact ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,
    hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile,hAfterAt,hNoAt⟩
'''

goal = '    (\n' + parent_goal + '\n    ) ∧ (\n' + added + '\n    )'
expanded_goal = '    (\n' + expanded_parent_goal + '\n    ) ∧ (\n' + expanded_added + '\n    )'
source = header + copied_helpers + index_helper + 'theorem ' + NAME + '\n' + premises + ' :\n' + goal + ' := by\n' + body
source += '\n#print axioms ' + NAME + '\n\nend ' + MOD + '\n'
audit_header = 'import ' + MOD + '\n' + opens + '\n'
example = 'example\n' + premises + ' :\n' + expanded_goal + ' := by\n  exact ' + ENDPOINT + ' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit = audit_header + example + '\n#print axioms ' + ENDPOINT + '\n'
meta = {'module':MOD,'imports':imports,'endpoints':[ENDPOINT],'audit_layout':'batched',
    'audit_header':audit_header,'type_examples':[example],'source':pin(source),'audit':pin(audit),
    'status':'SOURCE_ONLY_FULL_PARENT_SAME_SELECTED_EXIT_AFTER_PROFILES_NATIVE_PENDING'}
(ROOT / SOURCE_NAME).write_text(source)
(ROOT / 'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json',meta)
(ROOT / 'ADDED_CONCLUSION.lean.txt').write_text(added+'\n')
(ROOT / 'PARENT_PUBLIC_TYPE.lean.txt').write_text(parent_decl+'\n')
(ROOT / 'PUBLIC_PROOF.lean.txt').write_text(body)
(ROOT / 'COPIED_HELPERS.lean.txt').write_text(copied_helpers)
dump('PREDICATE_EXPANSIONS.json', [{'source':a,'expanded':b} for a,b in expansions])

context_files={
    'FirstFourQCover.lean.txt':parent,
    'FirstFourQCover.ENDPOINTS.json':(PARENT_DIR/'ENDPOINTS.json').read_text(),
    'AfterFirstFour.lean.txt':after,
    'AfterFirstFour.ENDPOINTS.json':(AFTER_DIR/'ENDPOINTS.json').read_text(),
    'AfterFirstFour.HELPER_INPUTS.json':(AFTER_DIR/'HELPER_INPUTS.json').read_text(),
    'FirstFour.copied-helpers.lean.txt':copied_helpers,
}
(ROOT/'context').mkdir(exist_ok=True)
for name,value in context_files.items(): (ROOT/'context'/name).write_text(value)
guard_raw=(PARENT_DIR/'lean_source.py').read_text()
(ROOT/'lean_source.py').write_text(guard_raw)
spec=importlib.util.spec_from_file_location('actual_after_four_guard',ROOT/'lean_source.py')
guard=importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
checks=[]
def check(name,v): checks.append({'name':name,'passed':bool(v)})
check('exact reviewed Q-cover source',pin(parent)['bytes']==15711)
check('exact reviewed AfterFirstFour source',pin(after)['bytes']==24960)
check('public arguments unchanged byte-for-byte',source.split('theorem '+NAME+'\n',1)[1].split(' :\n',1)[0]==premises)
check('whole source parent first conjunct retained',goal.startswith('    (\n'+parent_goal+'\n    ) ∧ (\n'))
check('whole expanded imported parent retained',expanded_goal.startswith('    (\n'+expanded_parent_goal+'\n    ) ∧ (\n'))
check('selected-exit Q-cover fields retained before additions',added.startswith(parent_construction['added_conclusion'].rstrip()+' ∧\n'))
check('expanded selected-exit fields retained',expanded_added.startswith(parent_construction['expanded_added_conclusion'].rstrip()+' ∧\n'))
check('same supplied f/a/e and selected x/r extracted once',body.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he')==1)
check('selected x/r and every previous field returned unchanged','hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,\n    hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile,hAfterAt,hNoAt' in body)
check('copied next_agrees helper byte exact',first_construction['sections'][1] in source)
check('copied same-canonical growth context byte exact',first_construction['sections'][2] in source)
check('same canonical context argument order','canonical_growth_context t f a e d F A E L hf ha he hd hL26 hp' in body)
check('canonical A/E/U admissibility retained',body.count('NormalizationBridge.canonical_admissible')==3)
check('only index arithmetic added',index_helper.count('omega')==1 and 'omega' not in body)
check('actual initial and following room from parent','using hxA' in body and 'using hroomA' in body)
check('next Q cover taken from retained actual profile','hQProfile.1' in body)
check('exact first existing endpoint used once',body.count('same_rows_after_first_four_with_ordinary_cover')==1)
check('exact second existing endpoint used once',body.count('same_rows_first_four_precludes_immediate_nine_state')==1)
check('all actual physical arguments retained','haAdm heAdm hu hEA hLE hag heg hae heu hcU hcT hcR hRoom hState hFourAt' in body)
check('complete first-four state/profile retained','FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E' in after_profile)
check('complete outgoing seven-case profile retained','AfterFourOutgoingProfile u L (x+1)' in after_profile)
check('complete same-E profile retained','AfterFourEProfile (columnSum e E) u E (x+1)' in after_profile)
check('complete correlated same-A profile retained','AfterFourAProfile (columnSum a A) (columnSum e E) u A' in after_profile)
check('all next phases excluded at same following column','∀ nextPhase, ¬ NineRunState' in no_state and '(x+1) nextPhase' in no_state)
check('both endpoint results normalized with same index equality','simpa only [hIndex] using hAfter' in body and 'simpa only [hIndex] using hNo.2' in body)
check('no new scalar/repetition/selection proof',not re.search(r'\b(?:induction|choose|native_decide)\b',body+index_helper) and '/10' not in body+index_helper and '%10' not in body+index_helper)
check('no center restriction introduced','2*x' not in body and 'x=A/2' not in source)
check('two exact direct imports',guard.imports(source)==imports)
check('audit imports target only',guard.imports(audit)==[MOD])
check('one public endpoint',len(re.findall(r'^theorem ',source,re.M))==1)
check('one complete full imported example',len(re.findall(r'^example\b',audit,re.M))==1)
check('all seven predicate occurrences expanded',all(old not in example for old,_ in expansions))
check('all custom predicates absent from expanded audit',not re.search(r'\b(?:NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile)\b',example))
check('source lexical/meta guards',not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical/meta guards',not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
check('native batched audit renderer exact',audit==audit_header+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints']))
check('canonical full1 audit renderer exact',audit==audit_header+example.rstrip()+'\n\n#print axioms '+ENDPOINT+'\n')
check('exact one example-terminal LF',example.endswith('\n') and not example.endswith('\n\n'))
check('source balanced parentheses',source.count('(')==source.count(')'))
check('audit balanced parentheses',audit.count('(')==audit.count(')'))
ast.parse(Path(__file__).read_text())
check('pure-text generator syntax parsed',True)
assert all(c['passed'] for c in checks),[c for c in checks if not c['passed']]

findings=[
    'The entire Q-cover theorem conclusion and expanded full imported type are retained as the first conjunct with the original actual-orbit premises.',
    'The proof obtains x/r once from that parent and returns every original selected-exit field, including all current Q ports/profile and A/E/L room.',
    'The selected predecessor index is exactly i=12+r with i+1=x; the following column is the same x+1.',
    'The two copied private helpers preserve the already reviewed canonical A/E/U growth construction byte-for-byte.',
    'Only the existing width30 consequence is weakened to width26 for that helper. No age, carry, center, or future premise is added.',
    'The original supplied canonical a,e,d rows give the same admissible A/E/U inputs, growth carries, width increments, and exact successor agreements.',
    'The retained x+1<A provides both i+1<A and (i+1)+1<A after the exact index normalization.',
    'The next-Q cover is the first field of the already retained complete OrdinaryNineStepProfile at x+1.',
    'The reviewed after-first-four endpoint is applied once to the actual state at i=12+r and actual U_x=4, with no replacement carry bits.',
    'Its complete first-four phase state, seven-arm outgoing profile, E profile, and correlated A profile are retained.',
    'The separate existing no-immediate-state endpoint is applied to exactly the same physical inputs and selected column.',
    'The no-state conclusion quantifies over every nextPhase at x+1; it is not an assertion about a later column or global termination.',
    'Only index expressions are rewritten; the predecessor rows, phase, selected x/r, and output column identities are unchanged.',
    'The proof introduces no scalar arithmetic classification, induction, census, native execution, or terminal-center obstruction.',
]
dump('MATHEMATICAL_FINDINGS.json',{'count':len(findings),'findings':findings})
dump('AUTHOR_CHECKS.json',{'schema':'p196-actual-after-first-four-author-checks-v1','status':'PASS_STATIC_SOURCE_AND_FULL_TYPE_NO_NATIVE',
    'count':len(checks),'checks':checks,'source':pin(source),'audit':pin(audit),'mathematical_findings':len(findings),
    'native_executions':0,'old_native_executions':0,'ref_mutations':0})
dump('CONSTRUCTION.json',{'schema':'p196-actual-after-first-four-construction-v1','module':MOD,
    'original_public_arguments':premises,'retained_parent_goal':parent_goal,'retained_expanded_parent_goal':expanded_parent_goal,
    'added_conclusion':added,'expanded_added_conclusion':expanded_added,'copied_helper_pins':{
        'next_agrees':pin(first_construction['sections'][1]),'canonical_growth_context':pin(first_construction['sections'][2])},
    'source_sections':[header,copied_helpers,index_helper,'theorem '+NAME+'\n'+premises+' :\n'+goal+' := by\n',body,'\n#print axioms '+NAME+'\n\nend '+MOD+'\n'],
    'source':pin(source),'audit':pin(audit)})
dump('PROVENANCE.json',{'schema':'p196-actual-after-first-four-source-provenance-v1',
    'status':'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_PARENT_NATIVE_PENDING','author':'direct196_frontier','module':MOD,
    'source':pin(source),'audit':pin(audit),'direct_parents':[
        {'module':PARENT_MOD,'source':pin(parent),'source_packet_blob':'950a6beb351d89b6be10389e6cbc846581c829d1',
         'owner':None,'independent_source_review_blob':'d3473ada15fea13812a6f587c1b318ba75b2bf18',
         'independent_source_review_bytes':26384,'independent_source_review_sha256':'04c65757b2e2473295491634d57ec202ecefe450f6161f093ec66872947446e4',
         'status':'SOURCE_PASS66_PLUS16_NATIVE_PENDING'},
        {'module':AFTER_MOD,'owner':'1a3f246321716627fc2552ee27a112c9f06c51cf',
         'directory':'research/checkpoints/serotine91-after-first-four-20261224','source':pin(after),
         'audit':after_meta.get('audit'),'status':'SOURCE_ROOT_PASS28_PLUS14_NATIVE_PENDING'}],
    'copied_helpers_source':{'owner':'b9ff1dff6d29de2ec3625cdc6230fcabe3a584ab',
        'directory':'research/checkpoints/serotine91-eleven-six-fourteen-q-sixteen-five-nine-first-four-20261224'},
    'all_original_public_arguments_retained':True,'same_selected_exit_retained':True,'new_public_assumptions':[],
    'native_executions':0,'old_native_executions':0,'inverse_orbit_queries':0,'ref_mutations':0})
(ROOT/'PROOF.md').write_text('''# Actual profiles after the SAME selected first four

This source retains the complete selected-first-four Q-cover theorem. Its strengthened branch obtains the same x/r and all predecessor/run/cut/room data once. Set i=12+r, so i+1=x. The parent gives x+1<A and the full ordinary Q profile at x+1; these are exactly the additional room and Q-cover inputs needed by the reviewed after-four theorem.

The already reviewed canonical growth context is copied byte-for-byte. It supplies the same actual A/E/U admissibility, width increments, growth carries, and output agreements for the supplied canonical f/a/e/d witnesses. No history is replaced.

Apply both existing AfterFirstFour endpoints at i and the same alternating phase. Retain the complete first-four phase result, all seven correlated outgoing arms, the E-profile, the A-profile, and the assertion that no phase gives an immediate NineRunState at x+1. Normalize only i+1=x. This is a local actual attachment and does not establish a later uniform closure or a terminal-center contradiction.

The public premise list is unchanged, and every named predicate is fully expanded in the imported audit. No compiler, native proof, inverse/orbit query, or ref mutation was executed.
''')
names=[SOURCE_NAME,'ImportedAudit.lean.txt','ENDPOINTS.json','ADDED_CONCLUSION.lean.txt','PARENT_PUBLIC_TYPE.lean.txt',
    'PUBLIC_PROOF.lean.txt','COPIED_HELPERS.lean.txt','PREDICATE_EXPANSIONS.json','MATHEMATICAL_FINDINGS.json',
    'AUTHOR_CHECKS.json','CONSTRUCTION.json','PROVENANCE.json','PROOF.md','build_source.py','lean_source.py']+['context/'+n for n in context_files]
files={n:(ROOT/n).read_text() for n in names}
packet={'schema':'p196-actual-after-first-four-source-packet-v1','status':'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_PARENT_NATIVE_PENDING',
    'module':MOD,'files':files,'pins':{n:pin(v) for n,v in files.items()},'source':pin(source),'audit':pin(audit),
    'full_public_types':1,'author_checks':len(checks),'mathematical_findings':len(findings),'native_executions':0,'old_native_executions':0}
dump('SOURCE_PACKET.json',packet)
print(json.dumps({'source':pin(source),'audit':pin(audit),'metadata':pin((ROOT/'ENDPOINTS.json').read_text()),
    'packet':pin((ROOT/'SOURCE_PACKET.json').read_text()),'files':len(files),'checks':len(checks),'mathematical_findings':len(findings)}))
