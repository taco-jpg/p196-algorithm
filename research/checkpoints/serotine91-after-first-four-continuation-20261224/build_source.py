from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import re

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
PARENT_DIR=BASE/'actual_after_first_four'
PREFIX_DIR=BASE/'ordinary_nine_prefix'
PARENT_MOD='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFour'
PARENT_NAME='actual196_q_sixteen_five_nine_after_first_four'
MOD='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation'
NAME='actual196_q_sixteen_five_nine_after_first_four_continuation'
ENDPOINT=MOD+'.'+NAME
SOURCE_NAME='ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation.lean.txt'

def pin(raw):
    b=raw.encode('utf-8') if isinstance(raw,str) else raw
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
      'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(name,value):
    (ROOT/name).write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')
def subst(body,mapping):
    return re.sub(r'\b(?:'+'|'.join(re.escape(k) for k in mapping)+r')\b',lambda m:mapping[m[0]],body)
def definition_body(raw,name):
    start=raw.index('def '+name+' ')
    rest=raw[start:].split(' : Prop :=',1)[1]
    return rest.split('\n\n',1)[0].strip()

parent=(PARENT_DIR/'ElevenSixFourteenQSixteenFiveNineAfterFirstFour.lean.txt').read_text()
parent_meta=json.loads((PARENT_DIR/'ENDPOINTS.json').read_text())
parent_con=json.loads((PARENT_DIR/'CONSTRUCTION.json').read_text())
parent_review=(PARENT_DIR/'support_source_review.json').read_text()
prefix=(PREFIX_DIR/'Q1127161716OrdinaryNinePrefix.lean.txt').read_text()
first_con=json.loads((BASE/'actual_uniform_center/CONSTRUCTION.json').read_text())
assert pin(parent)['sha256']=='f825f1a4d88020acf874fa1d798689bd0e88958478291f3c3fb8c03b3e8df417'
assert pin(prefix)['sha256']=='593479641f6fd5163f43a3f91be2e8f1c4f9fe0d3f004fcd75d23afcb5e6ae59'

parent_decl=parent.split('theorem '+PARENT_NAME+'\n',1)[1].split(' := by\n',1)[0]
premises,parent_goal=parent_decl.split(' :\n',1)
audit_decl=parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n',1)[0]
audit_premises,expanded_parent_goal=audit_decl.split(' :\n',1)
assert premises==audit_premises

new_piece='''        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r))'''
added=parent_con['added_conclusion'].rstrip()+' ∧\n'+new_piece
expanded_added=parent_con['expanded_added_conclusion'].rstrip()+' ∧\n'+new_piece

definitions=(ROOT/'PROFILE_DEFINITIONS.lean.txt').read_text()
def_names=re.findall(r'^def (\w+)\b',definitions,re.M)
bodies={n:definition_body(definitions,n) for n in def_names}
continuation=bodies['AfterFourNineContinuation']
child_replacements=[]
for kind in ['Four','Seven','Eight']:
    old='AfterFourNine'+kind+'Outgoing u L (z+1)'
    body=subst(bodies['AfterFourNine'+kind+'Outgoing'],{'w':'(z+1)'})
    assert continuation.count(old)==1
    continuation=continuation.replace(old,'('+body+')')
    child_replacements.append({'source':old,'expanded':body})
    old='AfterFourNine'+kind+'Incoming a e u A E '+('L ' if kind=='Eight' else '')+'(z+1) k'
    body=subst(bodies['AfterFourNine'+kind+'Incoming'],{'w':'(z+1)'})
    assert continuation.count(old)==1
    continuation=continuation.replace(old,'('+body+')')
    child_replacements.append({'source':old,'expanded':body})

expansions=[]
for name in ['OrdinaryNinePorts','OrdinaryNineStepProfile']:
    old='Q1127161716OrdinaryNinePrefix.'+name+' Q L (x+2)'
    body=subst(definition_body(prefix,name),{'q':'Q','i':'(x+2)'})
    assert expanded_added.count(old)==1
    expanded_added=expanded_added.replace(old,'('+body+')')
    expansions.append({'source':old,'expanded':body})
old='AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L\n            (x+1) (alternatingPhase 4 r)'
body=subst(continuation,{'a':'(columnSum a A)','e':'(columnSum e E)','z':'(x+1)','k':'(alternatingPhase 4 r)'})
assert expanded_added.count(old)==1
expanded_added=expanded_added.replace(old,'('+body+')')
expansions.append({'source':old,'expanded':body})

imports=[PARENT_MOD]
opens='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
open P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition
open P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
header='import '+PARENT_MOD+'\n\n'+'''/-! Conditional SAME-row continuation one column after the first-four disruption.
All original actual premises and the whole parent conclusion remain. The next Q cover is
derived from retained prefix ports; each displayed bit is an actual carry. -/
namespace '''+MOD+'\n'+opens+'\n'
copied=first_con['sections'][1]+first_con['sections'][2]
parts=['PROFILE_DEFINITIONS.lean.txt','COMMON_HELPERS.lean.txt','SCALAR_HELPERS.lean.txt',
       'OUTGOING_HELPERS.lean.txt','SEED_HELPERS.lean.txt','INCOMING_HELPERS.lean.txt','PHYSICAL_COMPOSITION.lean.txt']
helper_sections=[(ROOT/n).read_text() for n in parts]
proof=(ROOT/'PUBLIC_PROOF.lean.txt').read_text()
goal='    (\n'+parent_goal+'\n    ) ∧ (\n'+added+'\n    )'
expanded_goal='    (\n'+expanded_parent_goal+'\n    ) ∧ (\n'+expanded_added+'\n    )'
public_header='theorem '+NAME+'\n'+premises+' :\n'+goal+' := by\n'
trailer='\n#print axioms '+NAME+'\n\nend '+MOD+'\n'
sections=[header,copied]+[p+'\n' for p in helper_sections]+[public_header,proof,trailer]
source=''.join(sections)
audit_header='import '+MOD+'\n'+opens+'\n'
example='example\n'+premises+' :\n'+expanded_goal+' := by\n  exact '+ENDPOINT+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit=audit_header+example+'\n#print axioms '+ENDPOINT+'\n'
meta={'module':MOD,'imports':imports,'endpoints':[ENDPOINT],'audit_layout':'batched',
      'audit_header':audit_header,'type_examples':[example],'source':pin(source),'audit':pin(audit),
      'status':'SOURCE_ONLY_CONDITIONAL_SAME_SELECTED_EXIT_NATIVE_PENDING'}
(ROOT/SOURCE_NAME).write_text(source)
(ROOT/'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json',meta)
(ROOT/'ADDED_CONCLUSION.lean.txt').write_text(added+'\n')
(ROOT/'PARENT_PUBLIC_TYPE.lean.txt').write_text(parent_decl+'\n')
(ROOT/'COPIED_CANONICAL_HELPERS.lean.txt').write_text(copied)
dump('PREDICATE_EXPANSIONS.json',{'new_definitions':bodies,'child_expansions':child_replacements,'actual_expansions':expansions})

guard_raw=(PARENT_DIR/'lean_source.py').read_text()
(ROOT/'lean_source.py').write_text(guard_raw)
spec=importlib.util.spec_from_file_location('after_four_next_guard',ROOT/'lean_source.py')
guard=importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
checks=[]
def check(name,value):checks.append({'name':name,'passed':bool(value)})
check('parent source exact and reviewed',pin(parent)['bytes']==19014)
check('prefix source exact and reviewed',pin(prefix)['bytes']==3812)
check('public premises unchanged',source.split('theorem '+NAME+'\n',1)[1].split(' :\n',1)[0]==premises)
check('whole source parent retained as first conjunct',goal.startswith('    (\n'+parent_goal+'\n    ) ∧ (\n'))
check('whole imported expanded parent retained',expanded_goal.startswith('    (\n'+expanded_parent_goal+'\n    ) ∧ (\n'))
check('selected x/r and every previous field retained',added.startswith(parent_con['added_conclusion'].rstrip()+' ∧\n'))
check('expanded selected x/r fields retained',expanded_added.startswith(parent_con['expanded_added_conclusion'].rstrip()+' ∧\n'))
check('same parent witnesses extracted once',proof.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he')==1)
check('no new witness selection',not re.search(r'\b(?:choose|Classical.choose)\b',proof))
check('canonical helpers copied exactly',copied in source)
check('all three physical equation helpers copied exactly',all(h in source for h in json.loads((BASE/'after_first_four/final/HELPER_INPUTS.json').read_text())['helpers'].values()))
check('conditional Q-nine premise is conclusion-side','(Q (x+1)=9 →' in added and 'Q (x+1)' not in premises)
check('no added age or width public premise','hL : 6 ≤ L' in premises or 'hL : 6≤L' in premises)
check('next room comes from retained selected center','selected_next_room x A E L hL30 hEA hLE hcenter' in proof)
check('new center-gap theorem not imported or called','CenterGap' not in source and 'center_gap' not in source)
check('ordinary point prefix reused exactly once',proof.count('ordinary_nine_prefix_boundary')==1)
check('next Q cover obtained from full derived profile','using hAt.2.1' in proof)
check('actual SAME Q admissibility retained',proof.count('NormalizationBridge.admissible_next')==3)
check('same supplied canonical A/E/U admissibility retained',proof.count('NormalizationBridge.canonical_admissible')==3)
check('future all-small comes from retained parent','have hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1' in proof)
check('physical continuation called once',proof.count('same_rows_after_four_nine_continuation')==1)
check('new physical result normalized only by selected index','simpa only [hIndex] using hResult' in proof)
check('scalar lemmas are private',len(re.findall(r'^private theorem .*scalar\b',source,re.M))==8)
check('all scalar inputs are instantiated by actual carry expressions','carry u (L-(w+1))' in source and 'carry a (A-(z+1))' in source)
check('phase5 previous zero and nine aliases retained','FourASeed' in source and '(a z=0 ∧' in source and '(a z=9 ∧' in source)
check('phase5 previous two and eleven aliases retained','(a z=2 ∧' in source and '(a z=11 ∧' in source)
check('phase5 previous three and twelve aliases retained','(a z=3 ∧' in source and '(a z=12 ∧' in source)
check('new fixed exit includes actual output/cut tuple','k=5 → u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=0' in source)
check('no new recurrence or uniform closure','induction' not in source)
check('one direct reviewed source parent',guard.imports(source)==imports)
check('audit imports only target',guard.imports(audit)==[MOD])
check('one full public endpoint',len(re.findall(r'^theorem ',source,re.M))==1)
check('one complete imported type example',len(re.findall(r'^example\b',audit,re.M))==1)
check('all new and retained predicates expanded in audit',not re.search(r'\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile)\b',example))
check('native audit rendering exact',audit==audit_header+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints']))
check('canonical audit rendering exact',audit==audit_header+example.rstrip()+'\n\n#print axioms '+ENDPOINT+'\n')
check('one example-terminal LF',example.endswith('\n') and not example.endswith('\n\n'))
check('source parenthesis balance',source.count('(')==source.count(')'))
check('audit parenthesis balance',audit.count('(')==audit.count(')'))
check('source lexical guards',not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical guards',not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
check('public wrapper contains no broad arithmetic tactic','omega' not in proof)
ast.parse(Path(__file__).read_text())
check('text generator syntax',True)
assert all(c['passed'] for c in checks),[c for c in checks if not c['passed']]
diagnostic_results={}
for dirname in ['scalars_v0','helpers_r1','helpers_r2']:
    result_path=ROOT/'diagnostics'/dirname/'RESULT.json'
    if result_path.exists():
        diagnostic_results[dirname]=json.loads(result_path.read_text())
diagnostic_count=sum(r['compiler_processes'] for r in diagnostic_results.values())
activity={'canonical_native_executions':0,'isolated_diagnostic_compiler_processes':diagnostic_count,
    'old_native_executions':0,'checker_executions':0,'full_runtime_manifest_bound':False,
    'canonical_acceptance_claim':False,'ref_mutations':0}
dump('AUTHOR_CHECKS.json',{'schema':'p196-after-four-next-author-checks-v2','status':'PASS_STATIC_SOURCE_CHECKS_DIAGNOSTICS_RECORDED_SEPARATELY',
  'count':len(checks),'checks':checks,'source':pin(source),'audit':pin(audit),**activity})
dump('CONSTRUCTION.json',{'schema':'p196-after-four-next-construction-v1','module':MOD,'original_public_arguments':premises,
  'retained_parent_goal':parent_goal,'retained_expanded_parent_goal':expanded_parent_goal,
  'added_conclusion':added,'expanded_added_conclusion':expanded_added,'source_sections':sections,
  'source':pin(source),'audit':pin(audit),'helper_files':parts})
dump('PROVENANCE.json',{'schema':'p196-after-four-next-provenance-v1','status':'SOURCE_ONLY_REVIEW_AND_NATIVE_PENDING',
  'author':'direct196_frontier','source':pin(source),'audit':pin(audit),'full_public_types':1,
  'direct_parents':[{'module':PARENT_MOD,'owner':'2ad3c70995b29115d96f1f26462af6ad9b896bf8',
    'directory':'research/checkpoints/serotine91-actual-after-first-four-20261224','source':pin(parent),
    'independent_review':pin(parent_review),'independent_review_blob':'2bdac11a81cc44c0d16269eb0661d0a1c99bc752',
    'status':'SOURCE_PASS77_PLUS16_NATIVE_PENDING'}],
  'prefix_reuse':{'owner':'1a3f246321716627fc2552ee27a112c9f06c51cf',
    'directory':'research/checkpoints/serotine91-ordinary-nine-prefix-20261224','source':pin(prefix),
    'status':'SOURCE_PASS48_PLUS12_NATIVE_PENDING'},
  'scope':'One conditional column after the exact selected first-four disruption; no new actual premise, center proof, recurrence, census or global conclusion.',
  'isolated_diagnostics':diagnostic_results,**activity})
context={
 'AfterFirstFour.actual.lean.txt':parent,
 'AfterFirstFour.actual.ENDPOINTS.json':(PARENT_DIR/'ENDPOINTS.json').read_text(),
 'AfterFirstFour.actual.support_source_review.json':parent_review,
 'OrdinaryNinePrefix.lean.txt':prefix,
 'AfterFirstFour.generic.lean.txt':(BASE/'after_first_four/final/ElevenSixFourteenAfterFirstFour.lean.txt').read_text(),
 'AfterFirstFour.generic.HELPER_INPUTS.json':(BASE/'after_first_four/final/HELPER_INPUTS.json').read_text()}
(ROOT/'context').mkdir(exist_ok=True)
for n,s in context.items():(ROOT/'context'/n).write_text(s)
names=[SOURCE_NAME,'ImportedAudit.lean.txt','ENDPOINTS.json','ADDED_CONCLUSION.lean.txt',
 'PARENT_PUBLIC_TYPE.lean.txt','COPIED_CANONICAL_HELPERS.lean.txt','PREDICATE_EXPANSIONS.json',
 'AUTHOR_CHECKS.json','CONSTRUCTION.json','PROVENANCE.json','PUBLIC_PROOF.lean.txt',
 'SYMBOLIC_TRANSITION.md','PROOF.md','OVERLAP_CHECK.json','DERIVED_TABLES.json','support_arithmetic_review.json',
 'build_source.py','make_parts.py','make_physical.py','lean_source.py']+parts+['context/'+n for n in context]
evidence_names=['DIAGNOSTIC_SCALAR_REPAIR.json','DIAGNOSTIC_INDEX_REPAIR.json','DIAGNOSTIC_EVIDENCE.json','DIAGNOSTIC_REPAIR_STATIC_CHECKS.json']
for dirname in ['history','diagnostics']:
    evidence_names += [str(q.relative_to(ROOT)) for q in sorted((ROOT/dirname).rglob('*'))
        if q.is_file() and q.suffix != '.olean' and q.name != '__pycache__']
names += [n for n in evidence_names if (ROOT/n).is_file()]
assert len(names)==len(set(names))
files={n:(ROOT/n).read_text() for n in names}
packet={'schema':'p196-after-first-four-next-source-packet-v1','status':'SOURCE_ONLY_INDEPENDENT_SOURCE_REVIEW_AND_NATIVE_PENDING',
 'module':MOD,'files':files,'pins':{n:pin(s) for n,s in files.items()},'source':pin(source),'audit':pin(audit),
 'full_public_types':1,'author_checks':len(checks),'diagnostic_results':diagnostic_results,**activity}
dump('SOURCE_PACKET.json',packet)
print(json.dumps({'source':pin(source),'audit':pin(audit),'metadata':pin((ROOT/'ENDPOINTS.json').read_text()),
 'packet':pin((ROOT/'SOURCE_PACKET.json').read_text()),'files':len(files),'checks':len(checks)}))
