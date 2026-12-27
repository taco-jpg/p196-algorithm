"""Static source/binding checks only. Does not invoke Lean or a solver."""
from pathlib import Path
import hashlib
import json
import re

BASE=Path(__file__).resolve().parent
SUP=BASE/'suppliers'
SUP.mkdir(exist_ok=True)
checks=[]

def pin(b):
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def check(label, passed, detail=None):
    checks.append({'check':label,'pass':bool(passed),'detail':detail})
    if not passed: raise AssertionError(label)

def compact(s): return re.sub(r'\s+','',s)

source_file=BASE/'First228OddBoundary.lean'
raw=source_file.read_bytes();source=raw.decode();source_pin=pin(raw)
check('frozen source bytes',source_pin=={'blob':'7e72094be53e4a0aa02d9f86135d51f6a0ef41b0','sha256':'89a305b72868efceb87ad919e3c1308748725803e16c44a8e6a04349747cca7a','bytes':6168})
context_path=Path('/workspace/scratch/d13-frontier-nine-pair-adjacent-native/native/CONTEXT358.json')
context_bytes=context_path.read_bytes();context_pin=pin(context_bytes);context=json.loads(context_bytes)
check('exact accepted dual358 context, no union',context_pin=={'blob':'0745409744c167a0fcfce772969f16de939efebd','sha256':'0d3e6a613e51dccff4b610da740079fb15ba6ecb617ef6e8668b8a591c9fedd2','bytes':2258136})
check('original basis counts',context['module_count']==358 and context['file_count']==896)

sources=[
('P196.SpatialFourRigidity.PeriodFree.Physical','Physical.lean','/workspace/scratch/d13-frontier-m16-five-peer/inputs/Physical.lean','4852dac073fb665b235a689ee121d59dd221ea70'),
('P196.UniformSixRelaxationProbe.First228Fields','First228Fields.lean','/tmp/d13-history-nine-adjacent-source02-peer/inputs/First228Fields.lean','6c614322307a9ea55f88ac542594b992bdf594c3'),
('P196.UniformSixRelaxationProbe.FirstCellTransition','FirstCellTransition.lean','/workspace/scratch/d13-frontier-m16-five-peer/inputs/FirstCellTransition.lean','b2d069eb0b67d435583ca8097005b85ad797911a'),
('P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts','FiniteNormalizedFieldReadouts.lean','/workspace/scratch/d13-frontier-m16-five-peer/inputs/FiniteNormalizedFieldReadouts.lean','02b6603b824d40e33c10b898294e9cdd0e17b6d8'),
('P196.N76PhysicalBridge.Transitions','N76PhysicalBridge_Transitions.lean','/workspace/scratch/d64b-root-recovery3-20261223/main-publication/lean/P196/N76PhysicalBridge/Transitions.lean','656d1dda482b69da333a6221d3f3db0af2ec026d'),
('P196.N76CycleLift.Normalization','N76CycleLift_Normalization.lean','/workspace/scratch/d64b-root-recovery3-20261223/main-publication/lean/P196/N76CycleLift/Normalization.lean','f72ded9dda2d62f8bb04aa7185fa4621ef40b358'),
('P196.N76AssemblyMod11.Data','N76AssemblyMod11_Data.lean','/workspace/scratch/d64b-root-recovery3-20261223/main-publication/lean/P196/N76AssemblyMod11/Data.lean','c887783d9b123447551d98269b24513e74f18bb8'),
('P196.UniformSixRelaxationProbe.NinePairBoundary','NinePairBoundary.lean','/workspace/scratch/d13-frontier-m16-five-peer/inputs/NinePairBoundary.lean',None),
('P196.UniformSixRelaxationProbe.NinePairDualBoundary','NinePairDualBoundary.lean','/workspace/scratch/d13-frontier-m16-five-peer/inputs/NinePairDualBoundary.lean',None),
]
suppliers={};texts={}
for module,name,path,blob in sources:
    b=Path(path).read_bytes();p=pin(b);record=context['modules'][module]
    check('supplier source agrees with accepted context: '+module,p['sha256']==record['source_sha256'] and p['bytes']==context['files'][record['source']]['bytes'],p)
    if blob:check('exact supplier Git identity: '+module,p['blob']==blob)
    dest=SUP/name
    if dest.exists():check('supplier copy unchanged: '+name,dest.read_bytes()==b)
    else:dest.write_bytes(b)
    texts[module]=b.decode();suppliers[module]={'file':'suppliers/'+name,**p,'accepted_record':record,'role':'direct_or_transitive_supplier' if 'NinePair' not in module and 'FirstCell' not in module else 'accepted_alignment_reference_only'}

unavailable={}
for module in ['P196.UniformTwoCap.Geometry','P196.UniformTwoCap.Physical']:
    rec=context['modules'][module]
    unavailable[module]={'source_sha256':rec['source_sha256'],'source_bytes':context['files'][rec['source']]['bytes'],'accepted_record':rec,'source_blob':None,'qualification':'Full raw source was not recovered. Existing accepted NinePairBoundary/NinePairDualBoundary callsites are retained and used for origin, edge228, width and J2 alignment. No original provider archive was reopened.'}

imports=['P196.UniformSixRelaxationProbe.First228Fields','P196.SpatialFourRigidity.PeriodFree.Physical','P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts']
check('exact three existing imports',re.findall(r'^import (.+)$',source,re.M)==imports)
closure=set()
def visit(name):
    if name in closure:return
    check('accepted dependency exists: '+name,name in context['modules'])
    closure.add(name)
    for child in context['modules'][name]['imports']:
        if child.startswith('P196.'):visit(child)
for name in imports:visit(name)
check('no pending analytical or adjacent dependency',not any('Query22' in x or 'NinePairAdjacentBoundary' in x or 'First228OddBoundary' in x for x in closure))

namespace='UniformSixRelaxationProbe.First228OddBoundary'
endpoints=['first228_odd_column_step','first228_normalized_odd_column_step']
check('exact two public endpoints',re.findall(r'^theorem (\w+)',source,re.M)==endpoints)
check('exact two private scalar helpers',re.findall(r'^private theorem (\w+)',source,re.M)==['complemented_remainder','normalized_odd_step'])
check('normal finite options',re.findall(r'^set_option .+$',source,re.M)==['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000'])
selectors=['#print axioms '+namespace+'.'+x for x in endpoints]
check('two source audit commands exact',re.findall(r'^#print axioms .+$',source,re.M)==selectors)
audit='\n'.join(selectors)+'\n';(BASE/'AUDIT.txt').write_text(audit)
clean=re.sub(r'/-.*?-/', '', source, flags=re.S)
check('no admissions, unsafe execution or native decision',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|by_contra)\b',clean))
check('no First228 definition changes',not re.search(r'^(?:def|abbrev|structure|instance)\s+First228\b',source,re.M))
for name in endpoints:
    hdr=source.split('theorem '+name,1)[1].split(':= by',1)[0]
    check('inclusive source guard: '+name,'(hsource : origin t≤k)' in hdr)
    check('inclusive target guard: '+name,'(htarget : origin (t+1)≤k)' in hdr)
    check('exact odd and width guards: '+name,'(hodd : t%2=1)' in hdr and '(hk : k<(Q 0).length)' in hdr)
    check('no strict margin or selected-value premise: '+name,'origin t+1≤k' not in hdr and 'origin (t+1)+1≤k' not in hdr and 'Values' not in hdr and 'Inlets' not in hdr)
    check('high at same source row and k+1: '+name,'Fields.high (edge228 Q) t (k+1)' in hdr)

raw_body=source.split('theorem first228_odd_column_step',1)[1].split('theorem first228_normalized_odd_column_step',1)[0]
check('actual theorem has no complemented physical equation','normalizeCoefficient' not in raw_body and 'normalizeInlet' not in raw_body)
check('actual checked edge reused', 'all_time_original Q hQ t' in raw_body)
check('zero-growth derived from absolute odd parity','have hg : growth t=0 := by unfold growth; omega' in raw_body)
check('actual_growth receives actual original junction bound',compact('N76CycleLift.actual_growth t (Q (t%228)) (mwedgeOK_sound checked).1.boundJ') in compact(raw_body))
check('origin split preserves boundary and strict interior','by_cases boundary : k=origin t' in raw_body and 'have interior : origin t+1≤k := by omega' in raw_body)
check('origin monotonicity uses accepted origin and displacement definitions','unfold origin displacement' in raw_body)
check('equal origins derived using retained target guard','have same : origin (t+1)=origin t := by omega' in raw_body)
check('actual pJL from exact accepted origin_step shape',compact('''have shift := origin_step t
      rw [same] at shift
      change origin t+20*(E t).pJL=20+origin t at shift
      omega''') in compact(raw_body))
check('same outer widths from literal accepted geometry','rw [outer_length,outer_length]' in raw_body)
check('both actual junction lengths are proved positive','have sourceNonempty : 0<(E t).J.length' in raw_body and 'have targetNonempty : 0<(E t).J2.length' in raw_body)
check('source and target width use t+2 horizon','Fields.Laws E M (t+2)' in raw_body and 'laws.width t ht0' in raw_body and 'laws.width (t+1) ht1' in raw_body)
check('checked_nextJ_digit at actual index zero',compact('N76PhysicalBridge.checked_nextJ_digit checked trim sameOuterWidth 0 sourceNonempty targetNonempty (by omega)') in compact(raw_body))
check('exact target J2 alignment matches accepted boundary callsite',compact('change (E t).J2.getD (origin t-origin (t+1)) 0=(E t).J2.getD 0 0') in compact(texts['P196.UniformSixRelaxationProbe.NinePairDualBoundary']) and compact('change (E t).J2.getD (origin t-origin (t+1)) 0=(E t).J2.getD 0 0') in compact(raw_body))
check('checked digit API admits growth≤index, including zero',compact('(i : Nat) (hi : i < E.J.length) (hi2 : i < E.J2.length) (hgi : mwGam 10 E.B E.U E.J E.V E.C ≤ i)') in compact(texts['P196.N76PhysicalBridge.Transitions']))
check('high index maps physical origin+1 to local index1','have highIndex : origin t+1-origin t=1 := by omega' in raw_body)
check('interior reuses accepted Physical.column_step and zero growth','Physical.column_step E laws t k ht0 hk interior htarget' in raw_body and 'simpa only [hg,Nat.sub_zero] using step' in raw_body)
check('raw formula uses current coefficient in both summands',compact('''Fields.column (edge228 Q) (t+1) k =
      (Fields.column (edge228 Q) t k+Fields.inlet (edge228 Q) t k)%10+
      (Fields.column (edge228 Q) t k+Fields.high (edge228 Q) t (k+1))%10''') in compact(source))
check('normalized helper has only necessary scalar bounds',compact('(ha : a≤18) (hl : l≤1) (hh : h≤1) (step : next=(a+l)%10+(a+h)%10)') in compact(source))
check('scalar complement uses two explicit quotient bands','by_cases small : a+b<10' in source and 'have balance : ((18-a)+(1-b))+(a+b)=19' in source)
check('normalization actual definitions exact',compact('def normalizeCoefficient (rotation q : Nat) : Nat := if rotation%2=0 then q else 18-q') in compact(texts['P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts']) and compact('def normalizeInlet (rotation b : Nat) : Nat := if rotation%2=0 then b else 1-b') in compact(texts['P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts']))
check('normalized public proof reuses actual endpoint once',source.count('have step := first228_odd_column_step Q hQ t k hodd hsource htarget hk')==1)
check('normalized proof uses actual source coefficient and carry bounds','Physical.column_bound (edge228 Q) laws t k' in source and 'Physical.inlet_bound (edge228 Q) laws t k' in source and 'Physical.high_bound (edge228 Q) laws t (k+1)' in source)
check('no boundary witness, solver table, period or phase enumeration','decide +kernel' not in source and 'FiniteModel' not in source and 'Periodic' not in source)

argument=[
'The actual theorem first separates k=origin t from the strict interior. The latter is exactly the accepted Physical.column_step after growth t=0.',
'At k=origin t, the next-origin guard and monotonicity of the accepted origin formula force origin(t+1)=origin t; odd time alone is not asserted to keep the origin unchanged.',
'The accepted origin_step equation then gives actual pJL=1. The actual checked junction bound and actual_growth give mwGam=0, without complementing any physical edge or outer data.',
'The original source/target width laws imply nonempty J and J2. Equal literal outer widths and growth0 discharge checked_nextJ_digit at i=0. Its highDigit index is0 and its highCarry input is1.',
'The target index is origin t-origin(t+1)=0. The physical high at origin t+1 maps to local highCarry index1. These equalities identify the exact desired boundary formula.',
'For bounded a≤18,b≤1, the two totals a+b and(18-a)+(1-b) sum to19. Splitting a+b<10 from10≤a+b≤19 proves the complementary remainder identity, including sums0,9,10 and19.',
'The normalized odd formula follows from two such remainder identities and the fact each raw remainder is≤9. Only scalar readouts are normalized; no complemented physical stream is constructed.',
'Both endpoints retain the inclusive source and target guards, original width and absolute odd parity, and add no selected coefficient, phase restriction, fixed origin, new First228 definition or extra spatial margin.',
'The source is uncompiled. Exact historical Geometry/UniformTwoCap.Physical raw sources were not recovered; their accepted source hashes and complete accepted callsites used here are preserved. No original provider or accepted-object acquisition was performed.'
]
manifest={'schema':'p196.first228-odd-boundary.source01.v1','status':'SOURCE_ONLY_INDEPENDENT_PEER_AND_NATIVE_PENDING','author':'/root/frontier_audit','module':'P196.UniformSixRelaxationProbe.First228OddBoundary','namespace':namespace,'source':source_pin,'audit':pin(audit.encode()),'imports':imports,'endpoints':[namespace+'.'+x for x in endpoints],'accepted_context':context_pin,'accepted_context_module_count':358,'accepted_context_file_count':896,'direct_import_records':{x:context['modules'][x] for x in imports},'reachable_accepted_modules':sorted(closure),'reachable_count':len(closure),'suppliers':suppliers,'unrecovered_raw_suppliers':unavailable,'proof_argument':argument,'public_scope':'First228 Q; t odd; origin t≤k; origin(t+1)≤k; k<(Q0).length. Normalized endpoint additionally fixes rotation.','operations':{'compiler':0,'native':0,'solver':0,'enumeration':0,'original_provider':0,'carrier':0,'decode':0,'ref':0},'independent_peer':None}
(BASE/'MANIFEST.json').write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+'\n')
(BASE/'AUTHOR_CHECKS.json').write_text(json.dumps({'schema':'p196.first228-odd-boundary.author-static.v1','status':'PASS','checks':checks,'check_count':len(checks),'failed_checks':0,'method':'Static byte, declaration, API, dependency and proof-structure inspection only. No compilation or finite search.'},ensure_ascii=False,indent=2)+'\n')
handoff={'schema':'p196.first228-odd-boundary.source-handoff.v1','status':manifest['status'],'author':manifest['author'],'module':manifest['module'],'source':source_pin,'audit':manifest['audit'],'manifest':pin((BASE/'MANIFEST.json').read_bytes()),'author_checks':pin((BASE/'AUTHOR_CHECKS.json').read_bytes()),'checker':pin(Path(__file__).read_bytes()),'endpoints':manifest['endpoints'],'checks':len(checks),'accepted_context':context_pin,'reachable_accepted_modules':len(closure),'public_scope':manifest['public_scope'],'proof_argument':argument,'qualification':'Source-only; no native result. Full Geometry/UniformTwoCap.Physical raw sources not recovered; exact accepted callsites and their accepted source hashes are retained. No original archive reopened.','local_directory':str(BASE),'independent_peer':None,'operations':manifest['operations']}
(BASE/'HANDOFF.json').write_text(json.dumps(handoff,ensure_ascii=False,indent=2)+'\n')
registry={str(p.relative_to(BASE)):pin(p.read_bytes()) for p in sorted(BASE.rglob('*')) if p.is_file() and p.name!='PUBLICATION_REGISTRY.json'}
(BASE/'PUBLICATION_REGISTRY.json').write_text(json.dumps({'schema':'p196.first228-odd-boundary.artifacts.v1','artifacts':registry},ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(checks),'accepted_dependencies':len(closure),'source':source_pin,'audit':manifest['audit'],'handoff':pin((BASE/'HANDOFF.json').read_bytes()),'artifacts':len(registry)}))
