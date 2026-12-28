from pathlib import Path
import collections
import copy
import hashlib
import json
import re
import shutil
import sys

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/phase17_three_future'
P = D / 'corrected/packet'
P.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(R / 'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin, parse

PREFIX = 'P196.W20ScalarT240.'
checks = []

def ck(label, ok):
    checks.append({'name': label, 'pass': bool(ok)})

def save(path, obj):
    target = P / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n')
    return pin(target.read_bytes())

def retain(path, target):
    dst = P / target
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(path, dst)
    return {'path': target, **pin(dst.read_bytes())}

primary = {
    'Terminal17ThreeFutureAlgebra': 'b9db336464853c598cc0cdebd52b47af4e102b5a',
    'Terminal17ThreeFutureActual': 'fe12d68fcf22442b0f2ab67a2b58607b9737a791',
}
locations = {name: D / 'source/P196/W20ScalarT240' / (name+'.lean') for name in primary}
locations['Terminal17ThreeFutureAlgebra'] = D/'corrected/source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean'
locations.update({
    'Terminal17PairProfileAlgebra': R/'semantic_pending/phase17_pair_profile_decidable_repair/source/P196/W20ScalarT240/Terminal17PairProfileAlgebra.lean',
    'Terminal17PairProfileActual': R/'semantic_pending/phase17_pair_profile/source/P196/W20ScalarT240/Terminal17PairProfileActual.lean',
})
reference = R/'semantic_pending/phase17_pair_profile/packet/reference/P196/W20ScalarT240'
for name in ['Spec','ExceptionalPrefix','HeadDomains','OuterHead','ActualPrefixForward','ColumnNormalization','Terminal76BoundaryAlgebra']:
    locations[name] = reference / (name+'.lean.txt')
called_names = {
    'Terminal17PairProfileAlgebra': ['PairProfile'],
    'Terminal17PairProfileActual': ['caps_phase17_pair_profile'],
    'Spec': ['capsB','edgeB','scalarCarry','norm','advance'],
    'ExceptionalPrefix': ['partialRaw'],
    'HeadDomains': ['headDomain','caps_head_domain','headAnchorDistance'],
    'OuterHead': ['headDigit','HeadData','caps_head_data'],
    'ActualPrefixForward': ['forwardPrefix','caps_forward_prefix'],
    'ColumnNormalization': ['highCarryAt','highCarryAt_eq','edge_ports'],
    'Terminal76BoundaryAlgebra': ['step'],
}
whole, own, called, prints = [], [], [], []
for name, local in locations.items():
    text = local.read_text()
    role = 'primary' if name in primary else 'reference'
    relative = ('source' if role == 'primary' else 'reference')+'/P196/W20ScalarT240/'+name+'.lean.txt'
    retain(local, relative)
    namespace, declarations = parse(text, PREFIX+name, relative, None if role == 'primary' else called_names[name])
    for declaration in declarations:
        if name == 'Spec' and declaration['name'] == 'norm':
            pos = declaration['full'].index('\n  |')
            declaration['type'] = declaration['full'][:pos]
            declaration['separator'] = '\n  |'
            declaration['body'] = declaration['full'][pos+4:]
            for field in ['full','type','body']:
                declaration[field+'_pin'] = pin(declaration[field])
    whole.append({'module':PREFIX+name, 'namespace':namespace, 'role':role,
        'path':relative, 'local_source':str(local), 'pin':pin(text), 'source_text':text,
        'imports':re.findall(r'^import (\S+)$',text,re.M)})
    (own if role == 'primary' else called).extend(declarations)
    if role == 'primary':
        prints.extend({'module':PREFIX+name, 'command':m.group(), 'qualified_name':namespace+'.'+m.group(1)}
            for m in re.finditer(r'^#print axioms (\S+)$',text,re.M))
sources = {x['module']:x for x in whole}
for w in whole:
    ck(w['module']+' copied whole text identity',pin((P/w['path']).read_bytes())==w['pin'])
for name, expected in primary.items():
    s = sources[PREFIX+name]
    ck(name+' frozen identity',s['pin']['git_blob']==expected)
    ck(name+' no proof holes or new axioms',re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M) is None)
    ck(name+' no evaluator directives',re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M) is None)
    ck(name+' direct imports fully represented',all(i in sources for i in s['imports']))
for row in own+called:
    text = sources[row['module']]['source_text']
    sp = row['span']
    ck(row['source_scoped_id']+' character span',text[sp['char_start']:sp['char_end']]==row['full'])
    ck(row['source_scoped_id']+' byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==row['full'])
    ck(row['source_scoped_id']+' complete type/body split',row['type']+row['separator']+row['body']==row['full'])
    for field in ['full','type','body']:
        ck(row['source_scoped_id']+' '+field+' identity',pin(row[field])==row[field+'_pin'])

algebra = sources[PREFIX+'Terminal17ThreeFutureAlgebra']['source_text']
actual = sources[PREFIX+'Terminal17ThreeFutureActual']['source_text']
public = next(r for r in own if r['name']=='caps_phase17_triple_profile')
ck('Actual assumptions preserve SAME rows/caps/base',all(x in public['type'] for x in ['(rows : List (List Nat))','(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']))
ck('Width at least3 is explicit','(hw : 3≤width)' in public['type'])
ck('Exact actual phase17 triple is the only row entry','(hentry : (rows.getD (base+17) []).take 3=[10,k,r])' in public['type'])
ck('No extra bounds or Selection caller premise',not any(x in public['type'] for x in ['(hk','(hr','Selection','PairProfile']))
ck('Conclusion retains actual phase17 depth3 suffix','(highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3)' in public['type'])
ck('Both coefficient bounds come from same actual edge','have kb : k≤18 := ports.2.2.1' in actual and 'have rb : r≤18 := ports.2.2.1' in actual)
ck('Accepted pair reused at the same base and word','caps_phase17_pair_profile width rows hc base hb hw2 k kb pairentry' in actual)
for phase, source_depth, target_depth, bit in [(17,3,3,'a'),(18,3,3,'b'),(19,3,3,'c'),(20,3,2,'d'),(21,2,2,'e'),(22,2,2,'f'),(23,2,2,'g'),(24,2,1,'h')]:
    ck('Actual phase'+str(phase)+' separate inlet witness','obtain ⟨'+bit+','+bit+'a,e'+str(phase)+'⟩' in actual)
    ck('Actual phase'+str(phase)+' exact depth/crop',re.search(r'\b'+str(phase)+r' \(by decide\) '+str(source_depth)+r' \(by decide\) \w+ '+str(target_depth)+r' \(by decide\)',actual) is not None)
ck('Eight actual edges use identical rows caps base',actual.count('caps_forward_prefix width rows hc base hb')==8)
ck('Pair cut17 is the actual recurrence at index2','rw [value17,a_cut] at rec17' in actual)
ck('Pair cut19 is the actual recurrence at index2','rw [value19,c_cut] at rec19' in actual)
ck('Both actual pair cuts enter the finite premise','rw [rec17,rec19] at pair' in actual)
ck('Head25 keeps both exceptional alternatives','headDigit (rows.getD (base+25) []) ∈ [6,8]' in actual)
ck('Future gate uses necessary22/24/25 heads',all(x in algebra for x in ['headDigit (row22 k r a b c d e)=18','headDigit (row24 k r a b c d e f g)=14','headDigit (row25 k r a b c d e f g h) ∈ [6,8]']))
ck('Finite proof split covers all four PairProfile branches',all('theorem future_at_'+str(k) in algebra for k in [0,2,5,7]))
ck('Local finite predicate Decidable is explicit','Decidable (FutureGate k r a b c d e f g h)' in algebra and 'unfold FutureGate TripleProfile SevenProfile PairProfile' in algebra)
ck('Global finite certificate uses PairProfile rather than arbitrary k search','have ks : k.val=0 ∨ k.val=2 ∨ k.val=5 ∨ k.val=7' in algebra)
ck('Final conclusion rewrites to actual inlet','rw [a_cut]\n  exact result' in actual)
ck('No different-base row equality or Construction claim',not any(x in actual for x in ['Construction','base+80','base + 80','rows =']))
ck('Accepted head domain proof reaches moving anchor','headAnchorDistance' in sources[PREFIX+'HeadDomains']['source_text'] and 'head_domain_of_next' in sources[PREFIX+'HeadDomains']['source_text'])
ck('Accepted pair Algebra successor exact',sources[PREFIX+'Terminal17PairProfileAlgebra']['pin']['git_blob']=='0ddc6f3a689098bfdf8b7f9d295ca053375cee1c')
ck('Accepted pair Actual exact',sources[PREFIX+'Terminal17PairProfileActual']['pin']['git_blob']=='e3fe44c855ffeddfac82795993d8189b5921db80')

old = R/'runtime_pending/actual_continuation/phase17_pair_profile_decidable_repair'
old_projection = json.loads((old/'PROJECTION.json').read_text())
new_originals = json.loads((old/'ACCEPTED_ORIGINALS.json').read_text())
accepted_rows = copy.deepcopy(old_projection['accepted_rows'])+copy.deepcopy(new_originals)
object_root = R/'root_pending/checkpoint235/native/objects'
for row in accepted_rows:
    root_path = object_root / (row['module'].replace('.','/')+'.olean')
    ck(row['module']+' accepted Root object exists',root_path.is_file())
    if root_path.is_file():
        ck(row['module']+' exact accepted raw identity',pin(root_path.read_bytes())==row['object'])
    row['retained_path'] = row['path']
    row['path'] = str(root_path)
    row['restoration_only'] = True
    if row['module'] in sources:
        expected_sha = row.get('source_sha256',row.get('source',{}).get('sha256'))
        ck(row['module']+' reference source matches accepted original',sources[row['module']]['pin']['sha256']==expected_sha)
import_map = copy.deepcopy(old_projection['complete_import_map'])
for name in primary:
    import_map[PREFIX+name] = sources[PREFIX+name]['imports']
order = old_projection['dependency_order']+[PREFIX+n for n in primary]
position = {m:i for i,m in enumerate(order)}
ck('Complete30 module topological order',len(order)==30 and all(d=='Std' or position[d]<position[m] for m,deps in import_map.items() for d in deps))
ck('Exactly28 accepted originals',len(accepted_rows)==28 and len({r['module'] for r in accepted_rows})==28)
subjects = [{'module':PREFIX+n,'source':sources[PREFIX+n]['pin'],'path':str(locations[n]),'status':'NOT_INVOKED'} for n in primary]
projection_obj = {'schema':'P196_PHASE17_THREE_FUTURE_NATIVE_PROJECTION_V1','status':'SOURCE_ONLY_NOT_INVOKED',
    'scope':{'subjects':2,'pending_imports':0,'accepted_originals':28,'modules':30,'audits':9},
    'subjects':subjects,'accepted_rows':accepted_rows,'dependency_order':order,'complete_import_map':import_map,
    'prints':prints,'limits':old_projection['limits'],'objects_root':str(object_root),
    'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'physical_query_replays':0}
projection = save('NATIVE_PROJECTION.json',projection_obj)
root = PREFIX+'Terminal17ThreeFutureAlgebra'
closure = set()
def visit(m):
    if m=='Std' or m in closure: return
    for dep in import_map[m]: visit(dep)
    closure.add(m)
visit(root)
pure = copy.deepcopy(projection_obj)
pure['scope'] = {'subjects':1,'pending_imports':0,'accepted_originals':len(closure)-1,'modules':len(closure),'audits':6}
pure['subjects'] = subjects[:1]
pure['accepted_rows'] = [r for r in accepted_rows if r['module'] in closure]
pure['dependency_order'] = [m for m in order if m in closure]
pure['complete_import_map'] = {m:import_map[m] for m in order if m in closure}
pure['prints'] = [p for p in prints if p['module']==root]
pure_projection = save('PURE_NATIVE_PROJECTION.json',pure)
retained = {name:retain(old/name,'prior/'+name) for name in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']}

profiles = {'0':[[11,1],[16,0]],'2':[[12,0],[14,0],[16,0],[9,1],[11,1],[14,1],[16,1],[18,1]],
            '5':[[1,1],[6,0]],'7':[[2,0],[4,0],[6,0],[9,0],[1,1],[6,1],[8,1]]}
contract = save('CONTRACT.json',{'schema':'P196_PHASE17_THREE_FUTURE_CONTRACT_V1',
    'status':'SOURCE_ONLY_NATIVE_PENDING','same_rows_caps_base':True,'minimum_width':3,
    'entry':'(rows.getD (base+17) []).take 3=[10,k,r]',
    'inlet':'highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3',
    'allowed_r_inlet_by_k':profiles,'caller_coefficient_bounds':False,'caller_selection':False,
    'actual_edge_phases':list(range(17,25)),'source_depths':[3,3,3,3,2,2,2,2],
    'target_depths':[3,3,3,2,2,2,2,1],
    'required_heads':{'22':[18],'24':[14],'25':[6,8]},
    'phase28_use':'Already accepted caps_head_domain at phase25; no duplicate proof or arbitrary choice of exceptional head.',
    'native_owner':'Root','native_projection':projection,'pure_native_projection':pure_projection})

saved_path = D/'research/SAVED_CANDIDATE_PROJECTION.json'
saved = json.loads(saved_path.read_text())
source = Path(saved['source']['local_path'])
ck('Saved original result identity unchanged',pin(source.read_bytes())=={k:saved['source'][k] for k in ['git_blob','bytes','sha256']})
candidate_summary = {}
selected = []
for p in [11,15]:
    old_rows = [x for x in saved['original_indices_and_records'] if x['record']['p']==p]
    survivors = []
    for entry in old_rows:
        record = entry['record']; q = record['rows16_17'][1]
        if [q[2],record['bits'][8]] in profiles[str(q[1])]:
            survivors.append(entry); selected.append(entry)
    groups = collections.Counter((tuple(e['record']['rows16_17'][0]),tuple(e['record']['rows16_17'][1]),e['record']['bits'][7],e['record']['bits'][8]) for e in survivors)
    candidate_summary[str(p)] = {'retained_input_records':len(old_rows),'proposed_profile_survivors':len(survivors),
        'tuples':[{'Q16':list(q16),'Q17':list(q17),'H16cut4':c16,'H17cut3':c17,'count':n}
            for (q16,q17,c16,c17),n in sorted(groups.items())]}
    ck('Saved p'+str(p)+' retains exact136 original input records',len(old_rows)==136)
    ck('Saved p'+str(p)+' corrected literal comparison64',len(survivors)==64)
candidate = save('research/PROPOSED_PROFILE_SAVED_PROJECTION.json',{'schema':'P196_PHASE17_THREE_FUTURE_SAVED_COMPARISON_V1',
    'status':'CONDITIONAL_ON_UNINVOKED_SOURCE_CONTRACT','original_source':saved['source'],
    'input_projection':pin(saved_path.read_bytes()),'profile_contract':contract,
    'operation':'Read-only filtering of retained records by explicit allowed (r,H17cut3) literals; no transition or gate recomputation.',
    'summary':candidate_summary,'original_indices_and_records':selected,
    'physical_query_invocations':0,'transition_evaluations':0,'native_invocations':0,
    'qualification':'Finite relaxed records are not actual caps witnesses. This comparison is not native acceptance of the new profile.'})
retain(saved_path,'research/SAVED_CANDIDATE_PROJECTION.json')
retain(D/'research/OWNERSHIP.json','research/OWNERSHIP.json')
retain(R/'root_pending/checkpoint263/research/phase9_fourth10_moving_query.py','research/ORIGINAL_QUERY_SOURCE_READ_ONLY.py.txt')

api = save('COMPLETE_API.json',{'schema':'P196_PHASE17_THREE_FUTURE_COMPLETE_API_V1',
    'own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,
    'counts':{'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)},
    'scope':'Complete own and directly used custom contracts with whole source texts; native restoration is separately bound.',
    'status':'SOURCE_ONLY_NOT_INVOKED'})
source_index = save('SOURCE_INDEX.json',{'schema':'P196_PHASE17_THREE_FUTURE_SOURCE_INDEX_V1',
    'sources':[{k:v for k,v in x.items() if k!='source_text'} for x in whole]})

inverse_obj = json.loads((D/'corrected/INVERSE.json').read_text())
old_algebra = (D/'split/source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean').read_text()
undo = algebra
for region in reversed(inverse_obj['regions']):
    ck(region['name']+' inverse current region unique',undo.count(region['after'])==1)
    undo=undo.replace(region['after'],region['before'])
ck('Four-region inverse reconstructs entire baseline',undo==old_algebra)
ck('Whole inverse baseline identity',pin(old_algebra)==inverse_obj['baseline'])
ck('Whole inverse current identity',pin(algebra)==inverse_obj['current'])
_,old_declarations=parse(old_algebra,PREFIX+'Terminal17ThreeFutureAlgebra','prior/INITIAL_ALGEBRA.lean.txt')
old_map={r['name']:r for r in old_declarations}
current_map={r['name']:r for r in own if r['module']==PREFIX+'Terminal17ThreeFutureAlgebra'}
ck('Exact original declaration set',set(old_map)==set(current_map))
for name,row in old_map.items():
    ck(name+' exact original public or private type',row['type']==current_map[name]['type'])
    if name not in ['SevenProfile','TripleProfile','future_at_2','future_at_7']:
        ck(name+' unchanged full declaration',row['full']==current_map[name]['full'])
ck('Exact original import option and print lines',[s for s in old_algebra.splitlines() if s.startswith(('import ','set_option ','#print axioms '))]==[s for s in algebra.splitlines() if s.startswith(('import ','set_option ','#print axioms '))])
ck('Only133 excluded closed finite branches are decided',algebra.count('decide +kernel')==133)
ck('Nineteen already true branches proved directly',algebra.count('      change TripleProfile ')==19)
ck('Four explicit r enumeration proofs',algebra.count('  have choices : r=(0 : Fin 19)')==4)
ck('Seventy-six finite inlet splits',algebra.count('    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2)')==76)
retain(D/'corrected/INVERSE.json','INVERSE.json')
retain(D/'correct_profiles.py','GENERATOR.py')
retain(D/'split_finite_proofs.py','PRIOR_PROOF_EMITTER.py')
retain(D/'corrected/DIAGNOSIS.json','DIAGNOSIS.json')
retain(D/'source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean','prior/INITIAL_ALGEBRA.lean.txt')
retain(D/'split/source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean','prior/SPLIT_ALGEBRA.lean.txt')
retain(D/'split/INVERSE.json','prior/SPLIT_INVERSE.json')
for leaf in ['INDEX.json','HANDOFF.json','COMPLETE_API.json','COMPARISON.json']:
    retain(D/'packet'/leaf,'prior/INITIAL_'+leaf)
    retain(D/'split/packet'/leaf,'prior/SPLIT_'+leaf)

failed = [x for x in checks if not x['pass']]
comparison = save('COMPARISON.json',{'schema':'P196_PHASE17_THREE_FUTURE_AUTHOR_COMPARISON_V1',
    'checks':checks,'passed':len(checks)-len(failed),'failed':len(failed),
    'native_invocations':0,'finite_predicate_evaluations':0,'physical_query_invocations':0})
review = save('REVIEW.json',{'schema':'P196_PHASE17_THREE_FUTURE_AUTHOR_REVIEW_V1',
    'status':'CLOSED_SOURCE_INTERFACE_ONLY' if not failed else 'BLOCKED',
    'checks':{'passed':len(checks)-len(failed),'failed':failed},'subjects':primary,
    'api':api,'contract':contract,'comparison':comparison,'source_index':source_index,
    'native_projection':projection,'pure_native_projection':pure_projection,'saved_projection':candidate,
    'retained_accepted_pair':retained,'findings':[{'kind':'Correction of incomplete finite profile definitions','baseline':inverse_obj['baseline'],'current':inverse_obj['current'],'inverse':pin((D/'corrected/INVERSE.json').read_bytes()),'phase17_observed_native_failure':False,'public_types_unchanged':True,'profile_definitions_corrected':True,'diagnosis':pin((D/'corrected/DIAGNOSIS.json').read_bytes())}],
    'conclusions':['Every forward witness is the omitted suffix of the same actual row; eight bits are retained separately.',
        'Both depth2 pair carries are discharged by actual high-carry recurrences, not extra caller assumptions.',
        'The phase25 head alternatives are retained whole and use the existing proof through phase28.',
        'The four finite k branches are source-only until Root performs the first native verification.',
        'Saved-data filtering is only a comparison with the proposed literal profile and makes no caps witness claim.'],
    'native_owner':'Root','author_native_invocations':0,'accepted_source_replays':0})
retain(Path(__file__),'CHECKER.py')
retain(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py','binding_helpers.py')
files = {str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']}
index = save('INDEX.json',{'schema':'P196_PHASE17_THREE_FUTURE_INDEX_V1','files':files})
handoff = save('HANDOFF.json',{'schema':'P196_PHASE17_THREE_FUTURE_HANDOFF_V1',
    'status':'SOURCE_ONLY_NOT_INVOKED' if not failed else 'BLOCKED','subjects':subjects,
    'api':api,'contract':contract,'review':review,'comparison':comparison,'source_index':source_index,
    'index':index,'native_projection':projection,'pure_native_projection':pure_projection,
    'saved_projection':candidate,'counts':{'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints),'files':len(files)+2},
    'checks':{'passed':len(checks)-len(failed),'failed':len(failed)},'native_owner':'Root'})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'native_projection':projection,'pure_native_projection':pure_projection,
    'counts':{'own':len(own),'called':len(called),'whole':len(whole),'prints':len(prints),'files':len(files)+2},
    'checks':len(checks),'failed':failed,'saved_summary':candidate_summary},ensure_ascii=False))
assert not failed
