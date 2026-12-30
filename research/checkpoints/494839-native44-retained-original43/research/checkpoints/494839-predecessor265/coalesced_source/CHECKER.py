from pathlib import Path
import copy
import json
import re
import shutil
import sys
R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/phase17_six_zero_future/coalesced'
P = D / 'packet'
P.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(R / 'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin, parse
PREFIX = 'P196.W20ScalarT240.'
checks = []
def ck(name, ok):
    checks.append({'name':name, 'pass':bool(ok)})
    assert ok, name
def save(path, obj):
    p=P/path; p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(obj, ensure_ascii=False, indent=2)+'\n')
    return pin(p.read_bytes())
def retain_text(path, text):
    p=P/path; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(text)
    return pin(p.read_bytes())
def read_input(name):
    return json.loads((D/'inputs'/name).read_text())
prior=read_input('PRIOR_COMPLETE_API.json')
column=read_input('COLUMN_API.json')
primary={
    'Terminal17SixZeroFutureAlgebra':'e9b043c54191158532df1d3828f0261e76cdc0bf',
    'Terminal17SixZeroFutureActual':'534c2c5e7d648974df13e7d21474cd341c03b129',
}
whole=[]
for row in prior['whole_sources']:
    if row['module']==PREFIX+'Terminal17ThreeFutureActual': continue
    row=copy.deepcopy(row)
    if row['module']==PREFIX+'Terminal17ThreeFutureAlgebra':
        row['role']='reference'
        row['path']='reference/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean.txt'
    whole.append(row)
for name in list(primary)+['MovingColumnDualTrap','Tail']:
    is_primary=name in primary
    local=D/'source/P196/W20ScalarT240'/(name+'.lean') if is_primary else D/'inputs'/(name+'.lean.txt')
    text=local.read_text()
    namespace=re.search(r'^namespace (\S+)',text,re.M).group(1)
    whole.append({'module':PREFIX+name,'namespace':namespace,'role':'primary' if is_primary else 'reference',
        'path':('source' if is_primary else 'reference')+'/P196/W20ScalarT240/'+name+'.lean.txt',
        'local_source':str(local),'pin':pin(text),'source_text':text,'imports':re.findall(r'^import (\S+)$',text,re.M)})
sources={s['module']:s for s in whole}
own=[]
for name,expected in primary.items():
    s=sources[PREFIX+name];ck(name+' frozen source',s['pin']['git_blob']==expected)
    own.extend(parse(s['source_text'],s['module'],s['path'])[1])
called=copy.deepcopy(prior['called_declarations'])
for row in prior['own_declarations']:
    if row['module']==PREFIX+'Terminal17ThreeFutureAlgebra' and re.fullmatch(r'row(?:18|19|20|21|22|23|24|25)',row['name']):
        row=copy.deepcopy(row);row['source_file']=sources[row['module']]['path'];called.append(row)
for row in column['own']:
    if row['name'] in ['lowCarryAt','highDigitAt','highDigitAt_eq']:
        row=copy.deepcopy(row);row['source_scoped_id']=row['module']+':'+row['name']
        row['source_file']=sources[row['module']]['path'];called.append(row)
for row in column['called']:
    if row['name']=='leftLow_le_one':
        row=copy.deepcopy(row);row['source_scoped_id']=row['module']+':'+row['name'];called.append(row)
for name,wanted in [('MovingColumnDualTrap',['moving_no_dual_trap']),('Spec',['clock','cut','leftLow'])]:
    s=sources[PREFIX+name];called.extend(parse(s['source_text'],s['module'],s['path'],wanted)[1])
prints=[]
for s in whole:
    retain_text(s['path'],s['source_text'])
    ck(s['module']+' whole source identity',pin(s['source_text'])==s['pin'])
    if s['role']=='primary':
        ck(s['module']+' no proof holes',re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M) is None)
        ck(s['module']+' no evaluator',re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M) is None)
        ck(s['module']+' imports represented',all(x in sources for x in s['imports']))
        prints.extend({'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M))
for row in own+called:
    text=sources[row['module']]['source_text'];sp=row['span']
    ck(row['source_scoped_id']+' char span',text[sp['char_start']:sp['char_end']]==row['full'])
    ck(row['source_scoped_id']+' byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==row['full'])
    ck(row['source_scoped_id']+' complete split',row['type']+row['separator']+row['body']==row['full'])
    for field in ['full','type','body']:
        ck(row['source_scoped_id']+' '+field+' identity',pin(row[field])==row[field+'_pin'])
actual=sources[PREFIX+'Terminal17SixZeroFutureActual']['source_text']
algebra=sources[PREFIX+'Terminal17SixZeroFutureAlgebra']['source_text']
main=next(x for x in own if x['name']=='caps_phase17_coalesced_future')
ck('same caps rows base',all(x in main['type'] for x in ['(rows : List (List Nat))','(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']))
ck('width three','(hw : 3≤width)' in main['type'])
ck('two actual alternatives',all(x in main['type'] for x in ['(r=6 ∧ highCarryAt','(r=8 ∧ highCarryAt','3=0)','3=1)']))
ck('no added caller gate',not any(x in main['type'] for x in ['Selection','PairProfile','FutureGate','CoalescedProfile r a']))
ck('two fixed finite lemmas',all('private theorem '+x in algebra for x in ['coalesced_six','coalesced_eight']))
ck('full final head domain retained',algebra.count('∈ [6,8]')==3)
ck('single eight-edge actual transport',actual.count('caps_forward_prefix width rows hc base hb')==8)
for phase,sd,td,bit in [(17,3,3,'a'),(18,3,3,'b'),(19,3,3,'c'),(20,3,2,'d'),(21,2,2,'e'),(22,2,2,'f'),(23,2,2,'g'),(24,2,1,'h')]:
    ck('separate inlet '+str(phase),'obtain ⟨'+bit+','+bit+'a,e'+str(phase)+'⟩' in actual)
    ck('depth/crop '+str(phase),re.search(r'\b'+str(phase)+r' \(by decide\) '+str(sd)+r' \(by decide\) \w+ '+str(td)+r' \(by decide\)',actual) is not None)
ck('single dual application',actual.count('MovingColumnDualTrap.moving_no_dual_trap')==1)
ck('same Q19 Q20 Q21','width (base+20) (rows.getD (base+19) []) (rows.getD (base+20) [])' in actual)
ck('C delayed index2','(scalarCarry ((base+20+1)%240)) (3-1)=0' in actual)
ck('low20 from actual prefix','exact low_prefix_12159 _ (leftLow_le_one _ _)' in actual)
ck('high20 from actual omitted suffix','da.symm.trans d0' in actual)
ck('previous digit from actual reverse normalization','rw [value20,cut20] at hd' in actual)
ck('no other-base equality',not any(x in actual for x in ['base+80','base + 80','Construction','rows =']))
ck('own declarations and prints',len(own)==21 and len(prints)==7)
prior_projection=read_input('PRIOR_NATIVE_PROJECTION.json')
moving_projection=read_input('MOVING_NATIVE_PROJECTION.json')
moving_receipt=read_input('MOVING_RECEIPT.json')
moving_transport=read_input('MOVING_TRANSPORT.json')
accepted={r['module']:copy.deepcopy(r) for r in prior_projection['accepted_rows']}
for row in moving_projection['accepted_rows']:
    if row['module'] in accepted:
        ck(row['module']+' shared accepted object',row['object']==accepted[row['module']]['object'])
    else:
        accepted[row['module']]=copy.deepcopy(row)
objects=R/'root_pending/checkpoint235/native/objects'
accepted[PREFIX+'MovingColumnDualTrap']={
    'module':PREFIX+'MovingColumnDualTrap','source':moving_transport['source'],
    'object':moving_transport['raw_object'],'path':moving_receipt['object'],
    'original_result':moving_transport['original_receipt'],
    'object_transport':pin((D/'inputs/MOVING_TRANSPORT.json').read_bytes()),
    'copy_authentication':moving_transport['copy_authentication'],
    'qualification':'ROOT_ACCEPTED_ORIGINAL_WITH_RETAINED_COPY_AUTHENTICATION',
    'restoration_only':True}
current_dir=R/'root_pending/checkpoint264/native/phase17_three_algebra_instance_repair'
current_receipt=json.loads((current_dir/'RECEIPT.json').read_text())
ck('803c actual native PASS',current_receipt['status']=='PASS' and current_receipt['exit_code']==0)
ck('803c current source identity',current_receipt['source_git_blob']=='803c155303f41ebe52e073b35913929d3588d209')
ck('803c six native audits',current_receipt['axiom_prints']==6)
current_object=Path(current_receipt['object'])
current_pin=pin(current_object.read_bytes())
ck('803c exact raw matches original',current_pin['bytes']==current_receipt['object_bytes'] and current_pin['sha256']==current_receipt['object_sha256'])
accepted[PREFIX+'Terminal17ThreeFutureAlgebra']={
    'module':PREFIX+'Terminal17ThreeFutureAlgebra',
    'source':sources[PREFIX+'Terminal17ThreeFutureAlgebra']['pin'],
    'object':current_pin,'path':str(current_object),
    'original_result':pin((current_dir/'RECEIPT.json').read_bytes()),
    'qualification':'ROOT_ACCEPTED_FIRST_CHANGED_SOURCE_ORIGINAL',
    'restoration_only':True}
for row in accepted.values():
    path=objects/(row['module'].replace('.','/')+'.olean')
    ck(row['module']+' accepted object exists',path.is_file())
    ck(row['module']+' accepted exact raw',pin(path.read_bytes())==row['object'])
    row['retained_path']=row.get('path')
    row['path']=str(path);row['restoration_only']=True
import_map=copy.deepcopy(prior_projection['complete_import_map'])
for mod,deps in moving_projection['complete_import_map'].items():
    if mod in import_map: ck(mod+' consistent imports',import_map[mod]==deps)
    import_map[mod]=deps
for name in primary:
    import_map[PREFIX+name]=sources[PREFIX+name]['imports']
order=[];visiting=set()
def visit(mod):
    if mod=='Std' or mod in order:return
    ck(mod+' acyclic',mod not in visiting);visiting.add(mod)
    for dep in import_map[mod]:visit(dep)
    visiting.remove(mod);order.append(mod)
for name in primary:visit(PREFIX+name)
ck('exact37 module cone',len(order)==37)
ck('exact35 accepted originals',len(accepted)==35 and set(order)==set(accepted)|{PREFIX+n for n in primary})
subjects=[{'module':PREFIX+n,'source':sources[PREFIX+n]['pin'],
    'path':sources[PREFIX+n]['local_source'],'status':'NOT_INVOKED'} for n in primary]
projection_obj={'schema':'P196_PHASE17_COALESCED_NATIVE_PROJECTION_V1',
    'status':'SOURCE_ONLY_NOT_INVOKED','scope':{'subjects':2,'pending_imports':0,'accepted_originals':35,'modules':37,'audits':7},
    'subjects':subjects,'accepted_rows':[accepted[m] for m in order if m in accepted],
    'dependency_order':order,'complete_import_map':{m:import_map[m] for m in order},
    'prints':prints,'limits':prior_projection['limits'],'objects_root':str(objects),
    'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'query_calls':0}
projection=save('NATIVE_PROJECTION.json',projection_obj)
full_order=order[:];order=[];visit(PREFIX+'Terminal17SixZeroFutureAlgebra')
pure=copy.deepcopy(projection_obj)
pure['subjects']=subjects[:1];pure['accepted_rows']=[accepted[m] for m in order if m in accepted]
pure['dependency_order']=order;pure['complete_import_map']={m:import_map[m] for m in order}
pure['prints']=[p for p in prints if p['module']==PREFIX+'Terminal17SixZeroFutureAlgebra']
pure['scope']={'subjects':1,'pending_imports':0,'accepted_originals':len(pure['accepted_rows']),'modules':len(order),'audits':len(pure['prints'])}
ck('pure1/8/9/2 scope',pure['scope']=={'subjects':1,'pending_imports':0,'accepted_originals':8,'modules':9,'audits':2})
pure_projection=save('PURE_NATIVE_PROJECTION.json',pure)
retain_text('prior/803c_ORIGINAL_RECEIPT.json',(current_dir/'RECEIPT.json').read_text())
for name in ['MOVING_RECEIPT.json','MOVING_TRANSPORT.json']:
    retain_text('prior/'+name,(D/'inputs'/name).read_text())
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_PHASE17_COALESCED_COMPLETE_API_V1',
    'status':'SOURCE_ONLY_NOT_INVOKED','own_declarations':own,'called_declarations':called,
    'whole_sources':whole,'prints':prints,'counts':counts,
    'qualification':'Exact complete own and supplier contracts. All accepted imports are reused; no finite predicate or native evaluation ran in the author checker.'})
source_index=save('SOURCE_INDEX.json',{'schema':'P196_PHASE17_COALESCED_SOURCE_INDEX_V1',
    'sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
contract=save('CONTRACT.json',{'schema':'P196_PHASE17_COALESCED_CONTRACT_V1',
    'status':'SOURCE_ONLY_NATIVE_PENDING','same_rows_caps_base':True,'minimum_width':3,
    'base_choices':[0,80,160],'entry':'Q17.take3=[10,7,r]',
    'entry_alternatives':[[6,0],[8,1]],'entry_port':'actual highCarryAt Q17 scalarCarry17 3',
    'finite_head_domains':{'22':[18],'24':[14],'25':[6,8]},
    'actual_edge_phases':list(range(17,25)),
    'source_depths':[3,3,3,3,2,2,2,2],'target_depths':[3,3,3,2,2,2,2,1],
    'conclusion':{'H19cut3':1,'H20cut3':0,'H21cut2':1,'H23cut2':0,
        'Q18':'[1,15,12] for r6; [1,15,17] for r8',
        'Q19':'[6,7,9] for r6; [6,7,14] for r8',
        'Q20':[12,15,9],'Q21':[9,5],'Q22':[18,11],
        'Q23':[16,11],'Q24':[14,3],'Q25head':8},
    'whole_word_obstruction':{'supplier':'MovingColumnDualTrap.moving_no_dual_trap',
        'moving_phase':'base+20','index':3,'A':'Q19','B':'Q20','C':'Q21',
        'loB':1,'hiB':0,'prevB':9,'contradicted_case':'actual H21cut2=0',
        'exit':'Both normalization exits of the identical Q20 equal scalarCarry(base+20).'},
    'caller_extra_selection':False,'different_base_word_equality':False,
    'other_seven_profile_branches':'No consequence for r6/inlet1 or r9/inlet0 is asserted here.',
    'saved_projection':'No saved query was replayed or re-filtered; the previous corrected 64-per-p count is unchanged.',
    'native_owner':'Root','native_projection':projection,'pure_native_projection':pure_projection})
history={}
for name in primary:
    old=D.parent/'source/P196/W20ScalarT240'/(name+'.lean')
    if old.is_file():
        history[name]=retain_text('history/LOCAL_UNINVOKED_'+name+'.lean.txt',old.read_text())
save('HISTORY.json',{'schema':'P196_PHASE17_COALESCED_HISTORY_V1',
    'uninvoked_six_zero_drafts':history,
    'change':'Add the independently hand-derived r8/inlet1 entry to one shared actual transport; keep the two original r6 public theorem types.',
    'measured_source_repair':'The separate 803c Decidable repair is accepted and reused; no theorem or limit is changed here.'})
review=save('REVIEW.json',{'schema':'P196_PHASE17_COALESCED_AUTHOR_REVIEW_V1',
    'status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','checks':{'passed':len(checks),'failed':0},
    'counts':counts,'current_sources':subjects,'native_scope':projection_obj['scope'],
    'same_actual_words_and_scalar_exit':True,'finite_head25_domain_not_strengthened':True,
    'explicit_new_assumption':'The caller chooses exactly r6/inlet0 or r8/inlet1 on the same actual Q17; no independent free port is supplied.',
    'actual_native_calls':0,'finite_predicate_calls':0,'query_calls':0,
    'accepted_originals_verified_read_only':35,'native_owner':'Root'})
comparison=save('COMPARISON.json',{'schema':'P196_PHASE17_COALESCED_COMPARISON_V1',
    'checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
retain_text('CHECKER.py',Path(__file__).read_text())
retain_text('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_PHASE17_COALESCED_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'schema':'P196_PHASE17_COALESCED_HANDOFF_V1',
    'status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'api':api,
    'source_index':source_index,'contract':contract,'review':review,'comparison':comparison,
    'index':index,'native_projection':projection,'pure_native_projection':pure_projection,
    'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},
    'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'native_projection':projection,
    'pure_native_projection':pure_projection,'counts':dict(counts,files=len(files)),
    'checks':len(checks),'failures':0}))
