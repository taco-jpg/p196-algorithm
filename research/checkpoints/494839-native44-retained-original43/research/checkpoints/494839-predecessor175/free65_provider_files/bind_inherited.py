"""Bind exact selected16 inherited stops to retained memo/source providers.
Only saved-record lookup and literal membership are performed.
No transition, recurrence, search, compiler, parser import or original endpoint.
"""
from pathlib import Path
import collections
import hashlib
import json
import re

ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'frontier_selected16_inherited_late_providers'
EXTRACT=ROOT/'frontier_selected16_early_graph_execution01'
INPUTS={
'external':(EXTRACT/'EXTERNAL_OBLIGATIONS.jsonl','9d759022e463e8a6aa379f719847f74aadd2faec'),
'result':(EXTRACT/'RESULT.json','a92d856ac5b2c1dd92680848c3b6145843f145f7'),
'resume0':(ROOT/'root_third65_reopening_execution/RESULT_DATA.json','7f275b56bce121575fee68fd4eae132a4c31adff'),
'resume1':(ROOT/'root_third65_resume_execution/RESULT_DATA.json','061c5dca32edc34191e9848e68603483577b20c1'),
'late_levels':(ROOT/'frontier_terminal65_negative_certificate/NEGATIVE_LEVELS.json',None),
'late_tree':(ROOT/'frontier_terminal65_negative_certificate/source/P196/W20ScalarT240/Terminal53PersistentThreeColumnLateCutTree53.lean.txt',None),
'late_actual':(ROOT/'semantic_terminal53_late_actual_review_corrected/Terminal53PersistentThreeColumnLateActual.lean.txt',None),
'selected220':(ROOT/'semantic_third79_certificate_preparation/root11_saved_frontier/RESULT.json','a51c849f195208c4bfc7ed6879fa102cc6cfa912')
}

def pin(raw):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def enc(v):return (json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode()
def main():
    OUT.mkdir(exist_ok=False)
    inputs={};values={}
    for key,(p,expected) in INPUTS.items():
        raw=p.read_bytes();identity=pin(raw)
        assert expected is None or identity['git_blob']==expected,(key,identity)
        inputs[key]={'path':str(p),'pin':identity}
        if p.suffix=='.json':values[key]=json.loads(raw)
        elif key in ['late_tree','late_actual']:values[key]=raw.decode()
    selected=collections.OrderedDict()
    for line in INPUTS['external'][0].open():
        r=json.loads(line)
        if r['label'] not in ['FREE65_NEGATIVE','LATE65_NEGATIVE']:continue
        state=r.get('state',r.get('target'));assert state and state['kind']=='future'
        key=(r['label'],state['id'])
        if key not in selected:selected[key]={'label':r['label'],'state':state,'references':[]}
        item=selected[key];assert item['state']==state
        item['references'].append({k:v for k,v in r.items() if k not in ['target','state','status','label']})
    histories={}
    for name in ['resume0','resume1']:
        h=values[name];assert h['complete'] is False
        assert h['status']=='INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS'
        table={}
        for level in h['memo_extension']:
            assert not level['unfinished_keys']
            for ordinal,row in enumerate(level['entries']):
                coord=tuple(row[:3]);assert len(row)==6
                table[(level['phase'],coord)]={'row':row,'entry_ordinal':ordinal}
        histories[name]=table
    levels=values['late_levels']['levels']
    at53=next(l['rows'] for l in levels if l['phase']==53)
    tree=values['late_tree']
    tree_body=tree.split('def tree53 : PrefixTree :=',1)[1].split('abbrev at53',1)[0]
    tree_rows=[json.loads(s) for s in re.findall(r'\[[0-9, ]+\]',tree_body)]
    assert sorted(map(tuple,tree_rows))==sorted(map(tuple,at53))
    late_set=set(map(tuple,at53))
    selected220=set(tuple(r['prefix']) for r in values['selected220']['phase53_union'])
    records=[];free_physical=set();late_physical=set();phase_counts=collections.Counter()
    for (label,stateid),entry in selected.items():
        s=entry['state'];physical=(s['phase'],tuple(s['prefix']))
        assert s['key']==[s['old_index'],*s['extras']]
        assert s['full_depth']==len(s['prefix'])
        assert s['remaining_forced_code'] is None
        entry['provider_status']='MISSING_FINITE_SOURCE_PROVIDER'
        if label=='FREE65_NEGATIVE':
            free_physical.add(physical);coord=tuple(s['key'][:3]);z=s['key'][3];hits=[]
            for name,table in histories.items():
                saved=table.get((s['phase'],coord))
                if saved and saved['row'][3]&(1<<z):
                    assert not(saved['row'][4]&(1<<z)),(name,stateid)
                    hits.append({'history':name,'original':inputs[name]['pin'],
                                 'phase':s['phase'],'entry_ordinal':saved['entry_ordinal'],
                                 'complete_saved_row':saved['row'],'tested_bit':z,
                                 'value':'COMPLETE_SAVED_NEGATIVE'})
            assert len(hits)==1,(stateid,len(hits))
            entry['computational_provider']=hits[0]
            entry['old63_phase53_member']=s['phase']==53 and tuple(s['prefix']) in late_set
            entry['selected220_phase53_member']=s['phase']==53 and tuple(s['prefix']) in selected220
            assert not entry['old63_phase53_member'] and not entry['selected220_phase53_member']
            entry['required_source_obligation']='An exact finite same-row prefix provider at this phase, or a saved-successor expansion whose leaves have such providers. A completed memo bit alone is not a Lean theorem.'
        else:
            late_physical.add(physical)
            assert s['phase']==53 and tuple(s['prefix']) in late_set
            entry['provider_status']='EXACT_EXISTING_SOURCE_BINDING_DEPENDENCIES_PENDING'
            entry['finite_literal_index']=at53.index(s['prefix'])
            entry['source_provider']={'module':'P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual',
               'source':inputs['late_actual']['pin'],
               'theorem':'W20ScalarT240.Terminal53PersistentThreeColumnLateCut.caps_phase53_seven_prefix_excluded',
               'scope':'capsB width rows=true; b=0 or80 or160; 7<=width',
               'tree_source':inputs['late_tree']['pin'],'membership':'Exact literal member of at53'}
        phase_counts[(label,s['phase'])]+=len(entry['references'])
        records.append(entry)
    late_rows=sorted([list(p) for phase,p in late_physical])
    assert len(late_rows)==2
    source="""import P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual

namespace W20ScalarT240.Terminal22Selected16InheritedLate65
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The two physical phase53 rows named by the five retained LATE65 stops. -/
def stopped53 : List (List Nat) :=
  [[12,10,7,11,14,10,2], [12,10,7,14,16,12,11]]

/-- Literal membership reuses the unchanged retained late tree. -/
theorem stopped53_subset (q : List Nat) (hq : q∈stopped53) :
    q∈Terminal53PersistentThreeColumnLateCut.at53 := by
  simp only [stopped53, List.mem_cons, List.mem_singleton] at hq
  rcases hq with rfl | rfl <;> decide

/-- The existing actual late theorem supplies exactly these two inherited stops.
This does not supply any FREE65 memo state or any incoming membership premise. -/
theorem caps_excludes_stopped53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width) :
    (rows.getD (b+53) []).take 7∉stopped53 := by
  intro h
  exact Terminal53PersistentThreeColumnLateCut.caps_phase53_seven_prefix_excluded
    width rows hc b hb hw7 (stopped53_subset _ h)

#print axioms stopped53_subset
#print axioms caps_excludes_stopped53
end W20ScalarT240.Terminal22Selected16InheritedLate65
"""
    assert re.findall(r'\[[0-9, ]+\]',source.split('def stopped53',1)[1].split('/--',1)[0])==[str(r).replace(' ','') for r in late_rows]
    srcpin=pin(source.encode())
    summary={'schema':'p196-selected16-inherited-full-depth-provider-binding-v1',
       'status':'TWO_LATE_SOURCE_PROVIDERS_BOUND_FREE65_FINITE_OBLIGATION_EXPLICIT',
       'inputs':inputs,'source':srcpin,'counts':{
         'free65_references':sum(len(r['references']) for r in records if r['label']=='FREE65_NEGATIVE'),
         'free65_distinct_saved_states':sum(r['label']=='FREE65_NEGATIVE' for r in records),
         'free65_distinct_physical_states':len(free_physical),
         'free65_early_distinct_physical_states':sum(p<53 for p,q in free_physical),
         'free65_phase53_distinct_physical_states':sum(p==53 for p,q in free_physical),
         'late65_references':sum(len(r['references']) for r in records if r['label']=='LATE65_NEGATIVE'),
         'late65_distinct_saved_states':sum(r['label']=='LATE65_NEGATIVE' for r in records),
         'late65_distinct_physical_states':len(late_physical)},
       'phase_reference_counts':[{'label':l,'phase':p,'references':n} for (l,p),n in sorted(phase_counts.items())],
       'qualification':'Saved negative classifications are retained, not recomputed. FREE65 entries have no identified finite source provider in the two exact existing phase53 providers inspected here. The new two-row source and its currently repaired late dependencies remain NOT_INVOKED.',
       'source_native_status':'NOT_INVOKED','query_calls':0,'transition_evaluations':0,
       'old_proof_replays':0,'Lean_invocations':0}
    assert summary['counts']['free65_references']==9857 and summary['counts']['late65_references']==5
    files={}
    for name,raw in [('PROVIDER_STATES.json',enc({'schema':'p196-selected16-full-depth-provider-records-v1','records':records})),
                     ('BINDING_SUMMARY.json',enc(summary)),
                     ('Terminal22Selected16InheritedLate65.lean.txt',source.encode())]:
        with (OUT/name).open('xb') as f:f.write(raw)
        files[name]=pin(raw)
    actual=values['late_actual'];start=actual.index('theorem caps_phase53_seven_prefix_excluded')
    full=actual[start:actual.index('\n#print axioms',start)]
    api={'schema':'p196-selected16-inherited-late65-api-v1','own_source':srcpin,
         'called_full_declaration':full,'called_full_declaration_pin':pin(full.encode()),
         'called_source':inputs['late_actual'],'tree_source':inputs['late_tree'],
         'two_exact_literal_rows':late_rows,'source_native_status':'NOT_INVOKED'}
    with (OUT/'COMPLETE_CALLED_API.json').open('xb') as f:f.write(enc(api))
    files['COMPLETE_CALLED_API.json']=pin(enc(api))
    index={'schema':'p196-selected16-inherited-late65-index-v1','files':[{'path':name,**p} for name,p in files.items()],
           'inputs':inputs,'mapping_source':pin(Path(__file__).read_bytes())}
    with (OUT/'INDEX.json').open('xb') as f:f.write(enc(index))
    print(json.dumps({'counts':summary['counts'],'files':files,'index':pin(enc(index))}))
if __name__=='__main__':
    main()
