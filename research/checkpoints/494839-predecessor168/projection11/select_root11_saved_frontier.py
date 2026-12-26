"""Select phase53 obligations for the eleven newly excluded roots.
Only follows the complete saved audit comparison records. No transition
arithmetic, recurrence evaluation, incoming enumeration or query is used.
"""
from pathlib import Path
from collections import Counter
import json,hashlib
R=Path('/workspace/scratch/494839441414')
O=R/'semantic_third79_certificate_preparation/root11_saved_frontier'
O.mkdir(exist_ok=True)
A=R/'semantic_stronger79_data_review'
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def load(path):
    b=path.read_bytes();return json.loads(b),pin(b)
def save(name,obj):
    b=(json.dumps(obj,ensure_ascii=False,indent=2)+'\n').encode();(O/name).write_bytes(b);return pin(b)
comp,comp_pin=load(A/'COMPARISON.json')
assert comp_pin['git_blob']=='258b9d2a2615b41ddde9d1f02250c9ae7a1ed5d6'
details,details_pin=load(A/'DECISION_AND_ROOT_COMPARISON.json')
assert details_pin==comp['decision_comparison']
third,third_pin=load(R/'root_third_column_execution/RESULT_DATA.json')
assert third_pin==comp['inputs']['thirdBase']
flat,flat_pin=load(R/'frontier_third_column_preparation/inputs/flat.json')
assert flat_pin==comp['inputs']['flat']
stages={s['phase']:s for s in flat['source_stages']}
contexts={a['id']:a for a in third['incoming_contexts']}
preimages={a['preimage']:a for a in third['incoming_preimages']}
equations={};source_records=[]
for item in comp['fresh_phases']:
    if item['phase']>53:continue
    desc=item['comparisons'];path=A/desc['path'];raw=path.read_bytes()
    assert pin(raw)=={k:desc[k] for k in ['git_blob','bytes','sha256']}
    source_records.append(desc)
    t=item['phase'];kind=item['kind']
    for line in raw.splitlines():
        key,value,branches=json.loads(line)
        if value:continue
        label=(kind,t,tuple(key) if kind=='future' else key)
        assert label not in equations
        equations[label]=branches

coverage_path=A/details['candidate_comparison']['path'];raw=coverage_path.read_bytes()
assert pin(raw)=={k:details['candidate_comparison'][k] for k in ['git_blob','bytes','sha256']}
coverage={tuple(q['key']):q for q in map(json.loads,raw.splitlines())}
def fkey(i,x,y,z,code):return (((i*19+x)*19+y)*19+z)*8+code
roots=[];all53=set();all_used=set()
for r in details['new_root_full_coverage']:
    initial=set();external_initial=Counter();initial_total=0
    for dk in r['decision_keys']:
        c=coverage[tuple(dk)];a=preimages[dk[0]];ctx=contexts[c['same_context']]
        assert c['audited_prefix_length']==c['source_candidate_count']
        for n,value,reason in c['records']:
            assert value==0
            q=ctx['triples'][n];initial_total+=1
            if reason=='FRESH_FORCED':initial.add(('forced',22,fkey(a['old_index'],q['x22'],q['y22'],q['z22'],c['forced_code'])))
            else:external_initial[reason]+=1
    pending=list(initial);seen=set();at53=set();external=Counter();saved_links=0
    while pending:
        node=pending.pop()
        if node in seen:continue
        seen.add(node);all_used.add(node)
        kind,t,key=node
        assert node in equations
        if t==53:
            assert kind=='future';at53.add(key);all53.add(key);continue
        branches=equations[node];assert len(branches)==2
        code=key%8 if kind=='forced' else None
        for branch in branches:
            eta,h0,h1,h2,x,y,z,j,value,reason=branch
            assert value is False
            saved_links+=1
            if reason=='FRESH_FORCED':
                assert kind=='forced' and t<24 and j is not None
                pending.append(('forced',t+1,fkey(j,x,y,z,code>>1)))
            elif reason=='FRESH_FUTURE':
                assert j is not None
                pending.append(('future',t+1,(j,x,y,z)))
            else:external[reason]+=1
    rows=[{'state':list(q),'prefix':stages[53]['states'][q[0]]+list(q[1:])} for q in sorted(at53)]
    roots.append({'parameter':r['parameter'],'decision_keys':r['decision_keys'],
                  'all_saved_candidates':initial_total,'unique_fresh_initial_states':len(initial),
                  'inherited_initial_negative_reasons':dict(external_initial),
                  'fresh_saved_nodes_before_or_at53':len(seen),'saved_links_followed':saved_links,
                  'inherited_negative_or_rejected_links':dict(external),
                  'phase53_obligations':rows})
projection=save('RESULT.json',{
    'schema':'p196-stronger79-root11-saved-phase53-frontier-v1',
    'status':'EXACT_SAVED_COMPARISON_PROJECTION_NO_NEW_CLASSIFICATION',
    'input_comparison':comp_pin,'input_decisions':details_pin,'input_third':third_pin,'input_flat':flat_pin,
    'comparison_record_files':source_records,'roots':roots,
    'phase53_union':[{'state':list(q),'prefix':stages[53]['states'][q[0]]+list(q[1:])} for q in sorted(all53)],
    'counts':{'roots':len(roots),'complete_decisions':len({tuple(k) for r in roots for k in r['decision_keys']}),
              'selected_fresh_nodes':len(all_used),'phase53_union':len(all53)},
    'remaining_obligations':['Every inherited early negative branch requires its retained source proof or an explicit conditional assumption.',
      'The same incoming-candidate and carry context must establish actual phase53 membership in the indicated union, unless already contradicted earlier.',
      'No original15 root exclusion is claimed by this saved projection alone.'],
    'query_calls':0,'transition_arithmetic_calls':0,'incoming_enumerations':0,'Lean_invocations':0})
print(json.dumps({'projection':projection,'roots':len(roots),'phase53_union':len(all53),'selected_fresh_nodes':len(all_used),
                  'per_root':[{'parameter':r['parameter'],'phase53':len(r['phase53_obligations'])} for r in roots]},indent=2))
