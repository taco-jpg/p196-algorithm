"""Select a finite proof-obligation closure from completed saved labels.

No unknown state is classified, no model/query function is imported, and no
new path search is run. Existing old63 trees are stopping leaves. For an
inherited completed negative lacking a saved detailed equation, only its two
fixed scalar equations are substituted, with targets required to have an
already completed negative label. No partialEdgeB evaluator is invoked.
"""
from pathlib import Path
from collections import Counter,deque
import json,hashlib
R=Path('/workspace/scratch/494839441414')
P=R/'semantic_third79_certificate_preparation'
O=P/'late_delta_selection';O.mkdir(exist_ok=True)
A=R/'semantic_stronger79_data_review'
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def load(p,expected=None):
    b=p.read_bytes();h=pin(b)
    if expected:assert h==expected,(p,h,expected)
    return json.loads(b),h
def save(name,obj):
    b=(json.dumps(obj,ensure_ascii=False,indent=2)+'\n').encode();(O/name).write_bytes(b);return pin(b)
cmp,cmp_pin=load(A/'COMPARISON.json');assert cmp_pin['git_blob']=='258b9d2a2615b41ddde9d1f02250c9ae7a1ed5d6'
frontier,frontier_pin=load(P/'root11_saved_frontier/RESULT.json');assert frontier_pin['git_blob']=='a51c849f195208c4bfc7ed6879fa102cc6cfa912'
old,old_pin=load(R/'frontier_terminal65_negative_certificate/NEGATIVE_CLOSURE.json')
old_api,old_api_pin=load(R/'frontier_terminal65_negative_certificate/PUBLIC_API.json')
assert old_api_pin['git_blob']=='2ed22f1979ab9806146bb72fe01da1ff025fdf17'
flat,flat_pin=load(R/'frontier_third_column_preparation/inputs/flat.json',cmp['inputs']['flat'])
left,left_pin=load(R/'frontier_third_column_preparation/inputs/left_rows.json',cmp['inputs']['leftRows'])
result,result_pin=load(R/'root_third79_reopening_execution/RESULT_DATA.json',cmp['subject'])
histories=[]
for name,path in [('resume0','root_third65_reopening_execution/RESULT_DATA.json'),('resume1','root_third65_resume_execution/RESULT_DATA.json')]:
    histories.append(load(R/path,cmp['inputs'][name])[0])
late,late_pin=load(R/'root_third_terminal65_execution/RESULT_DATA.json',cmp['inputs']['lateBase'])
terminal,terminal_pin=load(R/'semantic_terminal79_execution/RESULT_DATA.json',cmp['inputs']['terminal79'])
stages={s['phase']:s for s in flat['source_stages'] if 53<=s['phase']<=65}
edges={t-1:{(i,c):j for i,c,j in s['edges']} for t,s in stages.items() if t>53}
old_rows={l['phase']:{tuple(q) for q in l['rows']} for l in old['levels']}
assert set(old_rows)==set(range(53,66)) and not old_rows[65]
tables={};fresh_equations={};saved_detail_pins=[]
def add_masks(data,tag):
    for l in data:
        t=l['phase']
        if t<53:continue
        for i,x,y,v,p,w in l['entries']:
            for z in range(19):
                bit=1<<z
                if not v&bit:continue
                k=(t,i,x,y,z);truth=bool(p&bit)
                previous=tables.get(k)
                if previous and previous['value'] is False:assert not truth
                if tag=='STRONGER79' or previous is None:tables[k]={'value':truth,'origin':tag}
for h,tag in zip(histories,['FREE65_FIRST','FREE65_SECOND']):add_masks(h['memo_extension'],tag)
for l in late['levels']:
    for i,x,y,z,v,eta,qualification in l['entries']:
        tables[l['phase'],i,x,y,z]={'value':bool(v),'origin':'OLD_LATE65'}
add_masks(result['memo_extension'],'STRONGER79')
for rec in cmp['fresh_phases']:
    if rec['kind']!='future' or rec['phase']<53:continue
    d=rec['comparisons'];p=A/d['path'];raw=p.read_bytes();assert pin(raw)=={k:d[k] for k in ['git_blob','bytes','sha256']}
    saved_detail_pins.append(d)
    for line in raw.splitlines():
        q,v,bs=json.loads(line)
        if not v:fresh_equations[(rec['phase'],*q)]=bs

def decimal_exit(q,c):return (c+sum(v*10**j for j,v in enumerate(q)))//10**len(q)
lows={}
def inherited_equations(k):
    t,i,x,y,z=k;p=stages[t]['states'][i]
    if (t,i) not in lows:
        r=left[t%8];ll=decimal_exit(r[:((t+3)//4)%20],decimal_exit(r+r,0));lows[t,i]=decimal_exit(p,ll)
    L=lows[t,i];answer=[]
    for eta in (0,1):
        h2=(z+eta)//10;h1=(y+h2)//10;h0=(x+h1)//10;L1=(x+L)//10;L2=(y+L1)//10
        xp=(x+L)%10+((x+h1)%10 if t%2 else (p[-1]+h0)%10)
        yp=(y+L1)%10+((y+h2)%10 if t%2 else (x+h1)%10)
        zp=(z+L2)%10+((z+eta)%10 if t%2 else (y+h2)%10)
        j=edges[t].get((i,h0))
        assert all(0<=a<=18 for a in (xp,yp,zp)) and all(a in (0,1) for a in (L,h0,h1,h2))
        answer.append([eta,h0,h1,h2,xp,yp,zp,j,False,'INHERITED_COMPLETED_EQUATION'])
    return answer

queue=deque((53,*r['state']) for r in frontier['phase53_union'])
selected={};branches=[];reused=Counter();origins=Counter();fixed_checks=0
while queue:
    k=queue.popleft();t,i,x,y,z=k
    if k in selected:continue
    row=tuple(stages[t]['states'][i]+[x,y,z])
    assert len(row)==7-(t-53)//4
    if row in old_rows[t]:
        reused['initial_or_selected_old_tree']+=1;continue
    assert t<65,'Terminal negatives must be rejected by the endpoint guard, not selected as source rows.'
    label=tables.get(k);assert label is not None and label['value'] is False,(k,label)
    assert len(selected)<100000,'Fixed selection resource boundary; no new classification permitted.'
    selected[k]=row;origins[label['origin']]+=1
    if k in fresh_equations:
        bs=fresh_equations[k];equation_origin='CLOSED_STRONGER79_COMPARISON'
    else:
        bs=inherited_equations(k);fixed_checks+=2;equation_origin='CLOSED_FREE65_LABEL_FIXED_SCALAR_SUBSTITUTION'
    assert len(bs)==2 and {b[0] for b in bs}=={0,1}
    for b in bs:
        eta,h0,h1,h2,xp,yp,zp,j,value,reason=b;assert value is False
        record={'source':list(k),'source_prefix':list(row),'eta':eta,'fixed_equation':b,'equation_origin':equation_origin}
        if j is None:
            assert (i,h0) not in edges[t]
            record.update({'target':None,'disposition':'SAVED_PREFIX_EDGE_ABSENT_FINITE_IMPLICATION_STILL_REQUIRED'})
        else:
            target=(t+1,j,xp,yp,zp);q=tuple(stages[t+1]['states'][j]+[xp,yp,zp])
            record.update({'target':list(target),'target_prefix':list(q)})
            if t+1==65:
                n=361*xp+19*yp+zp
                assert j==0 and terminal['roots'][n]['prefix']==list(q) and terminal['roots'][n]['feasible'] is False
                record.update({'disposition':'COMPLETE_TERMINAL79_GUARD_FALSE','terminal_root_index':n});reused['terminal79_negative']+=1
            elif q in old_rows[t+1]:
                record['disposition']='REUSE_OLD63_TREE';reused['old63_target']+=1
            else:
                lab=tables.get(target);assert lab is not None and lab['value'] is False,(target,lab)
                record['disposition']='NEW_DELTA_TARGET';queue.append(target)
        branches.append(record)
levels=[]
for t in range(53,66):
    rows=sorted({q for k,q in selected.items() if k[0]==t})
    assert len(rows)==sum(k[0]==t for k in selected)
    levels.append({'phase':t,'depth':7-(t-53)//4,'rows':[list(q) for q in rows],
                   'state_keys':[list(k) for k in sorted(selected) if k[0]==t]})
assert not levels[-1]['rows']
out=save('RESULT.json',{
    'schema':'p196-stronger79-root11-late-delta-obligations-v1','status':'SAVED_COMPLETED_LABEL_SELECTION_NO_NEW_QUERY',
    'inputs':{'review':cmp_pin,'frontier':frontier_pin,'old63_closure':old_pin,'old63_api':old_api_pin,
              'flat':flat_pin,'leftRows':left_pin,'result':result_pin,'lateBase':late_pin,'terminal79':terminal_pin},
    'source_comparison_records':saved_detail_pins,'phase53_initial':frontier['phase53_union'],
    'levels':levels,'branches':branches,'reused_old63_tree_rows':sum(len(v) for v in old_rows.values()),
    'counts':{'initial_phase53':len(frontier['phase53_union']),'new_delta_nodes':len(selected),'branch_obligations':len(branches),
              'terminal65_nodes':0,'inherited_fixed_equations':fixed_checks,'origins':dict(origins),'reuse':dict(reused)},
    'remaining_finite_obligation':'Each two-carry branch is a full forestStepClaim implication under actual partialEdgeB and terminalGuard, not a claim based solely on the saved edge table.',
    'early_context_qualification':frontier['remaining_obligations'],
    'old_finite_transition_proofs_reexecuted':0,'query_calls':0,'model_function_calls':0,'unknown_states_classified':0,
    'incoming_enumerations':0,'Lean_invocations':0})
print(json.dumps({'result':out,'counts':json.loads((O/'RESULT.json').read_text())['counts'],
                  'phase_sizes':[(l['phase'],len(l['rows'])) for l in levels]},indent=2))
