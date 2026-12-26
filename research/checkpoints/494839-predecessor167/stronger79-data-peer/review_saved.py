"""Read-only finite-equation audit of exact stronger79 output.

This never imports, evals, calls or recreates the query/future search. Each
lookup must already exist in an authenticated completed table. Scalar
substitution is nonrecursive and is restricted to recorded obligations.
"""
from pathlib import Path
from collections import Counter
import json, hashlib, time, traceback

ROOT = Path('/workspace/scratch/494839441414')
OUT = ROOT/'semantic_stronger79_data_review'
OUT.mkdir(exist_ok=True)
DETAIL = OUT/'comparison_records'
DETAIL.mkdir(exist_ok=True)
MASK = (1 << 19)-1
checks = Counter()
observed = Counter()
lookup_reasons = Counter()
inputs = {}
input_pins = {}

def pin(b):
    if isinstance(b,str): b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

def save(name,obj):
    raw=(json.dumps(obj,ensure_ascii=False,indent=2)+'\n').encode()
    (OUT/name).parent.mkdir(parents=True,exist_ok=True)
    (OUT/name).write_bytes(raw)
    return pin(raw)

def ok(test, label, detail=None):
    checks[label]+=1
    if not test: raise AssertionError((label,detail))

def load_json(path,expected=None):
    raw=Path(path).read_bytes();p=pin(raw)
    if expected: ok(p==expected,'exact_full_file',{'path':str(path),'actual':p,'expected':expected})
    return json.loads(raw),p

def bounded(n,lo,hi): return type(n) is int and lo<=n<=hi
def parameter(p): return (p['V'],p['K'],p['x'],p['y'])
def decision_key(d): return (d['preimage'],d['future'])

def write_line(f,obj): f.write(json.dumps(obj,ensure_ascii=False,separators=(',',':'))+'\n')

binding,binding_pin=load_json(ROOT/'semantic_third79_controls/DRIVER_BINDINGS.json')
boundary,boundary_pin=load_json(ROOT/'frontier_third79_reopening_preparation/BOUNDARY.json')
ok(binding['inputs']==boundary['inputs'],'same14_input_bindings')
ok(len(binding['inputs'])==14,'input_count')
for desc in binding['inputs']:
    obj,p=load_json(desc['path'],desc['pin'])
    inputs[desc['argument']]=obj[desc['json_field']] if desc['json_field'] else obj
    input_pins[desc['argument']]=p
result,result_pin=load_json(ROOT/'root_third79_reopening_execution/RESULT_DATA.json',{
    'git_blob':'24ce79393904532b9acbe6b5f62235ce04f7e9a9','bytes':4769751,
    'sha256':'b8dd3cb8f620e52cb9273fbe0f057b97f9970f08b5294d44a6d3f4c448af68e2'})
ok(result['schema']=='P196.sparse-third-column-reopening-through79.v1','result_schema')
ok(result['complete'] is True and result['stopped'] is None,'complete_no_stop')
ok(result['status']=='COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED','qualified_result_status')
ok(result['limits']==boundary['algorithm_limits'],'limits_unchanged')
source=(ROOT/'frontier_third79_reopening_preparation/reopen_third_column_through79.js').read_bytes()
ok(pin(source)==binding['source_pin'],'source_pin')
stages={s['phase']:s for s in inputs['flat'] if 22<=s['phase']<=65}
ok(set(stages)==set(range(22,66)),'complete_saved_phases')
edges={}
for t,s in stages.items():
    depth=12-((t-1)//4-5)
    ok(all(len(q)==depth and all(bounded(x,0,18) for x in q) for q in s['states']),
       'saved_natural_depth',t)
    if t==22: continue
    m={}
    for i,c,j in s['edges']:
        ok(bounded(i,0,len(stages[t-1]['states'])-1) and bounded(c,0,1)
           and bounded(j,0,len(s['states'])-1) and (i,c) not in m,'saved_edge_index',t)
        m[i,c]=j
    edges[t-1]=m

one={l['phase']:[l['visited'][:],l['live'][:]] for l in inputs['firstBase']['levels']}
for l in inputs['firstDelta']['memo_extension']:
    a,b=one[l['phase']]
    for i,(v,p) in enumerate(zip(l['visited_added'],l['live_added'])):
        ok((a[i]&v)==0 and (p&v)==p,'one_disjoint_delta')
        a[i]|=v;b[i]|=p
ok(sum(v.bit_count() for a,b in one.values() for v in a)==124289,'one_count')

def load_masks(levels, target, dimensions, expected_phases, disjoint=True):
    seen_phases=set(); total=0
    for level in levels:
        t=level['phase'];ok(t in stages and t not in seen_phases,'unique_mask_phase',t)
        seen_phases.add(t);m=target.setdefault(t,{})
        for row in level['entries']:
            ok(len(row)==dimensions+3,'mask_row_arity',(t,row[:3]))
            coord=tuple(row[:dimensions]);i=coord[0]
            ok(bounded(i,0,len(stages[t]['states'])-1) and all(bounded(x,0,18) for x in coord[1:]),
               'mask_coordinate', (t,coord))
            v,p,w=row[dimensions:]
            ok(all(bounded(a,0,MASK) for a in (v,p,w)) and p&v==p and w&p==w,
               'completed_mask_subsets',(t,coord))
            old=m.get(coord,(0,0,0))
            if disjoint: ok(old[0]&v==0,'disjoint_mask_deltas',(t,coord))
            m[coord]=(old[0]|v,old[1]|p,old[2]|w);total+=v.bit_count()
    ok(seen_phases==set(expected_phases),'mask_phase_set',sorted(seen_phases))
    return total

two={};oldthird={};resumed={};fresh={}
two_count=load_masks(inputs['twoBase']['levels'],two,2,range(22,54))
two_count+=load_masks(inputs['twoDelta']['memo_extension'],two,2,range(22,54))
oldthird_count=load_masks(inputs['thirdBase']['levels'],oldthird,3,range(22,54))
oldthird_count+=load_masks(inputs['thirdDelta']['memo_extension'],oldthird,3,range(22,54))
ok(two_count==38020 and oldthird_count==75390,'two_third_counts')
oldthird_dead=sum((v&~p).bit_count() for m in oldthird.values() for v,p,w in m.values())
ok(oldthird_dead==67893,'oldthird_dead_count')
late={}
late_rows=0;late_live=0
for l in inputs['lateBase']['levels']:
    t=l['phase'];m={}
    for i,x,y,z,v,eta,original_label in l['entries']:
        ok(isinstance(original_label,str),'retained_late_qualification')
        k=(i,x,y);a,b,w=m.get(k,(0,0,0));bit=1<<z
        ok(not a&bit and v in (0,1),'late_unique_completed')
        m[k]=(a|bit,b|(bit if v else 0),w|(bit if v and eta==1 else 0))
        late_rows+=1;late_live+=v
    late[t]=m
ok(late_rows==8227 and late_live==13,'late_counts')

def forced_map(levels,dimensions,into=None):
    into={} if into is None else into
    total=0
    for l in levels:
        t=l['phase'];ok(22<=t<=24,'forced_phase')
        m=into.setdefault(t,{})
        for k,v in l['entries']:
            ok(bounded(k,0,len(stages[t]['states'])*(19**dimensions)*8-1) and k%8 < (1<<(25-t)),
               'forced_key_bounds',(t,k))
            ok(v in (0,1,2) and k not in m,'completed_forced_unique',(t,k,v))
            m[k]=v;total+=1
    return into,total

oldtwoforced,_=forced_map(inputs['twoBase']['forced_levels'],2)
oldthirdforced,_=forced_map(inputs['thirdBase']['forced_levels'],3)
resumed_forced={};resumed_decisions={};resume_future_count=0;resume_forced_count=0
histories=[inputs['resume0'],inputs['resume1']]
for h in histories:
    ok(h['complete'] is False and h['status']=='INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS',
       'preserved_original_partial_status')
    n=load_masks(h['memo_extension'],resumed,3,range(22,66))
    resumed_forced,m=forced_map(h['forced_extension'],3,resumed_forced)
    ok(n==h['counts']['completed_future_states'] and m==h['counts']['completed_forced_states'],
       'history_classification_accounting')
    resume_future_count+=n;resume_forced_count+=m
    for d in h['future_decisions']:
        k=decision_key(d)
        if k in resumed_decisions: ok(d==resumed_decisions[k],'prior_decision_object_retained',k)
        resumed_decisions[k]=d
ok((resume_future_count,resume_forced_count,len(resumed_decisions))==(1458777,827443,441),
   'inherited_free65_counts')

fresh_count=load_masks(result['memo_extension'],fresh,3,range(22,66))
fresh_forced,forced_count=forced_map(result['forced_extension'],3)
ok(all(not l['unfinished_keys'] for l in result['memo_extension']+result['forced_extension']),
   'no_pending_export')
ok((fresh_count,forced_count)==(116098,278720),'fresh_state_counts')

def mask_value(table,t,coord,z):
    row=table.get(t,{}).get(coord)
    if row is None or not row[0]&(1<<z): return None
    return bool(row[1]&(1<<z))

def lower_reason(t,i,x,y):
    if t<=53:
        v,p=one[t];bit=1<<x
        if v[i]&bit and not p[i]&bit:return 'ONE_NEGATIVE'
        if mask_value(two,t,(i,x),y) is False:return 'TWO_NEGATIVE'
    return None

def inherited_future_reason(t,i,x,y,z):
    r=lower_reason(t,i,x,y)
    if r:return r
    if mask_value(oldthird,t,(i,x,y),z) is False:return 'THIRD_NEGATIVE'
    if mask_value(late,t,(i,x,y),z) is False:return 'LATE65_NEGATIVE'
    if mask_value(resumed,t,(i,x,y),z) is False:return 'FREE65_NEGATIVE'
    return None

def future_lookup(t,i,x,y,z,count=False):
    reason=inherited_future_reason(t,i,x,y,z)
    if reason:value=False
    else:
        value=mask_value(fresh,t,(i,x,y),z)
        ok(value is not None,'no_unclassified_future_lookup',(t,i,x,y,z))
        reason='FRESH_FUTURE'
    if count:lookup_reasons[reason]+=1
    return value,reason

def force_key(i,x,y,z,code):return (((i*19+x)*19+y)*19+z)*8+code

def inherited_forced_reason(t,i,x,y,z,code):
    r=lower_reason(t,i,x,y)
    if r:return r
    if mask_value(oldthird,t,(i,x,y),z) is False:return 'THIRD_NEGATIVE'
    if oldtwoforced[t].get(((i*19+x)*19+y)*8+code)==0:return 'TWO_FORCED_NEGATIVE'
    k=force_key(i,x,y,z,code)
    if oldthirdforced[t].get(k)==0:return 'THIRD_FORCED_NEGATIVE'
    if resumed_forced[t].get(k)==0:return 'FREE65_FORCED_NEGATIVE'
    return None

def forced_lookup(t,i,x,y,z,code,count=False):
    if t==25:return future_lookup(t,i,x,y,z,count)
    reason=inherited_forced_reason(t,i,x,y,z,code)
    if reason:value=False
    else:
        k=force_key(i,x,y,z,code);v=fresh_forced[t].get(k)
        ok(v is not None,'no_unclassified_forced_lookup',(t,k))
        value=v>0;reason='FRESH_FORCED'
    if count:lookup_reasons[reason]+=1
    return value,reason

# Independent closed decimal expression for each recorded low exit. This is
# not an imported norm/update routine and never creates a new successor state.
def decimal_exit(coefficients,inlet):
    return (inlet+sum(v*10**j for j,v in enumerate(coefficients)))//(10**len(coefficients))

left=inputs['leftRows'];low_exits={}
for t,s in stages.items():
    r=left[t%8]
    scalar_inlet=decimal_exit(r+r,0)
    left_inlet=decimal_exit(r[:((t+3)//4)%20],scalar_inlet)
    for i,p in enumerate(s['states']):
        L=decimal_exit(p,left_inlet)
        ok(L in (0,1),'fixed_actual_low_exit_bit',(t,i,L))
        low_exits[t,i]=L

def scalar_equation(t,i,x,y,z,eta):
    # Only substitutes a recorded state and one recorded carry obligation.
    p=stages[t]['states'][i];L=low_exits[t,i]
    h2=(z+eta)//10;h1=(y+h2)//10;h0=(x+h1)//10
    L1=(x+L)//10;L2=(y+L1)//10
    if t%2:
        target=((x+L)%10+(x+h1)%10,(y+L1)%10+(y+h2)%10,(z+L2)%10+(z+eta)%10)
    else:
        target=((x+L)%10+(p[-1]+h0)%10,(y+L1)%10+(x+h1)%10,(z+L2)%10+(y+h2)%10)
    ok(all(v in (0,1) for v in (h0,h1,h2,L1,L2)) and all(bounded(v,0,18) for v in target),
       'recorded_scalar_bounds',(t,i,x,y,z,eta))
    observed['fixed_scalar_equations']+=1
    return h0,h1,h2,target

terminal=inputs['terminal79']
terminal_roots=terminal['roots'];terminal_paths={w['root_index']:w['path'] for w in terminal['witnesses']}
ok(len(terminal_roots)==6859 and len(terminal_paths)==45 and terminal['complete'] is True,'closed_terminal_table')
ok(stages[65]['states']==[[5]],'terminal_base_prefix')
for n,r in enumerate(terminal_roots):
    ok(r['prefix']==[5,n//361,(n//19)%19,n%19] and r['feasible']==terminal['layers'][0]['live'][n],
       'terminal_literal_join',n)

def future_preferred(t,i,x,y,z):
    bit=1<<z;coord=(i,x,y);hint=oldthird.get(t,{}).get(coord)
    a=late.get(t,{}).get(coord);b=resumed.get(t,{}).get(coord)
    if a and a[1]&bit:hint=a;observed['late_positive_ordering_hints']+=1
    if b and b[1]&bit:hint=b;observed['resumed_future_positive_ordering_hints']+=1
    return 1 if hint and hint[1]&bit and hint[2]&bit else 0

def forced_preferred(t,k):
    old=oldthirdforced[t].get(k);retained=resumed_forced[t].get(k)
    if retained is not None and retained>0:
        observed['resumed_forced_positive_ordering_hints']+=1
        return retained-1
    return 1 if old==2 else 0

def branch(t,i,x,y,z,eta,code=None,count=True):
    h0,h1,h2,(xp,yp,zp)=scalar_equation(t,i,x,y,z,eta)
    if code is not None and h0!=(code&1):
        if count:observed['new_forced_carry_mismatches']+=1
        return [eta,h0,h1,h2,xp,yp,zp,None,False,'FORCED_CARRY_MISMATCH']
    j=edges[t].get((i,h0))
    if j is None:
        if count:observed['new_forced_missing_edges' if code is not None else 'new_future_missing_edges']+=1
        return [eta,h0,h1,h2,xp,yp,zp,None,False,'SAVED_PREFIX_EDGE_ABSENT']
    v,reason=(future_lookup(t+1,j,xp,yp,zp,count) if code is None
              else forced_lookup(t+1,j,xp,yp,zp,code>>1,count))
    return [eta,h0,h1,h2,xp,yp,zp,j,v,reason]

phase_summaries=[]
for t in range(22,66):
    nstates=nlive=0;counts_before=observed.copy()
    path=DETAIL/('future_%02d.jsonl'%t)
    with path.open('w') as f:
        for (i,x,y),(v,p,w) in sorted(fresh[t].items()):
            for z in range(19):
                bit=1<<z
                if not v&bit:continue
                actual=bool(p&bit);nstates+=1;nlive+=actual
                ok(inherited_future_reason(t,i,x,y,z) is None,'fresh_excludes_prior_negative',(t,i,x,y,z))
                if t==65:
                    n=361*x+19*y+z
                    ok(actual==terminal_roots[n]['feasible'],'fresh_terminal79_lookup',(i,x,y,z))
                    ok(not w&bit,'terminal_choice_zero')
                    observed['new_terminal_states']+=1
                    write_line(f,[[i,x,y,z],int(actual),['TERMINAL79',n]])
                    continue
                preferred=future_preferred(t,i,x,y,z)
                chosen=1 if w&bit else 0
                order=[preferred,1-preferred]
                if actual:order=order[:order.index(chosen)+1]
                comparisons=[]
                for eta in order:
                    observed['new_future_transitions']+=1
                    comparisons.append(branch(t,i,x,y,z,eta))
                ok((any(a[8] for a in comparisons))==actual,'fresh_future_equation',(t,i,x,y,z))
                if actual:ok(comparisons[-1][8] and all(not a[8] for a in comparisons[:-1]),'chosen_future_first_success')
                else:ok(len(comparisons)==2,'both_future_negative_alternatives')
                write_line(f,[[i,x,y,z],int(actual),comparisons])
    phase_summaries.append({'kind':'future','phase':t,'states':nstates,'live':nlive,'dead':nstates-nlive,
                            'comparisons':{'path':str(path.relative_to(OUT)),**pin(path.read_bytes())},
                            'counter_delta':dict(observed-counts_before)})

for t in range(22,25):
    nlive=0;counts_before=observed.copy();path=DETAIL/('forced_%02d.jsonl'%t)
    with path.open('w') as f:
        for k,value in sorted(fresh_forced[t].items()):
            a,code=divmod(k,8);a,z=divmod(a,19);a,y=divmod(a,19);i,x=divmod(a,19)
            actual=value>0;nlive+=actual
            ok(inherited_forced_reason(t,i,x,y,z,code) is None,'fresh_forced_excludes_prior_negative',(t,k))
            preferred=forced_preferred(t,k);order=[preferred,1-preferred]
            if actual:order=order[:order.index(value-1)+1]
            comparisons=[]
            for eta in order:
                observed['new_forced_transitions']+=1
                comparisons.append(branch(t,i,x,y,z,eta,code))
            ok(any(a[8] for a in comparisons)==actual,'fresh_forced_equation',(t,k))
            if actual:ok(comparisons[-1][8] and all(not a[8] for a in comparisons[:-1]),'chosen_forced_first_success')
            else:ok(len(comparisons)==2,'both_forced_negative_alternatives')
            write_line(f,[k,value,comparisons])
    phase_summaries.append({'kind':'forced','phase':t,'states':len(fresh_forced[t]),'live':nlive,
                            'dead':len(fresh_forced[t])-nlive,
                            'comparisons':{'path':str(path.relative_to(OUT)),**pin(path.read_bytes())},
                            'counter_delta':dict(observed-counts_before)})

save('FRESH_EQUATION_COMPARISON.json',{'schema':'p196-stronger79-fresh-equation-comparison-v1',
    'result':result_pin,'phase_records':phase_summaries,'checks':dict(checks),
    'observed':dict(observed),'lookup_reasons_so_far':dict(lookup_reasons),
    'classification_evaluation':'Only already-recorded finite equations. No recursive traversal, unknown-state classification, query invocation or original mutation.'})

# Complete incoming decisions are checked by finite lookup only. The original
# incoming image is never enumerated: the exact saved candidate indices are
# the domain, with the exact same three forced carry bits.
originals={decision_key(d):d for d in inputs['thirdBase']['future_decisions']}
preimages={a['preimage']:a for a in inputs['thirdBase']['incoming_preimages']}
contexts={c['id']:c for c in inputs['thirdBase']['incoming_contexts']}
decisions={decision_key(d):d for d in result['future_decisions']}
joined={decision_key(d):d for d in inputs['terminalJoin']['choices']}
ok(len(originals)==len(decisions)==549 and set(decisions)==set(originals),'complete549_decision_domain')
ok(len(preimages)==146 and len(contexts)==4,'incoming_scope')
ok(sum(len(a['candidate_indices']) for a in preimages.values())==533546,'saved_candidate_indices_total')
ok(sum(len(c['triples']) for c in contexts.values())==25382,'saved_context_triples_total')
cursor=inputs['resume1']['stopped']['active_decision']
ok(cursor['completed_candidates']==cursor['candidate_position']==1309 and
   (cursor['preimage'],cursor['future'])==(148,0),'exact_prior_completed_cursor')
decision_comparisons=[];witness_comparisons=[];fresh_keys=[]
covered_candidates=0;query_candidate_count=0
retained_negative=retained_positive=fresh_negative=fresh_positive=0
coverage_path=DETAIL/'decision_candidates.jsonl'
with coverage_path.open('w') as coverfile:
    for k,d in sorted(decisions.items()):
        old=originals[k];a=preimages[d['preimage']];ctx=contexts[a['context']]
        ok(all(d[f]==old[f] for f in ['preimage','future','parameter','old_index','c21','carries']),
           'same_original_decision_header',k)
        ok(a['c21']==ctx['c21'] and a['low21']==ctx['low21'] and a['c21']==d['c21']
           and a['old_index']==d['old_index'] and a['parameter']==d['parameter'],
           'same_actual_incoming_context',k)
        prior=resumed_decisions.get(k)
        if prior is not None and prior['feasible'] is False:
            ok(d==prior,'retained_complete_negative_object',k)
            retained_negative+=1
            decision_comparisons.append({'key':k,'class':'RETAINED_FREE65_NEGATIVE','full_object_exact':True})
            continue
        if prior is not None and prior['feasible'] is True and joined[k]['chosen_path_extends79']:
            w=prior['witness'];end=w['path22_to65'][-1]['state'];i,x,y,z=end;n=361*x+19*y+z
            ok(i==0 and terminal_roots[n]['feasible'] is True and joined[k]['terminal65']==[5,x,y,z],
               'retained_positive_terminal_join',k)
            expected={**prior,'witness':{**w,'terminal65_prefix':[5,x,y,z],
                      'terminal79_root_index':n,'path65_to79':terminal_paths[n]},
                      'reused_free65_positive_verified_to79':True}
            ok(d==expected,'retained_positive_full_object_and_suffix_exact',k)
            retained_positive+=1
            decision_comparisons.append({'key':k,'class':'RETAINED_VERIFIED79_POSITIVE','terminal_root':n,
                                         'complete44_prefix_path_exact':True,'complete15_suffix_path_exact':True})
            continue

        fresh_keys.append(k);code=sum(c<<j for j,c in enumerate(d['carries']))
        ok(all(c in (0,1) for c in d['carries']) and d.get('reopened_after_failed_chosen_witness') is True,
           'fresh_same_forced_code',k)
        candidates=a['candidate_indices']
        ok(candidates==sorted(set(candidates)) and all(0<=n<len(ctx['triples']) for n in candidates),
           'saved_candidate_domain_order',k)
        if d['feasible']:
            w=d['witness'];n=w['incoming_context_index']
            ok(w['incoming_context']==a['context'] and n in candidates,'new_positive_same_candidate',k)
            q=ctx['triples'][n]
            ok(all(w[field]==value for field,value in q.items()),'complete_incoming_assignment_exact',k)
            finalpos=candidates.index(n);fresh_positive+=1
        else:
            ok(d['witness'] is None,'negative_has_no_witness',k)
            finalpos=len(candidates)-1;fresh_negative+=1
        start=cursor['candidate_position'] if k==(cursor['preimage'],cursor['future']) else 0
        coverage=[]
        for pos,n in enumerate(candidates[:finalpos+1]):
            q=ctx['triples'][n]
            truth,reason=forced_lookup(22,a['old_index'],q['x22'],q['y22'],q['z22'],code,count=pos>=start)
            expected=bool(d['feasible'] and pos==finalpos)
            ok(truth==expected,'saved_candidate_completed_truth',(k,pos,n,reason))
            coverage.append([n,int(truth),reason]);covered_candidates+=1
            if pos>=start:query_candidate_count+=1
        write_line(coverfile,{'key':k,'forced_code':code,'source_candidate_count':len(candidates),
                             'same_context':a['context'],'audited_prefix_length':finalpos+1,
                             'prior_cursor_prefix_reused':start,'records':coverage})
        decision_comparisons.append({'key':k,'class':'FRESH_POSITIVE' if d['feasible'] else 'FRESH_NEGATIVE',
                                     'same_context':a['context'],'same_forced_code':code,
                                     'candidate_count':len(candidates),'checked_candidates':finalpos+1,
                                     'all_candidates_covered':not d['feasible'],'prior_cursor_prefix_reused':start})
        if not d['feasible']:continue

        path=d['witness']['path22_to65'];ok(len(path)==44,'new_witness_complete44',k)
        ok(path[0]['state']==[a['old_index'],q['x22'],q['y22'],q['z22']],
           'new_witness_same_initial_extended_prefix',k)
        code2=code;steps=[]
        for t,entry in zip(range(22,66),path):
            ok(entry['phase']==t and len(entry['state'])==4,'new_witness_phase',k)
            i,x,y,z=entry['state']
            ok(bounded(i,0,len(stages[t]['states'])-1) and all(bounded(v,0,18) for v in [x,y,z]),
               'new_witness_state_bounds',(k,t))
            if t==65:
                n=361*x+19*y+z
                ok(entry['eta'] is None and i==0 and terminal_roots[n]['feasible'] is True,
                   'new_witness_terminal_true',k)
                ok(d['witness']['terminal65_prefix']==[5,x,y,z]
                   and d['witness']['terminal79_root_index']==n
                   and d['witness']['path65_to79']==terminal_paths[n],
                   'new_witness_exact_audited15_suffix',k)
                steps.append({'phase':65,'state':entry['state'],'terminal_root':n,'original_suffix_exact':True})
                continue
            eta=entry['eta'];ok(eta in (0,1),'new_witness_carry_bit')
            if t<25:
                ok(fresh_forced[t].get(force_key(i,x,y,z,code2))==eta+1,
                   'new_witness_same_forced_choice',(k,t))
                b=branch(t,i,x,y,z,eta,code2,count=False);code2>>=1
            else:
                v,p,w=fresh[t].get((i,x,y),(0,0,0));bit=1<<z
                ok(v&bit and p&bit and eta==bool(w&bit),'new_witness_same_future_choice',(k,t))
                b=branch(t,i,x,y,z,eta,count=False)
            ok(b[8] is True and path[t-21]['state']==[b[7],b[4],b[5],b[6]],
               'new_witness_exact_saved_successor',(k,t))
            steps.append({'phase':t,'state':entry['state'],'equation':b})
        witness_comparisons.append({'key':k,'same_incoming_assignment':True,'same_forced_code':code,'steps':steps})

ok((retained_negative,retained_positive,fresh_negative,fresh_positive)==(280,12,80,177),
   'decision_partition')
ok(len(fresh_keys)==257 and sum(d['feasible'] for d in decisions.values())==189,'decision_totals')
ok(query_candidate_count==result['counts']['candidate_indices_examined']==753122,'exact_new_candidate_attempt_count')
ok(covered_candidates==query_candidate_count+1309,'complete_old_cursor_prefix_coverage')

prior_records=inputs['resume1']['records'];expected_records=[];expected_dropped=[]
for r in prior_records:
    kept=[]
    for w in r['retained_future']:
        d=decisions[r['preimage'],w]
        if d['feasible']:kept.append(w)
        else:expected_dropped.append({'phase16_record':r['phase16_record'],'preimage':r['preimage'],'future':w})
    if kept:expected_records.append({**r,'before_stronger79_reopening':r['retained_future'][:],'retained_future':kept})
ok(result['records']==expected_records and result['dropped_future_choices']==expected_dropped,
   'complete_record_projection')
live_keys={tuple(preimages[r['preimage']]['parameter']) for r in expected_records}
oldroots=inputs['resume1']['surviving_parameters'];allroots=inputs['thirdBase']['surviving_parameters']
ok(result['surviving_parameters']==[p for p in oldroots if parameter(p) in live_keys],
   'exact_surviving_root_projection')
ok(result['new_excluded_parameters']==[p for p in oldroots if parameter(p) not in live_keys],
   'exact_new_excluded_projection')
ok(result['cumulative_excluded_parameters']==[p for p in allroots if parameter(p) not in live_keys],
   'exact_cumulative_excluded_projection')
ok((len(oldroots),len(live_keys),len(result['new_excluded_parameters']),len(result['cumulative_excluded_parameters']),
    len(prior_records),len(expected_records),len(expected_dropped))==(84,73,11,63,356,310,377),'projection_counts')
root_coverage=[]
for p in result['new_excluded_parameters']:
    k=parameter(p)
    records=[r for r in prior_records if tuple(preimages[r['preimage']]['parameter'])==k]
    keys=sorted({(r['preimage'],w) for r in records for w in r['retained_future']})
    ok(keys and all(decisions[a]['feasible'] is False for a in keys),'new_root_all_retained_alternatives_negative',k)
    root_coverage.append({'parameter':list(k),'prior_records':records,'decision_keys':keys,
                          'all_same_context_decisions_negative':True})

# Query counters that are derivable without traversal are independently
# reconstructed from the completed finite equation graph and candidate lists.
future_live=sum(p.bit_count() for m in fresh.values() for v,p,w in m.values())
forced_live=sum(v>0 for m in fresh_forced.values() for v in m.values())
derived_counts={
    'completed_future_states':fresh_count,'completed_future_live':future_live,
    'completed_future_dead':fresh_count-future_live,'completed_forced_states':forced_count,
    'completed_forced_live':forced_live,'completed_forced_dead':forced_count-forced_live,
    'entered_future_states':fresh_count,'entered_forced_states':forced_count,
    'reserved_memo_buckets':sum(map(len,fresh.values()))+forced_count,
    'new_terminal_states':observed['new_terminal_states'],
    'new_future_transitions':observed['new_future_transitions'],
    'new_forced_transitions':observed['new_forced_transitions'],
    'new_future_missing_edges':observed['new_future_missing_edges'],
    'new_forced_missing_edges':observed['new_forced_missing_edges'],
    'new_forced_carry_mismatches':observed['new_forced_carry_mismatches'],
    'future_cache_hits':lookup_reasons['FRESH_FUTURE']-fresh_count,
    'forced_cache_hits':lookup_reasons['FRESH_FORCED']-forced_count,
    'candidate_indices_examined':query_candidate_count,
    'late_positive_ordering_hints':observed['late_positive_ordering_hints'],
    'resumed_future_positive_ordering_hints':observed['resumed_future_positive_ordering_hints'],
    'resumed_forced_positive_ordering_hints':observed['resumed_forced_positive_ordering_hints'],
    'known_one_column_dead_hits':lookup_reasons['ONE_NEGATIVE'],
    'known_two_column_dead_hits':lookup_reasons['TWO_NEGATIVE'],
    'known_third_column_dead_hits':lookup_reasons['THIRD_NEGATIVE'],
    'known_forced_two_dead_hits':lookup_reasons['TWO_FORCED_NEGATIVE'],
    'known_forced_third_dead_hits':lookup_reasons['THIRD_FORCED_NEGATIVE'],
    'late_negative_hits':lookup_reasons['LATE65_NEGATIVE'],
    'resumed_future_negative_hits':lookup_reasons['FREE65_NEGATIVE'],
    'resumed_forced_negative_hits':lookup_reasons['FREE65_FORCED_NEGATIVE']}
for k,v in derived_counts.items():ok(result['counts'][k]==v,'exact_static_counter_reconstruction',(k,v,result['counts'][k]))
ok(all(result['counts'][k]==0 for k in ['unfinished_entered_states','pending_future_bits','unresolved_old_positive_decisions']),
   'zero_unfinished_or_unknown')

custody=ROOT/'root_stronger79_result_custody'
original_index,index_pin=load_json(custody/'ORIGINAL_INDEX.json')
transport,transport_pin=load_json(custody/'TRANSPORT.json')
custody_rows=[]
for row in original_index['files']:
    path=ROOT/'root_third79_reopening_execution'/row['path']
    expected={k:row[k] for k in ['git_blob','bytes','sha256']}
    actual=pin(path.read_bytes());ok(actual==expected,'original_file_custody',row['path'])
    custody_rows.append({'path':row['path'],**actual,'materialized_raw':row['materialized_raw']})
import gzip,base64
for t in transport['records']:
    parts=[]
    for row in t['parts']:
        b=(custody/row['path']).read_bytes()
        ok(pin(b)=={k:row[k] for k in ['git_blob','bytes','sha256']},'original_transport_part',row['path'])
        parts.append(b.strip())
    compressed=base64.b64decode(b''.join(parts),validate=True)
    ok(len(compressed)==t['compressed']['bytes'] and hashlib.sha256(compressed).hexdigest()==t['compressed']['sha256'],
       'original_compressed_identity')
    raw=gzip.decompress(compressed)
    ok(pin(raw)==t['original']==result_pin and raw==(ROOT/'root_third79_reopening_execution/RESULT_DATA.json').read_bytes(),
       'lossless_original_result_transport')
execution,execution_pin=load_json(custody/'EXECUTION_RECEIPT.json')
host,host_pin=load_json(custody/'HOST_RECEIPT.json')
auth,auth_pin=load_json(custody/'INPUT_AUTHENTICATION.json')
hostauth,hostauth_pin=load_json(custody/'HOST_AUTHENTICATION.json')
ok(auth['inputs']==binding['inputs'],'all14_worker_authentication_records')
expected_host_inputs=[{k:a[k] for k in ['argument','path','pin']} for a in binding['inputs']]
ok(hostauth['inputs']==expected_host_inputs,'all14_host_authentication_records')
ok(auth['program']==hostauth['source']==binding['source_pin'] and auth['boundary']==hostauth['boundary']==boundary_pin,
   'original_exact_source_boundary')
ok(execution['counts']==result['counts'] and execution['complete']==result['complete'] and execution['stopped'] is None,
   'original_receipt_result_count_identity')
ok({k:execution['original_result'][k] for k in ['git_blob','bytes','sha256']}==result_pin,
   'original_execution_result_pin')
ok(execution['surviving_parameters']==[list(parameter(p)) for p in result['surviving_parameters']]
   and execution['new_excluded_parameters']==[list(parameter(p)) for p in result['new_excluded_parameters']],
   'original_receipt_root_projection')
ok(host['outcome']=='COMPLETE_COMPUTATIONAL_RESULT_RETAINED' and host['exit_code']==0
   and host['kill_reason'] is None and host['host_error'] is None and host['verification_error'] is None,
   'original_host_qualified_success')
ok(host['mathematical_invocations']==host['mathematical_invocation_upper_bound']==1
   and host['retry_allowed'] is False,'one_original_invocation_no_retry')
ok(host['rss_observation']['peak_observed_bytes']==513425408 and host['host_wall_seconds']<60,
   'original_bounded_observations')
ok(all(result[k]==0 for k in ['old_one_column_query_replays','old_two_column_query_replays',
   'old_third_column_query_replays','old_sparse_query_replays','old_terminal_query_replays',
   'incoming_image_enumerations','old_transition_model_invocations','old_census_replays','Lean_invocations']),
   'original_zero_replay_claims_retained')

prior_files=[
 'frontier_third65_partial_data_review/REVIEW.json',
 'frontier_third65_resume_data_review/REVIEW.json',
 'frontier_terminal79_data_review/REVIEW.json',
 'root_stronger79_review/SOURCE_REVIEW.json',
 'root_stronger79_review/CONTROL_REVIEW.json']
prior=[]
for path in prior_files:
    b=(ROOT/path).read_bytes();prior.append({'path':path,**pin(b)})
    target=OUT/'prior'/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(b)

decision_pin=save('DECISION_AND_ROOT_COMPARISON.json',{
    'schema':'p196-stronger79-decision-root-comparison-v1','result':result_pin,
    'decision_partition':{'retained_negative':280,'retained_positive':12,'fresh_negative':80,'fresh_positive':177},
    'complete_decisions':decision_comparisons,'new_root_full_coverage':root_coverage,
    'complete_new_positive_witnesses':witness_comparisons,
    'candidate_comparison':{'path':str(coverage_path.relative_to(OUT)),**pin(coverage_path.read_bytes())},
    'projection':{'old_roots':84,'roots':73,'new_exclusions':11,'cumulative_exclusions':63,
                  'old_records':356,'records':310,'dropped_future_choices':377},
    'same_incoming_enumeration_replays':0,'query_invocations':0})
custody_pin=save('CUSTODY_COMPARISON.json',{
    'schema':'p196-stronger79-original-custody-comparison-v1','original_index':index_pin,
    'transport':transport_pin,'raw_result':result_pin,'original_files':custody_rows,
    'input_pins':input_pins,'execution_receipt':execution_pin,'host_receipt':host_pin,
    'input_authentication':auth_pin,'host_authentication':hostauth_pin,
    'original_host_outcome':host['outcome'],'host_wall_seconds':host['host_wall_seconds'],
    'rss_observation':host['rss_observation'],
    'raw_git_materialization':False,'full_lossless_transport_verified':True,
    'prior_qualifications':'Both prior free65 original partial/failure labels remain unchanged. Existing computational or native acceptance is not upgraded by this review.'})
full=save('COMPARISON.json',{
    'schema':'p196-stronger79-independent-data-comparison-v1','status':'PASS_SAVED_EQUATIONS_AND_PROJECTION',
    'subject':result_pin,'source':pin(source),'boundary':boundary_pin,'inputs':input_pins,
    'reused_peers':prior,'fresh_phases':phase_summaries,'decision_comparison':decision_pin,
    'custody_comparison':custody_pin,'counts':dict(checks),'total_checks':sum(checks.values()),
    'fixed_nonrecursive_scalar_equations':observed['fixed_scalar_equations'],
    'derived_query_counters':derived_counts,'lookup_reason_counts':dict(lookup_reasons),
    'no_recursion_or_query':'All reads are from already completed saved masks. Finite scalar substitutions validate recorded obligations; they never classify or insert an unknown state.',
    'all_prior_classification_obligation_loops_repeated':False,
    'query_invocations':0,'model_invocations':0,'incoming_image_enumerations':0,'Lean_invocations':0})
report=save('REVIEW.json',{
    'schema':'p196-stronger79-independent-saved-data-review-v1',
    'status':'CLOSED_SAVED_DATA_PASS_NO_NATIVE_CLAIM','subject':result_pin,
    'source_peer':prior[3],'control_peer':prior[4],'prior_data_peers':prior[:3],
    'comparison':full,'decision_comparison':decision_pin,'custody_comparison':custody_pin,
    'checks':sum(checks.values()),'fresh_future_states':116098,'fresh_forced_states':278720,
    'fixed_nonrecursive_scalar_equations':observed['fixed_scalar_equations'],
    'findings':[
      'All14 raw input identities and all13 original result/host files match their frozen authentication. The4,769,751-byte result is recovered exactly from11 original lossless transport parts; no raw Git blob is claimed.',
      'Both carry alternatives of every fresh negative and the chosen-order prefix of every fresh positive match the saved successor/rejection obligation. No unknown state is used as negative.',
      'The inherited1,458,777 free65 future and827,443 forced classifications are reused by exact identity without repeating their obligation loops. Weaker positives only order alternatives; fresh classifications never shortcut on them.',
      'All549 original same-preimage/same-c22,c23,c24 decisions are retained:280 exact inherited negatives,12 exact inherited witnesses extended by the original79 table,80 new negatives and177 new positives.',
      'Every new negative has complete saved-candidate coverage. All177 new44-phase witnesses join the exact15-phase audited terminal79 witness. The prior148/0 completed prefix of1309 candidates stays bound.',
      'The exact projection is84 to73 roots and356 to310 records, with11 new and63 cumulative exclusions. All eleven exclusions retain full coverage of their original decision alternatives.',
      'All30 reconstructible state/cache/attempt counters match the original result. No pending state, pending bit or unresolved decision remains.',
      'The original status remains computational only. The stale prose about149+108 unresolved decisions describes the initial scope; final complete=true and zero-unknown counters are authoritative and are not rewritten.'
    ],
    'mathematical_scope':'Necessary width>=15 continuation, original same incoming context and same forced carries, no55/56/57 profile, no outgoing79 or cap construction.',
    'remaining_Lean_obligations':['Finite complete successor certificates and actual same-row consumers remain separate source/native work.','No new root is asserted excluded without the stated width and original incoming assumptions.'],
    'host_outcome':host['outcome'],'host_wall_seconds':host['host_wall_seconds'],
    'rss_peak_observed_bytes':host['rss_observation']['peak_observed_bytes'],
    'review_actions':{'query_invocations':0,'model_invocations':0,'incoming_enumerations':0,'Lean_invocations':0,
                      'original_evidence_mutations':0,'original_acquisitions':0}})
print(json.dumps({'report':report,'comparison':full,'checks':sum(checks.values()),
                  'fixed_scalar_equations':observed['fixed_scalar_equations'],
                  'fresh_states':fresh_count+forced_count,'decision_partition':[280,12,80,177]},indent=2))
