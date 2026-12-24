#!/usr/bin/env python3
"""One-shot bounded BFS of the exact suffix model; never a P196 decision."""
from collections import deque
from datetime import datetime, timezone
from itertools import product
from pathlib import Path
import gzip
import hashlib
import json
import os
import time
import traceback

HERE = Path(__file__).resolve().parent
MAX_STATES = 12800
MAX_SECONDS = 45
STATE_FIELDS = ['l72','h72','p72','l73','h73','l74','h74','p74','h75']
INPUT_FIELDS = ['x','g72','g73','g74','g75']
STARTS = [
    (0,0,9,1,1,0,0,6,0), (0,0,9,1,1,0,1,7,0),
    (1,0,8,1,1,0,0,6,0), (1,0,8,1,1,0,1,7,0),
    (1,1,9,1,1,0,0,6,0), (1,1,9,1,1,0,1,7,0),
    (1,0,9,0,0,1,0,5,0), (1,0,9,0,0,1,1,6,0),
]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def valid(s):
    return all(0 <= s[j] <= 1 for j in [0,1,3,4,5,6,8]) and all(0 <= s[j] <= 9 for j in [2,7])

def step(s, i):
    l72,h72,p72,l73,h73,l74,h74,p74,h75 = s
    x,g72,g73,g74,g75 = i
    if not valid(s) or not 0 <= x <= 18 or not all(0 <= g <= 1 for g in i[1:]):
        return None
    v = (x+l72)%10+p72
    w = (v+l73)%10+(v+g73)%10
    z = (w+l74)%10+p74
    if max(v,w,z) > 18:
        return None
    if ((x+g72)//10, (v+g73)//10, (w+g74)//10, (z+g75)//10) != (h72,h73,h74,h75):
        return None
    t = ((x+l72)//10,g72,(x+g72)%10,(v+l73)//10,g73,(w+l74)//10,g74,(w+g74)%10,g75)
    return t, (x,v,w,z)

def terminal(s):
    l72,h72,p72,l73,h73,l74,h74,p74,h75 = s
    return valid(s) and h72 == 1 and l72+p72 == 5 and h73 == 0 and l73 == 0 and h74 == 1 and l74+p74 == 2 and h75 == 0

def norm(xs, carry):
    ds = []
    for x in xs:
        ds.append((x+carry)%10)
        carry = (x+carry)//10
    return ds, carry

def physical_window(xs, low, high, low_base, high_left_base, high_right):
    ds, lo = norm(xs, low)
    rs, hi = norm(list(reversed(xs)), high)
    left = [] if high_left_base is None else [high_left_base+hi]
    left_digits = ds+[low_base+lo]
    right_digits = left+list(reversed(rs))+high_right
    return [a+b for a,b in zip(left_digits,right_digits)], lo, hi

def physical_words(start_index, columns):
    if start_index < 2:
        u0 = [5,8,1,8,3,9]
    elif start_index < 6:
        u0 = [5,8,1,8,3,18]
    else:
        u0 = [5,8,1,8,17,9]
    if start_index < 6:
        v0 = [14,13,9,9,11,12]
        w0 = [10,8,0,0,4,6]
    else:
        v0 = [14,13,9,9,16,7]
        w0 = [10,8,0,0,13,15]
    z0 = [6,9,8,0,4,10]
    u = u0+[q[0] for q in columns]
    v = v0+[q[1] for q in columns]
    w = w0+[q[2] for q in columns]
    z = z0+[q[3] for q in columns]
    out72,lo72,hi72 = physical_window(u,1,1,0,8,[])
    out73,lo73,hi73 = physical_window(v,1,0,5,None,[5])
    out74,lo74,hi74 = physical_window(w,0,1,0,5,[])
    out75,lo75,hi75 = physical_window(z,1,0,2,None,[2])
    root = out75[1:]
    checks = {
        'all_source_cells_bounded': all(0 <= x <= 18 for row in [u,v,w,z] for x in row),
        'same_word_lengths': len({len(u),len(v),len(w),len(z),len(root)}) == 1,
        'actual72_equation': out72 == v+[5],
        'actual73_equation': out73 == w+[10],
        'actual73_high_guard': hi73 == 1,
        'actual74_equation': out74 == z+[2],
        'actual75_equation': out75 == [13]+root,
        'actual75_high_guard': hi75 == 0,
        'returned_prefix': root[:5] == [18,16,0,9,0],
    }
    return {'U72':u,'V73':v,'W74':w,'Z75':z,'root':root,
            'raw_outputs':[out72,out73,out74,out75],
            'actual_exits':[[lo72,hi72],[lo73,hi73],[lo74,hi74],[lo75,hi75]],
            'checks':checks}

def atomic_json(path, obj):
    tmp = path.with_suffix(path.suffix+'.tmp')
    with tmp.open('w') as f:
        json.dump(obj,f,indent=2)
        f.write('\n')
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)

def main():
    if (HERE/'result.json').exists():
        raise SystemExit('Refusing to repeat a query with an existing result.')
    intent = json.loads((HERE/'intent.json').read_text())
    if intent['model_sha256'] != digest(HERE/'Model.lean.txt') or intent['search_sha256'] != digest(HERE/'search.py'):
        raise SystemExit('Saved intent does not match these exact sources.')
    with (HERE/'execution_started.json').open('x') as marker:
        json.dump({'status':'STARTED_ONCE','started_utc':datetime.now(timezone.utc).isoformat(),
                   'intent_sha256':digest(HERE/'intent.json'),'model_sha256':digest(HERE/'Model.lean.txt'),
                   'search_sha256':digest(HERE/'search.py')},marker,indent=2)
        marker.write('\n')
        marker.flush()
        os.fsync(marker.fileno())
    started = time.monotonic()
    states = list(STARTS)
    ids = {s:j for j,s in enumerate(states)}
    parents = [None for _ in states]
    roots = list(range(len(states)))
    depths = [0 for _ in states]
    queue = deque(range(len(states)))
    expanded = []
    edges = []
    witness = None
    status = 'EXHAUSTED_NO_TERMINAL_PENDING_LEAN_BRIDGE_AND_CLOSURE'
    attempted = 0
    error = None
    try:
        while queue:
            if time.monotonic()-started >= MAX_SECONDS:
                status = 'INCOMPLETE_TIME_BUDGET'
                break
            si = queue.popleft()
            s = states[si]
            if terminal(s):
                witness = si
                status = 'TERMINAL_WITNESS_COMPUTED_PENDING_LEAN'
                break
            exhausted_budget = False
            for i in product(range(19),range(2),range(2),range(2),range(2)):
                attempted += 1
                edge = step(s,i)
                if edge is None:
                    continue
                t,columns = edge
                if not valid(t):
                    raise AssertionError('The exact bounded step left the declared finite state space.')
                if t not in ids:
                    if len(states) >= MAX_STATES:
                        status = 'INCOMPLETE_STATE_BUDGET'
                        exhausted_budget = True
                        break
                    ti = len(states)
                    ids[t] = ti
                    states.append(t)
                    parents.append((si,i,columns))
                    roots.append(roots[si])
                    depths.append(depths[si]+1)
                    queue.append(ti)
                else:
                    ti = ids[t]
                edges.append([si,list(i),ti,list(columns)])
            if exhausted_budget:
                queue.appendleft(si)
                break
            expanded.append(si)
    except Exception:
        status = 'INTERRUPTED_OR_FAILED_WITH_PARTIAL_WORK_SAVED'
        error = traceback.format_exc()
    result = {'status':status,'state_fields':STATE_FIELDS,'input_fields':INPUT_FIELDS,
              'starts':STARTS,'max_states':MAX_STATES,'max_seconds':MAX_SECONDS,
              'states_reached':len(states),'states_fully_expanded':len(expanded),
              'accepted_transitions':len(edges),'attempted_inputs':attempted,
              'elapsed_search_seconds':time.monotonic()-started,
              'max_reached_suffix_length':max(depths),'local_lean_executions':0,
              'intent_sha256':digest(HERE/'intent.json'),'model_sha256':digest(HERE/'Model.lean.txt'),
              'search_sha256':digest(HERE/'search.py'),
              'scope':'Four actual closing edges only; not a First228 witness or a P196 decision.'}
    if error:
        result['error'] = error
    if witness is not None:
        route = []
        cur = witness
        while parents[cur] is not None:
            prev,i,columns = parents[cur]
            route.append({'source_index':prev,'input':list(i),'target_index':cur,'columns':list(columns)})
            cur = prev
        route.reverse()
        result['witness'] = {'start_index':roots[witness],'terminal_index':witness,
                             'terminal_state':states[witness],'route':route,
                             'physical_words':physical_words(roots[witness],[q['columns'] for q in route])}
        if not all(result['witness']['physical_words']['checks'].values()):
            result['status'] = 'MODEL_TO_PHYSICAL_WORD_MISMATCH'
    graph = {'state_fields':STATE_FIELDS,'input_fields':INPUT_FIELDS,'states':states,
             'parents':parents,'roots':roots,'depths':depths,'fully_expanded':expanded,
             'unexpanded_queue':list(queue),'accepted_transitions':edges,
             'terminal_witness_index':witness}
    with gzip.open(HERE/'transitions.json.gz','wt',encoding='utf-8') as f:
        json.dump(graph,f,separators=(',',':'))
    result['transitions_sha256'] = digest(HERE/'transitions.json.gz')
    atomic_json(HERE/'result.json',result)
    print(json.dumps({k:result[k] for k in ['status','states_reached','states_fully_expanded',
                     'accepted_transitions','attempted_inputs','elapsed_search_seconds',
                     'max_reached_suffix_length']},indent=2))

if __name__ == '__main__':
    main()
