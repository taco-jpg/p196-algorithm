"""Finite carry-state investigation, DATA only; no Lean or actual196 orbit evaluation."""
from pathlib import Path
from itertools import product
from collections import deque, defaultdict
import json, hashlib, ast
BASE=Path('/workspace/scratch/ab208c869d0b/research_cache/two_nongrowing_recurrence')
ROOT=BASE.parent/'two_nongrowing_preimage_compatibility'
def pin(raw):
    if isinstance(raw,str):raw=raw.encode()
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
records=json.loads((BASE/'EXISTING_ACCEPTED_API_RECORDS.json').read_text())
old=json.loads((ROOT/'RESULT.json').read_text())
def word_tables(s):
    tables=[];pos=0
    while True:
        p=s.find('∈ ([',pos)
        if p<0:break
        start=p+3;depth=0;end=None
        for j in range(start,len(s)):
            if s[j]=='[':depth+=1
            elif s[j]==']':
                depth-=1
                if depth==0:end=j+1;break
        assert end is not None
        tail=s[end:s.find('\n',end) if '\n' in s[end:] else len(s)]
        if 'Word × Word × Word × Word' in tail:
            tables.append(ast.literal_eval(s[start:end]))
        pos=end
    return tables
fork=records['actual_eleven_older_incoming_forks1']
tables=word_tables(fork['full_types'][0]);assert tables
# The last full four-row table is the strongest retained fixed-prefix table.
prefixes=[dict(A=a,F=f,G=g,H=h) for a,f,g,h in tables[-1] if a==[9,16,11,9,13]]
assert len(prefixes)==3,prefixes
states=list(product(range(2),repeat=6))
edges={s:[] for s in states}
for s in states:
    lh,bh,lg,bg,lf,bf=s
    for x,bhn,bgn,bfn in product(range(19),range(2),range(2),range(2)):
        if (x+bhn)//10!=bh:continue
        y=(x+lh)%10+(x+bhn)%10
        if (y+bgn)//10!=bg:continue
        z=(y+lg)%10+(y+bgn)%10
        if (z+bfn)//10!=bf:continue
        dst=((x+lh)//10,bhn,(y+lg)//10,bgn,(z+lf)//10,bfn)
        assert dst in edges
        edges[s].append(dict(H=x,G=y,F=z,start=s,end=dst))
START=(0,0,0,0,0,1)
def follow_prefix(pref):
    paths=[[]]
    for i in range(5):
        paths=[p+[e] for p in paths for e in edges[p[-1]['end'] if p else START]
               if all(e[k]==pref[k][i] for k in ('H','G','F'))]
    return paths
def shortest(start,goal,allowed=None):
    q=deque([start]);seen={start:None}
    while q:
        s=q.popleft()
        if goal(s):
            out=[]
            while seen[s] is not None:
                prev,e=seen[s];out.append(e);s=prev
            return list(reversed(out))
        for e in edges[s]:
            if allowed and not allowed(e):continue
            t=e['end']
            if t not in seen:seen[t]=(s,e);q.append(t)
    return None
def paths_n(start,n,condition):
    out=[[]]
    for i in range(n):
        out=[p+[e] for p in out for e in edges[p[-1]['end'] if p else start] if condition(i,e)]
    return out
GPROFILES=[
 ((3,4,15),(1,0,0,1),(0,0,1,0)),
 ((3,14,14),(0,0,1,1),(0,1,1,1)),
 ((13,4,5),(1,1,0,0),(1,0,0,0)),
 ((13,14,4),(0,1,1,0),(1,1,0,1)),
 ((3,9,15),(0,0,0,1),(0,1,1,0)),
 ((13,9,4),(1,1,1,0),(1,0,0,1))
]
# Correct first profile from the exact accepted six-row supplier:
# (3,4,15): low=(1,0,0,1), reflected=(0,0,1,0).
def matching_target(s,prof):
    vals,lo,ba=prof
    def cond(i,e):
        return (e['G']==vals[i] and e['F']==(7,9,10)[i]
          and e['start'][2:4]==(lo[i],ba[i]) and e['end'][2:4]==(lo[i+1],ba[i+1])
          and e['start'][5]==(0,1,1)[i] and e['end'][4]==(0,0,1)[i])
    return paths_n(s,3,cond)
def carry(q):
    c=[0]
    for x in q:c.append((x+c[-1])//10)
    return c
def next_row(q):
    c=carry(q);d=[(x+c[i])%10 for i,x in enumerate(q)]
    if c[-1]:d.append(c[-1])
    return [x+y for x,y in zip(d,reversed(d))]
def actual_profile(q,v):
    c=carry(q);L=len(q)
    return dict(columns=q[v:v+3],low=c[v:v+4],reflected=[c[L-v-i] for i in range(4)])
def complete_word(path):
    half=[e['H'] for e in path]
    q=half+list(reversed(half))
    rows=[q]
    for _ in range(5):rows.append(next_row(rows[-1]))
    H,G,F,A,E,D=rows
    return dict(width=len(H),v=None,H=H,G=G,F=F,A=A,E=E,D=D,
        clocks=[carry(q)[-1] for q in rows[:-1]],current_prefix=D[:6])
def validate_word(w,v,prof):
    L=w['width'];H,G,F,A,E,D=[w[k] for k in ['H','G','F','A','E','D']]
    assert all(q==q[::-1] and all(0<=x<=18 for x in q) and q[0]>0 for q in [H,G,F,A,E,D])
    assert carry(H)[-1]==carry(G)[-1]==0 and carry(F)[-1]==1
    assert F[v:v+3]==[7,9,10]
    assert A[v+1:v+3]==[17,0]
    assert actual_profile(G,v)==dict(columns=list(prof[0]),low=list(prof[1]),reflected=list(prof[2]))
    assert [carry(F)[v+1],carry(F)[v+2],carry(F)[v+3]]==[0,0,1]
    assert [carry(F)[L-v-i] for i in range(3)]==[0,1,1]
    assert v+2<L
    return dict(current_six_matches=D[:6]==[1,7,15,11,6,14],
        all_five_clock_matches=w['clocks']==[0,0,1,1,1],
        conditional_A_v_eleven=A[v]==11,
        seventh_F5=F[5],fixed_HGF_prefix_matches=True)
results=[]
diagonal=lambda s:s[0]==s[1] and s[2]==s[3] and s[4]==s[5]
for pref in prefixes:
    p5=follow_prefix(pref);p6=[p+[e] for p in p5 for e in edges[p[-1]['end']] if e['F'] in (6,15)]
    prefix_report=dict(prefix=pref,path_count_after5=len(p5),path_count_after6=len(p6),targets=[])
    for prof in GPROFILES:
        found=[]
        for pre in p6:
            start=pre[-1]['end']
            # Explore all reachable carry states with one shortest exact path each.
            q=deque([start]);reach={start:[]}
            while q:
                s=q.popleft()
                for e in edges[s]:
                    t=e['end']
                    if t not in reach:reach[t]=reach[s]+[e];q.append(t)
            for s,mid in reach.items():
                for target in matching_target(s,prof):
                    tail=shortest(target[-1]['end'],diagonal)
                    if tail is None:continue
                    whole=pre+mid+target+tail;v=len(pre)+len(mid)
                    w=complete_word(whole);w['v']=v
                    validity=validate_word(w,v,prof)
                    found.append((len(whole),v,whole,w,validity))
        found.sort(key=lambda item:(not item[4]['current_six_matches'],not item[4]['all_five_clock_matches'],item[0],item[1],item[3]['H']))
        if found:
            length,v,path,w,validity=found[0]
            prefix_report['targets'].append(dict(G_columns=prof[0],reachable=True,
                candidate_count=len(found),witness=w,validity=validity,path=path))
        else:prefix_report['targets'].append(dict(G_columns=prof[0],reachable=False))
    results.append(prefix_report)
report=dict(schema='p196-two-nongrowth-carry-recurrence-exploration-v1',
 status='UNFORMALIZED_FINITE_STATE_AND_COMPLETE_WORD_CALCULATION',
 input_local_counts=[r['count'] for r in old['targets']],states=len(states),
 edges=sum(map(len,edges.values())),initial_state=START,
 inherited_prefix_authority=dict(carrier=fork['carrier'],status=fork['status'],source_sha256=fork['source_sha256']),
 accepted_r6_prefix_count=len(prefixes),results=results,
 qualification='These complete admissible symmetric column words are finite-history models. None is asserted to lie on the orbit of196. No transfer of the SAME selected Q certificate to an earlier time is assumed.',
 native=0,provider_originals=0,refs=0)
raw=json.dumps(report,indent=2,ensure_ascii=False)+'\n'
(BASE/'EXPLORATION.json').write_text(raw)
print(json.dumps(dict(pin=pin(raw),states=len(states),edges=report['edges'],
 summary=[dict(prefix=x['prefix'],after5=x['path_count_after5'],after6=x['path_count_after6'],targets=[dict(G=y['G_columns'],reachable=y['reachable'],v=y.get('witness',{}).get('v'),width=y.get('witness',{}).get('width'),validity=y.get('validity')) for y in x['targets']]) for x in results]),ensure_ascii=False))
