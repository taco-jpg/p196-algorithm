"""Check the one supplied profile cycle and finite graph; no assignment search."""
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
def pin(raw):
    b = raw.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def check(data):
    results=[]
    def require(name,condition):
        results.append({'name':name,'pass':bool(condition)})
        if not condition: raise AssertionError(name)
    edges=data['edges']; rank=data['rank_until_M2']
    for state, targets in edges.items():
        require('nonempty successors '+state, bool(targets))
        for t in targets:
            require('closure '+state+' -> '+t,t in edges)
            if state!='M2': require('rank '+state+' -> '+t,rank[t]<rank[state])
    memo={'M2':0}
    def distance(s,trail=()):
        if s in memo:return memo[s]
        require('acyclic before M2 '+s,s not in trail)
        memo[s]=1+max(distance(t,trail+(s,)) for t in edges[s])
        return memo[s]
    for s in edges:require('exact longest distance '+s,distance(s)==rank[s])
    require('M3 distance6',distance('M3')==6)
    require('J distance4',distance('J')==4)
    require('M2 revisit upper11',1+max(distance(t) for t in edges['M2'])==11)
    c=data['cycle'];a=c['a'];e=c['e'];states=c['states']
    require('eighteen columns',len(a)==len(e)==18)
    require('nine pair cycle',states==['M2','M0','M7','M5','M3','M1','M8','M6','M4','M2'])
    for x,y in zip(states,states[1:]):require('cycle edge '+x+' -> '+y,y in edges[x])
    for i in range(18):
        prev=(i-1)%18;nxt=(i+1)%18
        elow=int(e[prev]==10);eback=int(e[i]==10);einner=int(e[nxt]==10)
        require('A actual-format carry equations '+str(i),a[i]//10==0)
        require('A growing equation '+str(i),e[i]==a[i]+a[prev])
        require('E low/reflected equations '+str(i),(e[i]+elow)//10==eback and (e[i]+einner)//10==eback)
        require('E growing equation U9 '+str(i),(e[i]+elow)%10+e[prev]+eback==9+10*int(e[prev]==10))
    for row,low,back in [('U',0,1),('T',1,0),('R',0,1)]:
        require(row+' emission9',(9+low)%10+(9+back)%10==9)
        require(row+' exact low/reflected cuts',(9+low)//10==low and (9+back)//10==back)
    for i,b in enumerate([2,0,7,5,3,1,8,6,4]):
        require('pair current base '+str(i),a[2*i]==b)
        require('pair current E8 '+str(i),e[2*i]==8)
    require('no global realization claimed',c['global_realization_claimed'] is False)
    require('not global index0',c['offset_zero_is_global_zero'] is False)
    return {'schema':'p196-supplied-pair-profile-cycle-data-v1','status':'PASS_DATA_ONLY',
            'checks':results,'check_count':len(results),'rank_until_M2':rank,
            'limits':['The input graph is projected from the cited exact source contracts; no native admission is performed.',
                      'This checks one explicit supplied local profile cycle, not a scalar census or a globally admissible orbit.',
                      'The rank decreases only until M2 and resets at its outgoing edges.',
                      'Actual room, widths, endpoints, SAME selected and all full pair records remain necessary.',
                      'No Lean theorem or global contradiction follows from these DATA checks alone.'],
            'input':pin(json.dumps(data,indent=2,ensure_ascii=False)+'\n'),
            'actions':{'native':0,'provider_original':0,'refs':0,'assignment_search':0}}

if __name__=='__main__':
    data=json.loads((HERE/'TRANSITIONS.json').read_text());report=check(data)
    raw=json.dumps(report,indent=2,ensure_ascii=False)+'\n'
    if '--verify' in sys.argv:
        assert (HERE/'DATA_REPORT.json').read_text()==raw
    else:(HERE/'DATA_REPORT.json').write_text(raw)
    print(json.dumps({'status':report['status'],'checks':report['check_count'],'report':pin(raw)}))
