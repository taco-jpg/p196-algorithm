from pathlib import Path
from array import array
import ast,base64,collections,hashlib,json,time,zlib
ROOT=Path(__file__).resolve().parent;OLD=ROOT.parent.parent/'checkpoint268/research'
OUT=ROOT/'five_row_column_result.json'
assert not OUT.exists() and not list(ROOT.glob('five_row_reachability_*')), 'Resume the saved classification instead.'
start=time.monotonic();manifest=json.loads((ROOT/'five_row_graph_manifest.json').read_text())
compressed=b''.join(base64.b64decode(json.loads((ROOT/c['path']).read_text())['payload']) for c in manifest['chunks'])
assert hashlib.sha256(compressed).hexdigest()==manifest['compressed_sha256']
native=zlib.decompress(compressed);assert hashlib.sha256(native).hexdigest()==manifest['raw_sha256']
arcs=array('I');arcs.frombytes(native);N=manifest['states'];M=manifest['arcs']
heads=array('i',[-1])*N;previous_arc=array('i')
for ei in range(M):
    t=arcs[2*ei+1];previous_arc.append(heads[t]);heads[t]=ei
F=json.loads((OLD/'four_row_graph.json').read_text())['transitions']
E=json.loads((ROOT.parent.parent/'checkpoint255/reused_incoming_catalogue/CATALOGUE.json').read_text())['transitions']
prior=json.loads((OLD/'four_row_column_result.json').read_text())
tree=ast.parse((OLD/'four_row_column_resume.py').read_text())
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_text()
LR=ast.literal_eval(spec.split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'saved_physical_checker','exec'))
def sid(four,previous,low,high):return (four*10+previous)*4+2*low+high
results=[]
for b in prior['bases']:
    base=b['base'];targets=[]
    for ft in b['targets']:
        lowD=(ft//2)%2;pd=scalar(base+27)-(scalar(base+26)+lowD)%10
        assert 0<=pd<10
        for lowE in range(2):targets.append(sid(ft,pd,lowE,sc(base+27)))
    nex=array('i',[-2])*N;queue=collections.deque(targets)
    for t in targets:nex[t]=-1
    while queue:
        t=queue.popleft();ei=heads[t]
        while ei>=0:
            s=arcs[2*ei]
            if nex[s]==-2:nex[s]=ei;queue.append(s)
            ei=previous_arc[ei]
    raw=nex.tobytes()
    (ROOT/('five_row_reachability_%03d.json'%base)).write_text(json.dumps({'encoding':'base64(zlib(native signed int32 array))','byteorder':manifest['byteorder'],'raw_bytes':len(raw),'raw_sha256':hashlib.sha256(raw).hexdigest(),'targets':targets,'payload':base64.b64encode(zlib.compress(raw,9)).decode()},separators=(',',':'))+'\n')
    cases=[]
    for i,p in enumerate(prior['entries']):
        s=sid(p['state'],5+p['highD'],1,0);case={'profile':i,'entry_state':s,'reachable':nex[s]!=-2}
        if case['reachable']:
            path=[]
            while nex[s]>=0:ei=nex[s];path.append(ei);s=arcs[2*ei+1]
            rows={k:list(p[k]) for k in ['A','B','C','D']};rows['E']=[14,13]
            for ei in path:
                f=F[ei//40];e=E[f[2]];pd=(ei%40)//4
                for k,v in zip(rows,[e[2],e[3],e[4],f[3],f[4]+pd]):rows[k].append(v)
            for k,t in [('C',25),('D',26),('E',27)]:rows[k].append(scalar(base+t))
            width=len(rows['A']);A,B,C,D,Q=rows.values()
            low=lambda q,t,k:norm(q[:k],ll(t,(t+3)//4))[1]
            high=lambda q,t,k:norm(q[k:][::-1],sc(t))[1]
            actual=[low(A,base+23,3),high(A,base+23,3),low(B,base+24,3),high(B,base+24,3),low(C,base+25,2),high(C,base+25,2),(B[2]+high(B,base+24,3))%10,low(D,base+26,2),high(D,base+26,2),(D[1]+high(D,base+26,2))%10,low(Q,base+27,2),high(Q,base+27,2)]
            checks={'entry_exact':actual==p['old_state']+[0,p['highD'],5+p['highD'],1,0],
              'all_four_edges':all(edge(width,base+23+j,qs,qt) for j,(qs,qt) in enumerate([(A,B),(B,C),(C,D),(D,Q)])),
              'E_low_exit':norm(Q,ll(base+27,(base+30)//4))[1]==sc(base+27),
              'E_high_exit':norm(Q[::-1],sc(base+27))[1]==hh(base+27,(base+30)//4),
              'scalar_tails':[q[-1] for q in rows.values()]==[scalar(base+t) for t in [23,24,25,26,27]]}
            case.update(width=width,path=path,terminal_state=s,rows=rows,checks=checks,all_checks=all(checks.values()))
            assert case['all_checks'],case
        cases.append(case)
    bad=sum(x==-2 for x in nex)
    for ei in range(M):assert not(nex[arcs[2*ei]]==-2 and nex[arcs[2*ei+1]]!=-2)
    results.append({'base':base,'targets':targets,'reachable_states':N-bad,'bad_count':bad,'cases':cases})
result={'schema':'P196_NEW_FIVE_ROW_COLUMN_RESULT_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'graph_manifest':'five_row_graph_manifest.json','old_graph_rebuilds':0,'bases':results,'elapsed_seconds':time.monotonic()-start,'scope':'Four actual edges with five SAME rows; no complete cap or P196 verdict'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'elapsed':result['elapsed_seconds'],'bases':[{'base':b['base'],'reachable_states':b['reachable_states'],'bad_count':b['bad_count'],'entries':[{'profile':c['profile'],'reachable':c['reachable'],'width':c.get('width'),'checked':c.get('all_checks')} for c in b['cases']]} for b in results]}))
