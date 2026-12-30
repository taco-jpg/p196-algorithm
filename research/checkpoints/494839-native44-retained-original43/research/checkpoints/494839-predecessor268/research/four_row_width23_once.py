from pathlib import Path
import ast,base64,hashlib,json,time,zlib
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'four_row_width23_result.json'
assert not OUT.exists(), 'Use the saved result; this query is not replayable.'
start=time.monotonic()
prior=json.loads((ROOT/'four_row_column_result.json').read_text())
graph_bytes=(ROOT/'four_row_graph.json').read_bytes()
assert hashlib.sha256(graph_bytes).hexdigest()==prior['graph_sha256']
F=json.loads(graph_bytes)['transitions']
old_bytes=(ROOT.parent.parent/'checkpoint255/reused_incoming_catalogue/CATALOGUE.json').read_bytes()
assert hashlib.sha256(old_bytes).hexdigest()==prior['original_catalogue_sha256']
E=json.loads(old_bytes)['transitions']
# Reuse only the exact physical checker definitions, never the previous query.
tree=ast.parse((ROOT/'four_row_column_resume.py').read_text())
selected=[n for n in tree.body if isinstance(n,ast.FunctionDef)]
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_text()
LR=ast.literal_eval(spec.split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
exec(compile(ast.Module(body=selected,type_ignores=[]),'saved_physical_checker','exec'))
results=[];all_layers=[]
for b in prior['bases']:
    base=b['base'];layers=[{s:-1 for s in b['targets']}]
    for remaining in range(1,21):
        layer={};prev=layers[-1]
        for ei,f in enumerate(F):
            if f[1] in prev and f[0] not in layer:layer[f[0]]=ei
        layers.append(layer)
    cases=[]
    for i,p in enumerate(prior['entries']):
        s=p['state'];case={'profile':i,'reachable':s in layers[20]}
        if case['reachable']:
            path=[]
            for remaining in range(20,0,-1):
                ei=layers[remaining][s];path.append(ei);s=F[ei][1]
            rows={k:list(p[k]) for k in ['A','B','C','D']}
            for ei in path:
                f=F[ei];e=E[f[2]]
                for k,v in zip(['A','B','C','D'],[e[2],e[3],e[4],f[3]]):rows[k].append(v)
            rows['C'].append(scalar(base+25));rows['D'].append(scalar(base+26))
            A,B,C,D=[rows[k] for k in ['A','B','C','D']]
            low=lambda q,t,k:norm(q[:k],ll(t,(t+3)//4))[1]
            high=lambda q,t,k:norm(q[k:][::-1],sc(t))[1]
            actual=[low(A,base+23,3),high(A,base+23,3),low(B,base+24,3),high(B,base+24,3),low(C,base+25,2),high(C,base+25,2),(B[2]+high(B,base+24,3))%10,low(D,base+26,2),high(D,base+26,2)]
            checks={'width23':all(len(q)==23 for q in rows.values()),'entry_exact':actual==p['old_state']+[p['lowD'],p['highD']],
                    'edge_A_B':edge(23,base+23,A,B),'edge_B_C':edge(23,base+24,B,C),'edge_C_D':edge(23,base+25,C,D),
                    'D_low_exit':norm(D,ll(base+26,(base+29)//4))[1]==sc(base+26),
                    'D_high_exit':norm(D[::-1],sc(base+26))[1]==hh(base+26,(base+29)//4),
                    'scalar_tails':[q[-1] for q in rows.values()]==[scalar(base+t) for t in [23,24,25,26]]}
            case.update(path=path,terminal_state=s,rows=rows,checks=checks,all_checks=all(checks.values()))
            assert case['all_checks'],case
        cases.append(case)
    results.append({'base':base,'cases':cases});all_layers.append(layers)
raw=json.dumps(all_layers,separators=(',',':')).encode()
(ROOT/'four_row_width23_layers_transport.json').write_text(json.dumps({'encoding':'base64(zlib(UTF8 JSON))','raw_bytes':len(raw),'raw_sha256':hashlib.sha256(raw).hexdigest(),'payload':base64.b64encode(zlib.compress(raw,9)).decode()},indent=2)+'\n')
out={'schema':'P196_NEW_FOUR_ROW_WIDTH23_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_graph_sha256':prior['graph_sha256'],'graph_rebuilds':0,'new_question':'Exactly20 additional columns; width23 at the Construction lower bound','bases':results,'elapsed_seconds':time.monotonic()-start}
OUT.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'elapsed_seconds':out['elapsed_seconds'],'cases':sum(len(b['cases']) for b in results),'reachable':sum(c['reachable'] for b in results for c in b['cases']),'checked':sum(c.get('all_checks',False) for b in results for c in b['cases'])}))
