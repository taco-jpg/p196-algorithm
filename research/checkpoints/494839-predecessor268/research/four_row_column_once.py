from pathlib import Path
import ast,collections,hashlib,itertools,json,time,zlib,base64
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'four_row_column_result.json'
assert not OUT.exists(), 'Read the completed new four-row result; do not rerun.'
oldpath=ROOT.parent.parent/'checkpoint255/reused_incoming_catalogue/CATALOGUE.json'
oldbytes=oldpath.read_bytes()
assert hashlib.sha256(oldbytes).hexdigest()=='c8bc4d1c1458accfaae28695d1c45b71f1e549b4165dcd248672d49d32644a0a'
old=json.loads(oldbytes);S=old['states'];E=old['transitions'];lookup={tuple(v):i for i,v in enumerate(S)}
assert len(S)==640 and len(E)==12160
assert old['transition_fields']==['from','to','A_i','B_i','C_i_minus_1','low_digit_A','high_digit_A','low_digit_B','high_digit_B','low_digit_C','high_digit_C']
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_text()
LR=ast.literal_eval(spec.split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
def norm(q,c):
    digits=[]
    for x in q:digits.append((x+c)%10);c=(x+c)//10
    return digits,c
def scalar(t):return [8,16,14,10,2,4][t%6]
def sc(t):return int(scalar(t)>=10)
def ll(t,j):
    r=LR[t%8];return norm(r[:j%20],norm(r+r,0)[1])[1]
def hh(t,j):
    r=LR[t%8];return norm(r[j%20:][::-1],norm((r+r)[::-1],0)[1])[1]
def hd(t,j):return (LR[t%8][j%20]+hh(t,j+1))%10
def edge(width,t,A,B):
    cut=(t+3)//4;low,lo=norm(A,ll(t,cut));rev,hi=norm(A[::-1],sc(t));high=rev[::-1]
    if len(A)!=width or len(B)!=width or any(x<0 or x>18 for x in A+B) or lo!=sc(t) or hi!=hh(t,cut):return False
    g=int(t%2==0)
    cells=[low[i]+(high[i] if not g else hd(t,cut+19) if i==0 else high[i-1]) for i in range(width)]
    sd=(scalar(t)+sc(t))%10;raw=cells+[sd+(sd if not g else high[width-1])]
    if t%4==0:return raw[0]==LR[(t+1)%8][cut%20] and raw[1:]==B
    return raw[:width]==B and raw[width]==scalar(t+1)
def stateid(oldid,ld,hd):return 4*oldid+2*ld+hd
start=time.monotonic();F=[];pred=[[] for _ in range(2560)]
for oldid,arc in enumerate(E):
    w=arc[9]+arc[10]
    for ld,hdnext in itertools.product(range(2),repeat=2):
        hd=(w+hdnext)//10;ldnext=(w+ld)//10
        s=stateid(arc[0],ld,hd);t=stateid(arc[1],ldnext,hdnext)
        n=len(F);F.append([s,t,oldid,w,(w+ld)%10,(w+hdnext)%10]);pred[t].append(n)
graph={'schema':'P196_FOUR_ROW_EXTENSION_V1','old_input_sha256':hashlib.sha256(oldbytes).hexdigest(),'state_fields':old['state_fields']+['lowD','highD'],'state_encoding':'4*old_state+2*lowD+highD','transition_fields':['from','to','old_arc','D_i_minus_1','low_digit_D','high_digit_D'],'states':2560,'transitions':F}
graphbytes=(json.dumps(graph,separators=(',',':'))+'\n').encode();(ROOT/'four_row_graph.json').write_bytes(graphbytes)
transport={'encoding':'base64(zlib(raw_utf8))','raw_bytes':len(graphbytes),'raw_sha256':hashlib.sha256(graphbytes).hexdigest(),'data':base64.b64encode(zlib.compress(graphbytes,9)).decode()}
(ROOT/'four_row_graph_transport.json').write_text(json.dumps(transport,separators=(',',':'))+'\n')
profiles=[]
for w,z,ca,db in [(4,9,0,0),(9,9,0,0),(8,18,1,0),(8,18,1,1)]:
    for highD in range(2):
        sA=[16,11,w];sB=[14,3,z];sC=[8,12];sD=[17,5]
        bits=[(w+1)//10,ca,z//10,db,1,1,(z+db)%10]
        profiles.append({'A':sA,'B':sB,'C':sC,'D':sD,'old_state':bits,'lowD':0,'highD':highD,'state':stateid(lookup[tuple(bits)],0,highD)})
base_results=[]
for base in [0,80,160]:
    ta,tb,tc,td=[base+t for t in [23,24,25,26]]
    end=[sc(ta),sc(ta),sc(tb),sc(tb),sc(tc),sc(tc),(scalar(tb)+sc(tb))%10]
    targets=[stateid(lookup[tuple(end)],ld,sc(td)) for ld in range(2)]
    nex={s:None for s in targets};dist={s:0 for s in targets};queue=collections.deque(targets)
    while queue:
        target=queue.popleft()
        for ei in pred[target]:
            source=F[ei][0]
            if source not in nex:nex[source]=ei;dist[source]=dist[target]+1;queue.append(source)
    cases=[]
    for i,p in enumerate(profiles):
        entry=p['state'];case={'profile':i,'entry_state':entry,'reachable':entry in nex}
        if entry in nex:
            path=[];cursor=entry
            while nex[cursor] is not None:
                ei=nex[cursor];path.append(ei);cursor=F[ei][1]
            A=list(p['A']);B=list(p['B']);C=list(p['C']);D=list(p['D'])
            for ei in path:
                f=F[ei];e=E[f[2]];A.append(e[2]);B.append(e[3]);C.append(e[4]);D.append(f[3])
            C.append(scalar(tc));D.append(scalar(td));width=len(A)
            low=lambda q,t,k:norm(q[:k],ll(t,(t+3)//4))[1]
            high=lambda q,t,k:norm(q[k:][::-1],sc(t))[1]
            actual=[low(A,ta,3),high(A,ta,3),low(B,tb,3),high(B,tb,3),low(C,tc,2),high(C,tc,2),(B[2]+high(B,tb,3))%10,low(D,td,2),high(D,td,2)]
            expected=p['old_state']+[p['lowD'],p['highD']]
            checks={'entry_exact':actual==expected,'edge_A_B':edge(width,ta,A,B),'edge_B_C':edge(width,tb,B,C),'edge_C_D':edge(width,tc,C,D),'D_low_exit':norm(D,ll(td,(td+3)//4))[1]==sc(td),'D_high_exit':norm(D[::-1],sc(td))[1]==hh(td,(td+3)//4),'scalar_tails':[A[-1],B[-1],C[-1],D[-1]]==[scalar(t) for t in [ta,tb,tc,td]]}
            case.update(width=width,path=path,terminal_state=cursor,rows={'A':A,'B':B,'C':C,'D':D},checks=checks,all_checks=all(checks.values()))
        cases.append(case)
    bad=[s for s in range(2560) if s not in nex]
    assert all(not(F[ei][0] in bad and F[ei][1] not in bad) for ei in range(len(F)))
    base_results.append({'base':base,'targets':targets,'reachable_states':len(nex),'bad_states':bad,'cases':cases})
result={'schema':'P196_NEW_FOUR_ROW_COLUMN_RESULT_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'original_catalogue_sha256':hashlib.sha256(oldbytes).hexdigest(),'original_graph_replays':0,'new_states':2560,'new_edges':len(F),'graph_sha256':hashlib.sha256(graphbytes).hexdigest(),'entries':profiles,'bases':base_results,'elapsed_seconds':time.monotonic()-start,'scope':'Three actual edges with four SAME rows and exact scalar boundary; no complete cap or P196 verdict'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'states':2560,'edges':len(F),'elapsed_seconds':result['elapsed_seconds'],'bases':[{'base':b['base'],'reachable_states':b['reachable_states'],'bad_count':len(b['bad_states']),'entries':[{'profile':c['profile'],'reachable':c['reachable'],'width':c.get('width'),'all_checks':c.get('all_checks')} for c in b['cases']]} for b in base_results]}))
