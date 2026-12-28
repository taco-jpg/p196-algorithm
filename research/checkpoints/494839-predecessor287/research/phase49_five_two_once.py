from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase49_five_two_result.json';GUARD=ROOT/'phase49_five_two_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Read the saved original; do not repeat.'
base=ROOT.parent.parent
prior=(base/'checkpoint286/research/phase49_fourth_result.json').read_bytes()
assert hashlib.sha1(b'blob '+str(len(prior)).encode()+b'\0'+prior).hexdigest()=='f296a6ce4f083a032ea500596c4c24aa0d48e024'
helper=(base/'checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
spec=(base/'checkpoint267/research/Spec_input.lean').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
scope={'LR':LR}
defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-definitions-only>','exec'),scope)
step=scope['step'];script_sha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
pair53={(10,2),(10,4),(10,5),(10,6),(10,7),(14,10),(14,11),(14,12),(14,14),(14,15)}
triples49={(10,3,9),(10,6,5),(10,6,6),(10,8,6),(10,8,7),(10,8,8),(10,8,9)}
retained=json.loads(prior)['survivors']
joined=[(i,r) for i,r in enumerate(retained) if tuple(r['rows']['49'][:3]) in triples49 and tuple(r['rows']['53'][1:3]) in pair53]
selected=[(i,r) for i,r in joined if r['rows']['49'][:3]==[10,6,5]]
with GUARD.open('x') as f:
 json.dump({'schema':'P196_ONCE_QUERY_GUARD_V1','status':'ENTERED','script_sha256':script_sha,
 'domain':'New fifth49 coordinate for saved Q49[10,6,5] records, four actual cut5 links, then four new cut4 links at53..56 to SAME55 highcut3=1.',
 'old_query_replays':0,'originals':1},f,indent=2)
start=time.monotonic();survivors=[];extensions=[];evaluated=0;future_evaluated=0
for index,old in selected:
 for z,bits in itertools.product(range(19),itertools.product(range(2),repeat=4)):
  evaluated+=1;q=old['rows']['49']+[z];rows={'49':q};valid=True
  for t,A,oldcut in zip(range(49,53),bits,old['cut4_49to52']):
   if (q[4]+A)//10!=oldcut:valid=False;break
   q=step(t,q,A)[:(4 if t==52 else 5)]
   if q[:len(old['rows'][str(t+1)])]!=old['rows'][str(t+1)]:valid=False;break
   if any(x>18 for x in q):valid=False;break
   rows[str(t+1)]=q
  if not valid:continue
  ext={'prior_index':index,'fifth49':z,'cut5_49to52':bits,'rows':rows}
  extensions.append(ext)
  for ports in itertools.product(range(2),repeat=4):
   future_evaluated+=1;q=rows['53'];future={};valid=True
   for t,A in zip(range(53,57),ports):
    if t==55 and (q[3]+A)//10!=1:valid=False;break
    q=step(t,q,A)[:(3 if t==56 else 4)]
    if any(x>18 for x in q):valid=False;break
    if t==54 and q[:2]!=[7,6]:valid=False;break
    if t==55 and q[:2]!=[14,12]:valid=False;break
    if t==56 and q[1] not in {2,7,9}:valid=False;break
    future[str(t+1)]=q
   if valid:survivors.append({**ext,'cut4_53to56':ports,'future':future})
result={'schema':'P196_NEW_PHASE49_FIFTH_TWO_LINK_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':script_sha,'retained_fourth_git_blob':'f296a6ce4f083a032ea500596c4c24aa0d48e024',
 'joined_actual_theorems':['3c08b1e8257ec7c17b318ed97e4617cd7bc9fec5','4ccc4d96aa19b7f2a6830675cf6ce48643ddd8c2'],
 'old_records':len(retained),'joined_records':len(joined),'selected_records':len(selected),
 'new_fifth_evaluated':evaluated,'new_fifth_extensions':len(extensions),'future_evaluated':future_evaluated,
 'survivor_count':len(survivors),'fifth49':sorted({s['fifth49'] for s in survivors}),
 'fourth53':sorted({s['rows']['53'][3] for s in survivors}),
 'paired49_53':sorted({(retained[s['prior_index']]['y49'],s['fifth49'],s['rows']['53'][3]) for s in survivors}),
 'extensions':extensions,'survivors':survivors,'old_query_replays':0,'originals':1,
 'elapsed_seconds':time.monotonic()-start,'scope':'SAME-row necessity relaxation; no cap witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in {'extensions','survivors'}},indent=2))
