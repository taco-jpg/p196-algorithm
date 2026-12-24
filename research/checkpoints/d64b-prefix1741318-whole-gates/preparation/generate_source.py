"""Materialize whole1741318 Lean sources from saved layers only.
No transition evaluation, compiler, original model, or solver is called.
"""
from pathlib import Path
import ast,hashlib,json,re
HERE=Path(__file__).resolve().parent
CENTRAL=Path('/workspace/scratch/p196_d64b_recovery_20261223')
P15=CENTRAL/'closure_current/prefix1741315_remote_ci/payload/lean/P196/N228RootPrefix1741315'
P16=CENTRAL/'remote_progress/prefix1741316/payload/lean/P196/N228RootPrefix1741316'
PINS={"fifteen_data":"de3e16016cf1d8a882af8656e0032a7db3f8568e901b55ddb3db9bd1e08e48fa","fifteen_basic":"8d77752d835edfa1872d9f39a7f0580c752bb81c9017f74c4a4445d583c8e233","sixteen_data":"ed50b81cd687a45db2624e73964d5625c779b80fa7d38c068989647e020263c4","sixteen_basic":"a73f9c2e2d675120ffc8d2188945cb4b8998149615990d565fd435b37b3d1434"}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
compact=lambda x:json.dumps(x,separators=(',',':'))
def emit(path,text):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():assert path.read_text()==text
    else:path.write_text(text)
assert sha(HERE/'result.json')=='4a91ae287d3cfabd9bd120b122d1918eaafd894e1385ca83362758ebfc74a064'
assert sha(HERE/'transition_journal.jsonl')=='1442af2fbbba423548003c82042a1ba38d45c1de43e5ffcb32dd950065e11025'
r=json.loads((HERE/'result.json').read_bytes());states=r['states']
assert r['new_transition_evaluations']==20 and r['reused_completed_transitions']==0
assert states[0]==[[17,4,13,18]] and r['counts']==[1,1,2,2,4,4]
journal=[json.loads(s) for s in (HERE/'transition_journal.jsonl').read_text().splitlines()]
assert len(journal)==40
n=0
for t in range(5):
    target=set()
    for P in states[t]:
        for c in [0,1]:
            i,o=journal[2*n:2*n+2];n+=1
            assert i['status']=='INTENT' and o['status']=='COMPLETED' and i['sequence']==o['sequence']==n
            assert i['key']==o['key']==[t,P,c]
            if o['result']['kind']=='PREFIX':target.add(tuple(o['result']['prefix']))
            else:assert o['result']['kind']=='REJECTED'
    assert target==set(map(tuple,states[t+1]))
dependencies={}
for label,folder in [('fifteen',P15),('sixteen',P16)]:
    for name in ['Data','Basic']:
        p=folder/(name+'.lean');assert sha(p)==PINS[label+'_'+name.lower()]
        dependencies[label+'_'+name.lower()]={'path':str(p),'sha256':sha(p)}
def family(path,t):
    text=path.read_text()
    return ast.literal_eval(re.search(r'^def prefixes'+str(t)+r' : List \(List Nat\) := (.*)$',text,re.M).group(1))
f15=family(P15/'Data.lean',5);f16=family(P16/'Data.lean',5)
assert all(P in f15 or P in f16 for P in states[5])
join=[{'prefix':P,'targets':[{'namespace':ns,'index':f.index(P)} for ns,f in [('N228RootPrefix1741315',f15),('N228RootPrefix1741316',f16)] if P in f]} for P in states[5]]
out=HERE/'source/P196/N228RootPrefix1741318'
data='import Init\n\nnamespace N228RootPrefix1741318\n'
for t,rows in enumerate(states):data+='def prefixes'+str(t)+' : List (List Nat) := '+compact(rows)+'\n'
data+='end N228RootPrefix1741318\n';emit(out/'Data.lean',data)
basic='''import P196.N228RootPrefix1741318.Data
import P196.N228RootPrefix1741315.Basic
import P196.N228RootPrefix1741316.Basic

namespace N228RootPrefix1741318
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

'''
for t in range(5):
    basic+=f'''theorem checked{t} : stepCheck (tableFrame {t}) prefixes{t} prefixes{t+1} = true := by
  decide +kernel

theorem step{t} (Q Z : List Nat) (hE : Accept (tableFrame {t}) Q Z)
    (hp : HasPrefix prefixes{t} Q) : HasPrefix prefixes{t+1} Z :=
  transfer (tableFrame {t}) prefixes{t} prefixes{t+1} Q Z
    (by decide) (by decide) (by decide) checked{t} hp hE

'''
basic+='''/-- The actual phase5 prefix belongs to one of two previously checked families. -/
theorem phase5_cover (P : List Nat) (h : P ∈ prefixes5) :
    P ∈ N228RootPrefix1741315.prefixes5 ∨ P ∈ N228RootPrefix1741316.prefixes5 := by
  simp only [prefixes5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem phase5_joins (Q : List Nat) (h : HasPrefix prefixes5 Q) :
    HasPrefix N228RootPrefix1741315.prefixes5 Q ∨
    HasPrefix N228RootPrefix1741316.prefixes5 Q := by
  obtain ⟨P,hP,T,hQ⟩ := h
  rcases phase5_cover P hP with h15 | h16
  · exact Or.inl ⟨P,h15,T,hQ⟩
  · exact Or.inr ⟨P,h16,T,hQ⟩

'''
for label,ns,last in [('fifteen','N228RootPrefix1741315',16),('sixteen','N228RootPrefix1741316',10)]:
    basic+=f'''theorem no_after5_{label} (Q : Nat → List Nat)
    (hE : ∀ t, t < 16 → Accept (tableFrame t) (Q t) (Q (t+1)))
    (h5 : HasPrefix {ns}.prefixes5 (Q 5)) : False := by
'''
    for t in range(5,last):
        basic+=f'  have h{t+1} := {ns}.step{t} (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}\n'
    basic+=f'  obtain ⟨S,hS,_,_⟩ := h{last}\n  exact List.not_mem_nil hS\n\n'
basic+='''/-- Five new original transfers join the same phase5 word to a checked suffix chain. -/
theorem no_literal_sixteen (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,18] ++ T)
    (hE : ∀ t, t < 16 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := ⟨[17,4,13,18],by decide,T,hroot⟩
'''
for t in range(5):basic+=f'  have h{t+1} := step{t} (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}\n'
basic+='''  rcases phase5_joins (Q 5) h5 with h15 | h16
  · exact no_after5_fifteen Q hE h15
  · exact no_after5_sixteen Q hE h16

'''
old=(P15/'Basic.lean').read_text()
suffix=old[old.index('theorem no_original_sixteen'):old.index('#print axioms no_literal_sixteen')]
suffix=suffix.replace('N228RootPrefix1741315','N228RootPrefix1741318').replace('[17,4,13,15]','[17,4,13,18]').replace('first228_no_prefix1741315','first228_no_prefix1741318')
basic+=suffix
endpoints=[f'checked{i}' for i in range(5)]+['phase5_cover','phase5_joins','no_after5_fifteen','no_after5_sixteen','no_literal_sixteen','no_original_sixteen','first228_no_prefix1741318']
for n in endpoints:basic+='#print axioms '+n+'\n'
basic+='end N228RootPrefix1741318\n';emit(out/'Basic.lean',basic)
manifest={'schema':'p196-whole1741318-prepared-source-v1','status':'SOURCE_ONLY_CANONICAL_GATES_REQUIRED',
 'initial':[17,4,13,18],'scope':'Original First228 roots0,76,152 independently forbid [17,4,13,18] with arbitrary finite suffix. Five new actual opening transfers join the same phase5 word to prior fifteen or sixteen suffix chains.',
 'result_sha256':sha(HERE/'result.json'),'journal_sha256':sha(HERE/'transition_journal.jsonl'),
 'discovery_new_transition_evaluations':20,'saved_states':[len(x) for x in states],
 'generation_transition_evaluations':0,'source_row_count':sum(len(x) for x in states[:-1]),
 'saved_phase5_literal_join':join,'dependencies':dependencies,
 'files':[{'module':'P196.N228RootPrefix1741318.'+n,'path':str(out/(n+'.lean')),'sha256':sha(out/(n+'.lean')),'bytes':(out/(n+'.lean')).stat().st_size} for n in ['Data','Basic']],
 'endpoints':['N228RootPrefix1741318.'+n for n in endpoints],'generator_sha256':sha(__file__),
 'dependency_fifteen_status':'Fully checked and published481/8043897953',
 'dependency_sixteen_status':'Canonical PASS; actual artifact review/publication must be bound before activation.',
 'Lean_launches':0,'original_queries':0,'runtime_activation':False}
emit(HERE/'prepared_manifest.json',json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print(json.dumps({'manifest_sha256':sha(HERE/'prepared_manifest.json'),'files':manifest['files'],'source_rows':manifest['source_row_count'],'saved_join':join,'generation_transition_evaluations':0,'Lean_launches':0,'original_queries':0}))
