from pathlib import Path
import hashlib,json,re

root=Path(__file__).resolve().parent
source=root/'NineSeventeenElevenIncoming.lean'
text=source.read_text()
ns='P196.Actual196NongrowthAdjacency.NineSeventeenElevenIncoming'
endpoints=[]
for m in re.finditer(r'^theorem (\w+)([\s\S]+?) := by\n',text,re.M):
    endpoints.append({'name':ns+'.'+m.group(1),'raw_type':m.group(2),
        'callers':['k','W','d','hW','hcanon','hprefix']})
assert len(endpoints)==2
header=text[text.index('open Lychrel196'):text.index('\nprivate theorem')]
audit='import '+ns+'\n\nnamespace P196.Root95NineSeventeenElevenAudit\n'+header+'\n'
for e in endpoints:
    audit+='\nexample'+e['raw_type']+' := by\n  exact '+e['name']+' '+' '.join(e['callers'])+'\n'
audit+='\nend P196.Root95NineSeventeenElevenAudit\n\n'
audit+='\n'.join('#print axioms '+e['name'] for e in endpoints)+'\n'
(root/'ImportedAudit.lean').write_text(audit)
def pin(p):
    b=p.read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
        'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
base=json.loads((root.parent/'root-inputs/REVIEWED_REPAIR_MANIFEST.json').read_text())
supplier=[p for p in base['providers'] if p['module'].endswith('.ElevenSevenThreeExclusion')]
assert len(supplier)==1
record={'status':'SOURCE_ONLY_UNCOMPILED','source':pin(source),
    'audit':pin(root/'ImportedAudit.lean'),'endpoints':endpoints,
    'pending_proof_suppliers':[], 'direct_accepted_supplier':supplier[0],
    'accepted_provider_map':{'commit':'284ff6eee29ac38cdd60aa4e71c37ca5ab96231a',
      'path':'research/checkpoints/actual196-10710-strict-lint-repair/REVIEWED_REPAIR_MANIFEST.json',
      'git_blob':'ca2adece8e0e5be70e9a77dbc3db4ff1f8f03883'},
    'finite_inverse_equations':[
      'prefixPredecessors [1,4,13,15+j]=[], j<2',
      'prefixPredecessors [2,9,7,11+2*j]=[[1,4,13,15+j]], j<2',
      'prefixPredecessors [4,18,15,2+5*j]=[[2,9,7,11+2*j]], j<2',
      'prefixPredecessors [9,17,11,15]=[[4,18,15,7]]',
      'noOverflowPred [9,17,11,6] 0 0=[[4,18,15,2]]'],
    'scope':'Actual canonical orbit, ownwidth>=7; no asserted generic91711 exclusion.'}
(root/'API_BINDINGS.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'source':record['source'],'audit':record['audit'],
    'full_type_bytes':[len(e['raw_type'].encode()) for e in endpoints],
    'callers':[len(e['callers']) for e in endpoints]}))
