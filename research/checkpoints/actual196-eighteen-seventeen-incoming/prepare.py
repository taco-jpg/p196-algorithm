from pathlib import Path
import hashlib,json,re

root=Path(__file__).resolve().parent
ns='P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming'
source=root/'EighteenSeventeenIncoming.lean'
text=source.read_text()
def pin(path):
 b=path.read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
endpoints=[]
for m in re.finditer(r'^theorem (\w+)([\s\S]+?) := by\n',text,re.M):
 callers=['b','c','hb','hc'] if m.group(1).endswith('inverse') else ['k','W','b','c','d','hW','hb','hc','hcanon','hprefix']
 endpoints.append({'name':ns+'.'+m.group(1),'raw_type':m.group(2),'callers':callers})
assert len(endpoints)==2
header=text[text.index('open Lychrel196'):text.index('\ntheorem')]
audit='import '+ns+'\n\nnamespace P196.Root95EighteenSeventeenAudit\n'+header+'\n'
for ep in endpoints:
 audit+='\nexample'+ep['raw_type']+' := by\n  exact '+ep['name']+' '+' '.join(ep['callers'])+'\n'
audit+='\nend P196.Root95EighteenSeventeenAudit\n\n'
audit+='\n'.join('#print axioms '+ep['name'] for ep in endpoints)+'\n'
audit+='#print Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep\n'
(root/'ImportedAudit.lean').write_text(audit)
base=json.loads((root.parent/'11712-retry-inputs/MANIFEST.json').read_text())
supplier=[p for p in base['providers'] if p['module']=='P196.Actual196FourteenSourceEighteenZeroReturnStructure']
assert len(supplier)==1
record={'module':ns,'status':'SOURCE_ONLY_UNCOMPILED','source':pin(source),'audit':pin(root/'ImportedAudit.lean'),'endpoints':endpoints,'pending_proof_suppliers':[],'direct_accepted_supplier':supplier[0],'accepted_provider_map':{'commit':'e993495aa12fcbaaefd07a5d60fe4d1c1c946cf3','path':'research/checkpoints/actual196-eleven-seven-twelve-unchanged-retry-native-preparation/inputs/MANIFEST.json','git_blob':'2f9670911aa1d804290383826466b68db2a6d330'},'scope':'Actual canonical orbit with ownwidth>=5; no whole family exclusion or occurrence claim. The source is independent of pending91711 and early-exclusion modules.'}
(root/'API_BINDINGS.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'source':record['source'],'audit':record['audit'],'full_type_bytes':[len(ep['raw_type'].encode()) for ep in endpoints],'callers':[len(ep['callers']) for ep in endpoints]}))
