from pathlib import Path
import json,re,hashlib
root=Path(__file__).resolve().parent
p=root/'IncomingPortCountermodel.lean'; s=p.read_text()
ns='P196.Actual196NongrowthAdjacency.IncomingPortCountermodel'
eps=[{'name':ns+'.'+m.group(1),'raw_type':m.group(2),'callers':[]}
     for m in re.finditer(r'^theorem (\w+)([\s\S]+?) := by\n',s,re.M)]
assert len(eps)==2
audit='import '+ns+'\n\nnamespace P196.Root95IncomingPortCountermodelAudit\nopen DecimalDigits FoldedDecimal SevenColumnProjection\nopen '+ns+'\nset_option autoImplicit false\nset_option Elab.async false\n'
audit+='\nexample : sourceWord=(fun i => [10,7,10,8,8,10,7,10].getD i 0) := rfl\n'
audit+='example : imageWord=nextColumns sourceWord 8 := rfl\n'
for e in eps: audit+='\nexample'+e['raw_type']+' := by\n  exact '+e['name']+'\n'
audit+='\nend P196.Root95IncomingPortCountermodelAudit\n\n'+'\n'.join('#print axioms '+e['name'] for e in eps)+'\n'
(root/'ImportedAudit.lean').write_text(audit)
def pin(p):
 b=p.read_bytes(); return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
base=json.loads((root.parent/'root-inputs/REVIEWED_REPAIR_MANIFEST.json').read_text())
lookup={x['module']:x for x in base['providers']}; selected=set()
def visit(n):
 if n in ['Std','Lean','Init']:return
 if n in selected:return
 assert n in lookup,n
 for i in lookup[n]['imports']:visit(i)
 selected.add(n)
visit('P196.Agent104P620Witness.ActualPrefix')
record={'status':'SOURCE_ONLY_UNCOMPILED','source':pin(p),'audit':pin(root/'ImportedAudit.lean'),
 'endpoints':eps,'definitions':{'sourceWord':'fun i => [10,7,10,8,8,10,7,10].getD i 0','imageWord':'nextColumns sourceWord 8'},
 'providers':[x for x in base['providers'] if x['module'] in selected],
 'scope':'Original Admissible/nextColumns/carry countermodel only. No Canonical(orbit196k) occurrence is asserted. Upper indices are9,8,7,6,5; the incoming p is source carry7=0.'}
(root/'API_BINDINGS.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'source':record['source'],'audit':record['audit'],'providers':len(selected),'type_bytes':[len(e['raw_type'].encode()) for e in eps]}))
