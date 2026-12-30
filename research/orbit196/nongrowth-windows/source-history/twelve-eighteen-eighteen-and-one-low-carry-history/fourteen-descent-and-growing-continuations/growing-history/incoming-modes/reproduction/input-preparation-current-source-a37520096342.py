"""Reuse the exact 100 closed native import objects without rebuilding."""
from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
OLD=B.parent/'orbit-c1-growing002'
PARENT='P196.Actual196FourteenSourceEighteenOneGrowingContinuation'
MODULE='P196.Actual196FourteenSourceEighteenOneGrowingModes'
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
for d in ['reports','sources/P196','lib/P196']:(B/d).mkdir(parents=True,exist_ok=True)
x=json.loads((OLD/'reports/import-closure.json').read_text())
g=json.loads((OLD/'attempt003/result.json').read_text())
assert g['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
source=OLD/'sources'/(PARENT.replace('.','/')+'.lean');obj=OLD/'lib'/(PARENT.replace('.','/')+'.olean')
assert pin(source.read_bytes())==g['source'] and pin(obj.read_bytes())==g['object']
source.chmod(0o444)
x['rows'].append({'module':PARENT,'source':g['source'],'object':g['object'],'source_path':str(source),'object_path':str(obj),'imports':re.findall(r'^import\s+([\w.]+)\s*$',source.read_text(),re.M),'authority':'exact-closed-native18-parent-canonical-adoption-separate'})
x['schema']='p196.orbit.c1-growing-modes.exact-import-closure.v1'
x['project_edges'] += [[PARENT,i] for i in x['rows'][-1]['imports'] if i.startswith('P196.')]
x['reused_parent_gate']=pin((OLD/'attempt003/result.json').read_bytes())
x['reused_parent_intake']=pin((OLD/'publication/complete-intake.json').read_bytes())
x['reused_parent_index']=pin((OLD/'publication/complete-index.json').read_bytes())
for row in x['rows']:
 for directory,key,extension,identity in [('sources','source_path','.lean','source'),('lib','object_path','.olean','object')]:
  path=B/directory/(row['module'].replace('.','/')+extension);path.parent.mkdir(parents=True,exist_ok=True)
  assert not path.exists() and not path.is_symlink()
  path.symlink_to(Path(row[key]).resolve())
  assert pin(path.read_bytes())==row[identity]
(B/'reports/import-closure.json').write_text(json.dumps(x,indent=2)+'\n')
driver=(OLD/'run_candidate.py').read_text().replace("MODULE='"+PARENT+"'","MODULE='"+MODULE+"'")
driver=driver.replace('p196.orbit.c1-growing-continuation.','p196.orbit.c1-growing-modes.')
driver=driver.replace("str(BASE/'lib')+os.pathsep+str(BASE.parent/'orbit-c1-growing001/lib')","str(BASE/'lib')")
(B/'run_candidate.py').write_text(driver)
print(json.dumps({'modules':len(x['rows']),'project_edges':len(x['project_edges']),'accepted_rebuilds':0,'parent_gate_repeated':False}))
