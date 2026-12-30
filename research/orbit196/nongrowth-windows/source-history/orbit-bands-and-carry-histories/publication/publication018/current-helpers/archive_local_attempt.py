#!/usr/bin/env python3
"""Post-reset replacement archive helper. Retains native evidence verbatim,
including failures; no native execution, source compilation or proof credit."""
from pathlib import Path
import hashlib,json,re,sys,zipfile
R=Path('/tmp/p196-2fda-cp162-hosted')
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def write_once(p,b):
 if p.exists():assert p.read_bytes()==b,('existing differs',str(p))
 else:
  with p.open('xb') as f:f.write(b)
def main(n):
 assert re.fullmatch(r'\d{3}',n)
 B=Path('/tmp/p196-2fda-local'+n+'/p196-2fda-native162');C=R/('local'+n+'-control')
 cfg=json.loads((C/'native162-inputs.json').read_bytes())
 entries={}
 for root,prefix in [(B/'evidence','evidence/'),(C,'controls/')]:
  for p in sorted(root.rglob('*')):
   if p.is_file():
    assert not p.is_symlink();entries[prefix+p.relative_to(root).as_posix()]=p
 custody=['run_local'+n+'.py','local'+n+'-source-commit.json','local'+n+'-preflight.json','local'+n+'-reservation.json',
          'attempt'+n+'-accepted-objects-index.json','attempt'+n+'-statuses.json','attempt'+n+'-evidence-verification.json',
          'local'+n+'-interruption.json','verify_encode_new_attempt.py','archive_local_attempt.py']
 if (R/('local'+n+'-resource-observer-plan.json')).exists():
  custody.extend(['observe_native_attempt.py','local'+n+'-resource-observer-plan.json',
                  'local'+n+'-resource-observations.jsonl','local'+n+'-resource-observation-summary.json',
                  'local'+n+'-resource-observer-coverage.json'])
 for name in custody:
  p=R/name
  if p.exists():entries['custody/'+name]=p
 archive=R/('CP162_Local'+n+'_Original.zip')
 if not archive.exists():
  with zipfile.ZipFile(archive,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
   for name,p in sorted(entries.items()):z.write(p,name)
 with zipfile.ZipFile(archive) as z:
  assert sorted(z.namelist())==sorted(entries) and z.testzip() is None
  for name,p in entries.items():assert z.read(name)==p.read_bytes(),name
 rows=[]
 for name,p in sorted(entries.items()):
  b=p.read_bytes()
  if name.endswith('.olean'):continue
  try:b.decode('utf-8')
  except UnicodeDecodeError:continue
  if name.startswith('evidence/'):dest='local'+n+'/full-originals/'+name[len('evidence/'):]
  elif name.startswith('controls/'):dest='local'+n+'/full-controls/'+name[len('controls/'):]
  else:dest='local'+n+'/custody/'+name[len('custody/'):]
  if dest.endswith('runtime_manifest.json'):dest=dest[:-len('runtime_manifest.json')]+'runtime_archive_index.json'
  if dest.endswith('.lean'):dest+='.txt'
  rows.append({'original_member':name,'relative_destination':dest,'local_path':str(p),'pin':pin(b)})
 inv=R/('local'+n+'-text-inventory.json');write_once(inv,(json.dumps(rows,indent=2)+'\n').encode())
 counts={};passed=[]
 for t in cfg['targets']:
  p=B/'evidence'/t['key']/'result.json';s=json.loads(p.read_bytes())['status'] if p.exists() else 'UNSTARTED'
  counts[s]=counts.get(s,0)+1
  if s=='PASSED':passed.append(t)
 b=archive.read_bytes()
 record={'filename':archive.name,'path':str(archive),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'members':len(entries),
  'source_commit':json.loads((R/('local'+n+'-source-commit.json')).read_bytes())['commit'],'counts':counts,
  'passed_targets':len(passed),'export_entries':sum(len(t['endpoints']) for t in passed),'actual196_resolved':False}
 rp=R/('local'+n+'-archive-record.json')
 if rp.exists():
  prior=json.loads(rp.read_bytes());assert all(prior[k]==v for k,v in record.items())
 else:write_once(rp,(json.dumps(record,indent=2)+'\n').encode())
 print(json.dumps({'archive':record,'text_inventory':pin(inv.read_bytes()),'text_rows':len(rows),'helper':pin(Path(__file__).read_bytes()),'native_invocations':0},indent=2))
if __name__=='__main__':main(sys.argv[1])
