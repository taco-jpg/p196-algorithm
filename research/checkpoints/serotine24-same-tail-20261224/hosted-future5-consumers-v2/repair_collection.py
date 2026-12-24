from pathlib import Path
import json,hashlib
b=Path('/workspace/scratch/ee28969dc423/evidence/future5_hosted');h=b/'history/collector_parse_failure001';h.mkdir(parents=True,exist_ok=True)
for name in ['collect.py','physical_manifest.json','forced_manifest.json','source_only_preflight.json','review_request.json']:
 p=b/name;q=h/name;v=p.read_bytes()
 if q.exists():assert q.read_bytes()==v
 else:q.write_bytes(v)
 if name!='collect.py':p.unlink()
p=b/'collect.py';s=p.read_text()
old='''  for key in ['physical','forced']:
   m=BASE/key/'input_manifest.json'
   if not m.is_file():continue
   target=json.loads(m.read_text())['target']
   for role in ['compile_source','object']:
    source=pathlib.Path(target[role])
    if source.is_file():copy(source,pathlib.Path('new-module')/key/source.relative_to(BASE/key/'overlay'))
  dependency=BASE/'dependencies.json'
  if dependency.is_file():
   for item in json.loads(dependency.read_text())['acceptance_files']:
    source=pathlib.Path(item['path'])
    if source.is_relative_to(ACCEPTED) and source.is_file():
     copy(source,pathlib.Path('prior-accepted')/source.relative_to(ACCEPTED))
'''
new='''  targets={'physical':'EightBulkWidthTwoPhysicalReturnExclusion','forced':'EightBulkForcedPrefixInletMismatch'}
  for key,name in targets.items():
   relative=pathlib.Path('P196/NeutralNineCap')/name
   for extension in ['.lean','.olean']:
    source=BASE/key/'overlay'/relative.with_suffix(extension)
    if source.is_file():copy(source,pathlib.Path('new-module')/key/relative.with_suffix(extension))
 # Read no restored JSON while collecting: a partial metadata write is evidence.
 if ACCEPTED.is_dir():
  for source in sorted(ACCEPTED.rglob('*')):
   if source.suffix=='.zip' or '__pycache__' in source.parts:continue
   if source.is_file():copy(source,pathlib.Path('prior-accepted')/source.relative_to(ACCEPTED))
'''
assert s.count(old)==1
p.write_text(s.replace(old,new))
print(json.dumps({'old_collector_sha256':hashlib.sha256((h/'collect.py').read_bytes()).hexdigest(),'new_collector_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'history':str(h)}))

