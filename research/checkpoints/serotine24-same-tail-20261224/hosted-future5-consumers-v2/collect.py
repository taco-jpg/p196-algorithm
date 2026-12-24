#!/usr/bin/env python3
"""Always collect actual evidence; never import a gate or execute proof code."""
import argparse,hashlib,json,os,pathlib
ROOT=pathlib.Path('/workspace/scratch/ee28969dc423')
BASE=ROOT/'evidence/future5_controls_v2'
ACCEPTED=ROOT/'evidence/depth2_run_51668827495'
def need(ok,message):
 if not ok:raise RuntimeError(message)
def digest(b):return hashlib.sha256(b).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('--packet',type=pathlib.Path,required=True);p.add_argument('--destination',type=pathlib.Path,required=True);a=p.parse_args()
 dest=a.destination.resolve();temporary=pathlib.Path(os.environ.get('RUNNER_TEMP','/tmp')).resolve()
 need(dest.is_relative_to(temporary) and not dest.is_relative_to(ROOT),'Unsafe artifact destination')
 dest.mkdir(parents=True,exist_ok=False);entries=[];originals=set()
 def copy(source,relative):
  source=pathlib.Path(source);relative=pathlib.Path(relative)
  if str(source) in originals:return
  need(source.is_file() and not source.is_symlink(),'Nonregular evidence input')
  need(not relative.is_absolute() and '..' not in relative.parts,'Unsafe evidence snapshot path')
  if relative.suffix=='.lean':relative=relative.with_suffix('.lean.txt')
  out=dest/relative;out.parent.mkdir(parents=True,exist_ok=True);data=source.read_bytes()
  with out.open('xb') as f:f.write(data)
  entries.append({'original':str(source),'snapshot':str(relative),'sha256':digest(data),'bytes':len(data)});originals.add(str(source))
 if BASE.is_dir():
  for source in sorted(BASE.rglob('*')):
   rel=source.relative_to(BASE)
   if 'overlay' in rel.parts or '__pycache__' in rel.parts or source.name.endswith('.lock'):continue
   if source.is_file():copy(source,pathlib.Path('controls')/rel)
  targets={'physical':'EightBulkWidthTwoPhysicalReturnExclusion','forced':'EightBulkForcedPrefixInletMismatch'}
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
 packet=a.packet.resolve()
 for source in sorted(packet.rglob('*')):
  if source.is_file() and '__pycache__' not in source.parts:copy(source,pathlib.Path('hosted-packet')/source.relative_to(packet))
 logs=temporary/'p196-r24-future5-hosted-logs'
 if logs.is_dir():
  for source in sorted(logs.glob('*.log')):copy(source,pathlib.Path('supervisor-logs')/source.name)
 manifest={'schema':'p196-future5-actual-artifact-v2','github_sha':os.environ.get('GITHUB_SHA'),
  'github_run_id':os.environ.get('GITHUB_RUN_ID'),'github_run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),
  'claim':'ACTUAL_EVIDENCE_ONLY; inspect actual receipts; all failures remain preserved',
  'runtime_included':False,'old113_import_library_included':False,'files':entries}
 with (dest/'artifact_manifest.json').open('x') as f:json.dump(manifest,f,indent=2,sort_keys=True);f.write('\n')
 print(json.dumps({'status':'COLLECTED_ACTUAL_EVIDENCE','files':len(entries),'destination':str(dest)}),flush=True)
if __name__=='__main__':main()

