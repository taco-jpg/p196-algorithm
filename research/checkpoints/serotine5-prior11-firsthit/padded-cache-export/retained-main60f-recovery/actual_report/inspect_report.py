#!/usr/bin/env python3
"""One data-only materialization and narrow eleven-module report inspection."""
from pathlib import Path,PurePosixPath
import hashlib,json,stat,urllib.request,zipfile
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'report-inspection'
assert not OUT.exists(),'Original report inspection already exists; reuse it'
OUT.mkdir()
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def save(p,d):p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
private=json.loads((ROOT/'private_download.json').read_text())
assert private['artifact_id']==17807307092
artifacts=json.loads((ROOT/'artifacts_metadata.json').read_text())['artifacts']
artifact=next(a for a in artifacts if a['id']==17807307092)
assert artifact['size_in_bytes']==306513 and artifact['digest']=='sha256:7df8c1ba743f2041801ca3405a9a02e3ef60781efceb952d629dc09392bc6a65'
archive_path=OUT/'original-report-51680675507.zip';partial=archive_path.with_suffix('.zip.partial')
h=hashlib.sha256();count=0
try:
 with urllib.request.urlopen(private['file_uri']['download_url'],timeout=60) as src,partial.open('xb') as dst:
  for block in iter(lambda:src.read(1<<20),b''):
   count+=len(block);assert count<=306513;h.update(block);dst.write(block)
 assert count==306513 and h.hexdigest()=='7df8c1ba743f2041801ca3405a9a02e3ef60781efceb952d629dc09392bc6a65'
 partial.replace(archive_path)
except Exception as error:
 save(OUT/'materialization_error.json',{'error_type':type(error).__name__,'bytes_retained':count,'private_uri_omitted':True})
 raise SystemExit(2)
members={};report=None
with zipfile.ZipFile(archive_path) as z:
 infos=z.infolist();assert len(infos)<=8 and sum(i.file_size for i in infos)<32<<20
 names=set()
 for i in infos:
  p=PurePosixPath(i.filename)
  assert p.parts and not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename and p.as_posix()==i.filename
  assert i.filename not in names;names.add(i.filename)
  assert not i.is_dir() and stat.S_IFMT(i.external_attr>>16) in (0,stat.S_IFREG) and not i.flag_bits&1
  raw=z.read(i);dest=OUT/'original'/p;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
  members[i.filename]={'bytes':len(raw),'sha256':sha(raw),'computed_git_blob':blob(raw),'local_path':str(dest)}
  if i.filename.endswith('.json'):
   value=json.loads(raw)
   if value.get('source_commit')=='60f846f71b8d872c2ae59fbd8968ee9ae3860442':assert report is None;report=value;report_name=i.filename
assert report is not None
original=json.loads((ROOT.parent/'packet/research/ci/serotine5_rank_certificate/padded_cache_export/inputs.json').read_text())
phase=report['phases']['kernel_replay'];keys=phase.get('accepted_module_keys',{})
comparison={}
for module,pin in original['modules'].items():
 actual_source=report.get('source_modules_sha256',{}).get(module);actual_key=keys.get(module)
 comparison[module]={'original_source_sha256':pin['source_sha256'],'reported_source_sha256':actual_source,
  'source_matches_original':actual_source==pin['source_sha256'],'original_accepted_key':pin['accepted_key'],
  'reported_accepted_key':actual_key,'accepted_key_matches_original':actual_key==pin['accepted_key']}
workflow=(ROOT/'verify_workflow.yml.txt').read_bytes()
lines=(ROOT/'verify_job.log').read_text().splitlines()
cache_lines=[line for line in lines if any(t in line for t in ['Cache restored from key:','Cache saved with key:','Cache restored successfully','Cache not found for input keys:'])]
receipt={'schema':'p196-retained-main-report-inspection-v1','status':'ORIGINAL_REPORT_INSPECTED_DATA_ONLY',
 'workflow_run':51680675507,'source_commit':report['source_commit'],'artifact_id':artifact['id'],
 'original_zip':{'path':str(archive_path),'bytes':count,'sha256':h.hexdigest(),'computed_git_blob':blob(archive_path.read_bytes())},
 'members':members,'report_member':report_name,'report_status':report.get('status'),'report_errors':report.get('errors'),
 'phase_statuses':{k:v.get('status') for k,v in report['phases'].items()},
 'kernel_summary':{k:phase.get(k) for k in ['module_count','unchanged_count','requested_count','incomplete_count']},
 'original_eleven_modules':comparison,'all_eleven_sources_match':all(x['source_matches_original'] for x in comparison.values()),
 'all_eleven_keys_match':all(x['accepted_key_matches_original'] for x in comparison.values()),
 'cache_log_lines':cache_lines,
 'original_workflow_bytes':{'bytes':len(workflow),'sha256':sha(workflow),'computed_git_blob':blob(workflow),'ends_with_lf':workflow.endswith(b'\n')},
 'root_owned_github_downloads':1,'local_materializations':1,'narrow_report_inspections':1,
 'native_proof_calls':0,'prior_intake_repeats':0,'rejection_fixture_repeats':0,'private_uri_excluded':True,
 'actual_cache_objects_or_ledger_materialized':False,'new_mathematical_credit':False}
save(OUT/'inspection_receipt.json',receipt)
print(json.dumps({k:receipt[k] for k in ['report_status','report_errors','phase_statuses','kernel_summary','all_eleven_sources_match','all_eleven_keys_match','cache_log_lines','original_workflow_bytes']},sort_keys=True))
