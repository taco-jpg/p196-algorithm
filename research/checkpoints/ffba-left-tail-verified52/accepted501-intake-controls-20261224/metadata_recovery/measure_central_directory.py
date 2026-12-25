#!/usr/bin/env python3
"""Measure one exact original archive's central directory; never open a ZIP member."""
from pathlib import Path,PurePosixPath
import argparse,hashlib,json,stat,zipfile
def require(v,m):
 if not v:raise ValueError(m)
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def safe(n):
 p=PurePosixPath(n)
 require(n and not n.startswith('/') and '\\' not in n
  and not any(x in ('','.','..') for x in n.rstrip('/').split('/'))
  and p.as_posix()==n.rstrip('/'),'Unsafe ZIP name: '+n)
def main():
 a=argparse.ArgumentParser(description=__doc__);a.add_argument('--artifact',required=True);a.add_argument('--output',required=True);args=a.parse_args()
 P=Path(__file__).resolve().parent;Z=Path(args.artifact);O=Path(args.output)
 require(not O.exists(),'Preserve prior measurement before any successor')
 S=P/'complete_read_schedule.expected.json';require(sha(S)=='c06c2fcbe98b2c747314dc121fe0841e09763a3b7a68d0626cfc51d5a14de90f','Read schedule changed')
 s=json.loads(S.read_bytes());require(s['scheduled_reads']==7746 and s['unique_member_names']==7720,'Fixed complete schedule differs')
 artifact_sha=sha(Z)
 require(Z.stat().st_size==541178142 and artifact_sha=='ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a','Original35 artifact differs')
 require(len(s['read_schedule'])==7746,'Read multiplicity differs')
 with zipfile.ZipFile(Z) as archive:
  infos=archive.infolist();require(0<len(infos)<=20000,'Member count limit')
  names=[i.filename for i in infos];require(len(names)==len(set(names)),'Duplicate ZIP names')
  expanded=0
  for i in infos:
   safe(i.filename);require(not i.flag_bits&1,'Encrypted member');require(not stat.S_ISLNK(i.external_attr>>16),'ZIP symlink');expanded+=i.file_size
  require(expanded<=3*1024**3,'Expanded archive bound')
  files={i.filename:i for i in infos if not i.is_dir()}
  expected_prior=set(s['expected_prior_history']);expected_current=set(s['expected_current_metadata'])
  require(len(expected_prior)==5995 and len(expected_current)==1725,'Expected partition differs')
  require({n for n in files if n.startswith('prior_')}==expected_prior,'Actual complete prior partition differs')
  for prefix in ['published_sources/','published_controls/','published_intake/','new_target_gate/']:
   actual={n for n in files if n.startswith(prefix) and (prefix=='new_target_gate/' or (not n.endswith('.pyc') and '__pycache__' not in PurePosixPath(n).parts))}
   require(actual=={n for n in expected_current if n.startswith(prefix)},'Actual complete selected partition differs: '+prefix)
  resolved=[];unknown={};total=0;unique={}
  for row in s['read_schedule']:
   n=row['path'];safe(n);require(n in files,'Missing scheduled member: '+n)
   require(not n.endswith(('.olean','.ilean','.pyc')) and '__pycache__' not in PurePosixPath(n).parts,'Object/cache member in schedule')
   i=files[n];require(i.file_size<=16*1024**2,'Per-member limit: '+n)
   if row['bytes'] is not None:require(i.file_size==row['bytes'],'Known size differs: '+n)
   else:unknown[n]=i.file_size
   total+=i.file_size
   r={**row,'expected_bytes':row['bytes'],'bytes':i.file_size,'compressed_bytes':i.compress_size,'crc32':i.CRC,'compression':i.compress_type}
   resolved.append(r);unique[n]=i.file_size
  require(len(unique)==7720 and set(unique)==expected_prior|expected_current,'Complete selectors differ')
  require(set(unknown)==set(s['unknown_size_member_names']) and len(unknown)==46,'Unresolved member set differs')
  require(total<=192*1024**2,'Complete aggregate read schedule exceeds192MiB')
  report={'schema':'p196-original35-central-directory-read-budget-measurement/v1','status':'PASS_ACTUAL_COMPLETE_SCHEDULE_AWAIT_ROOT_EXECUTION_ADOPTION',
   'artifact':{'path':str(Z),'id':17855232578,'bytes':541178142,'sha256':artifact_sha},
   'schedule_sha256':sha(S),'zip_members':len(infos),'zip_file_members':len(files),'expanded_archive_bytes':expanded,
   'scheduled_reads':len(resolved),'unique_scheduled_members':len(unique),'known_schedule_bytes':s['known_schedule_bytes'],
   'previously_unknown_unique_sizes_resolved':unknown,'remaining_unknown_sizes':0,'actual_scheduled_bytes':total,
   'aggregate_budget_bytes':192*1024**2,'remaining_budget_bytes':192*1024**2-total,
   'per_member_limit_bytes':16*1024**2,'maximum_selected_member_bytes':max(unique.values()),
   'all_prior_members_selected':True,'all_current_publication_and_gate_members_selected':True,
   'read_multiplicity_preserved':True,'safe_unique_paths':True,'encrypted_members':0,'symlinks':0,
   'metadata_member_reads':0,'object_member_reads':0,'crc_member_checks_performed':False,
   'crc_fields_retained_for_all_scheduled_members':True,'reader_executed':False,
   'compiler_calls':0,'checker_calls':0,'intake_calls':0,'remote_calls':0,'records':resolved}
  O.parent.mkdir(parents=True,exist_ok=True);O.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
  print(json.dumps({k:v for k,v in report.items() if k not in ['records','previously_unknown_unique_sizes_resolved']}))
if __name__=='__main__':main()
