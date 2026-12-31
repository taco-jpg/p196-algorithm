"""Verify a complete official RAM import library; execute no compiler or checker."""
from pathlib import Path
import hashlib,json,os,stat
def verify_runtime_location(C,W,R,exact,need):
 a=C['runtime_library_relocation']
 need(a['kind']=='OFFICIAL1471_OLEAN_RAM_IMPORT_PATH_ONLY','bounded runtime location change')
 need(a['new_limit_or_axiom_policy'] is False and a['compiler_checker_paths_changed'] is False,'unchanged runtime executables and gate policy')
 b=(W/a['report']['relative_path']).read_bytes();exact(b,a['report']);q=json.loads(b)
 b=(W/a['official_manifest']['relative_path']).read_bytes();exact(b,a['official_manifest']);m=json.loads(b)
 need(a['official_manifest']['git_blob']=='d392341c9f9b15cef158bac0b339345a934ddbd8','exact official runtime inventory')
 need(q['official_manifest']['git_blob']==a['official_manifest']['git_blob'],'RAM restoration original manifest join')
 need(q['status']=='EXACT_OFFICIAL1471_OLEAN_RAM_COPY' and q['file_count']==1471 and q['total_bytes']==1061238608,'complete official runtime object copy')
 need(q['native_actions']==q['accepted_provider_replays']==0 and q['compiler_checker_paths_and_bytes_unchanged'] and q['source_audit_provider_bytes_unchanged'],'restoration only, no proof or source change')
 need(q['limits_unchanged']==C['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'same four-gate resource limits')
 D=Path(a['root']);L=D/'lib/lean'
 need(str(D)==q['ram_root']=='/dev/shm/p196-root131-official-lean-library-5c8c105226cc','one exact private RAM library')
 need(str(L)==a['library_entry']==q['lean_path_entry'] and a['lean_path']==os.pathsep.join([str(R/'lib'),str(L)]),'exact project-first official-runtime-second path')
 need(D.is_dir() and not D.is_symlink() and stat.S_IMODE(D.stat().st_mode)==0o700 and D.stat().st_uid==os.getuid(),'owned mode0700 real runtime directory')
 need(any(x.split()[4]=='/dev/shm' and x.split(' - ')[1].split()[0]=='tmpfs' for x in Path('/proc/self/mountinfo').read_text().splitlines()),'actual tmpfs runtime location')
 original={p['path']:p for p in m['files'] if p['type']=='file' and p['path'].endswith('.olean')}
 rows={p['relative_path']:p for p in q['files']}
 need(len(original)==len(rows)==len(q['files'])==1471 and set(rows)==set(original),'all and only1471 original runtime objects')
 actual=[]
 for p in D.rglob('*'):
  need(not p.is_symlink(),'no runtime descendant symlink')
  if p.is_file():actual.append(str(p.relative_to(D)))
 need(set(actual)==set(original) and len(actual)==1471,'no added or omitted RAM runtime file')
 for name,p in rows.items():
  o=original[name];rel=Path(name)
  need(not rel.is_absolute() and '..' not in rel.parts and name.startswith('lib/lean/') and 'P196' not in rel.parts,'official runtime namespace only')
  need(p['bytes']==o['bytes'] and p['sha256']==o['sha256'] and p['whole_copy_readback'] is True,'original exact runtime pin '+name)
  path=D/rel;need(str(path)==p['ram_path'],'exact runtime path '+name)
  exact(path.read_bytes(),p)
 need(a['source_provider_scope_unchanged'] is True and C['accepted_proof_replays']==0,'no new project provider or accepted proof action')
