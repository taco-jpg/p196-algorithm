from pathlib import Path
import os,stat,json
def verify_ram_stage(C,W,R,need):
 need(R==Path('/dev/shm/p196-5c8c-root107-621-ram-v3') and R==Path(C['ram_stage']),'explicit owned RAM stage')
 need(R.is_dir() and not R.is_symlink() and stat.S_IMODE(R.stat().st_mode)==0o700 and R.stat().st_uid==os.getuid(),'private real RAM directory')
 need(any(line.split()[4]=='/dev/shm' and line.split(' - ')[1].split()[0]=='tmpfs' for line in Path('/proc/self/mountinfo').read_text().splitlines()),'stage uses actual tmpfs')
 need(C['persistent_evidence_root']==str(W/'stage'),'persistent native evidence root')
 o=json.loads((W/C['host_interruption']['observation']['relative_path']).read_bytes())
 need(o['status']=='ABANDONED_AFTER_HOST_LOSS_WITHOUT_RESULT' and o['completed_actions']==0 and o['target_object_exists'] is False and o['accepted_registry_exists'] is False,'original unknown outcome preserved without mathematical inference')
