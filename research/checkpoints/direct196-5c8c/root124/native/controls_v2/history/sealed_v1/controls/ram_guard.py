from pathlib import Path
import os,stat
def verify_ram_stage(C,W,R,need):
 need(R==Path('/dev/shm/p196-root121-independent-three-5c8c105226cc-prepared2') and R==Path(C['ram_stage']),'exact private three-target RAM location')
 need(R.is_dir() and not R.is_symlink() and stat.S_IMODE(R.stat().st_mode)==0o700 and R.stat().st_uid==os.getuid(),'owned real mode0700 RAM directory')
 need(any(l.split()[4]=='/dev/shm' and l.split(' - ')[1].split()[0]=='tmpfs' for l in Path('/proc/self/mountinfo').read_text().splitlines()),'actual tmpfs stage')
 need(C['persistent_evidence_root']==str(W/'stage'),'persistent native evidence root')
