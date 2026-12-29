from pathlib import Path
import fcntl,json,subprocess,sys
root=Path("/dev/shm/p196_2fda_native149/recovered160-root-forward-diagnostic")
with open("/dev/shm/p196_2fda_native149/native-heavy.lock","a") as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 first=subprocess.run([sys.executable,str(root/"driver.py"),"1"])
 if first.returncode:sys.exit(first.returncode)
 result=json.loads((root/"attempt001/result.json").read_text())
 if result["status"]!="STRICT_PASS_REPLAY_PENDING":sys.exit(1)
 second=subprocess.run([sys.executable,str(root/"driver.py"),"1","--finish"])
 sys.exit(second.returncode)

