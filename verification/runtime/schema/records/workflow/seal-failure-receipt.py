import hashlib, json, os, resource, signal, stat
from pathlib import Path
def stop(_s, _f): raise TimeoutError("FAILURE_RECEIPT_DEADLINE")
for which, cap in ((resource.RLIMIT_CPU,30),(resource.RLIMIT_AS,268435456),(resource.RLIMIT_FSIZE,16384),(resource.RLIMIT_CORE,0)):
    resource.setrlimit(which,(cap,cap))
signal.signal(signal.SIGALRM,stop); signal.setitimer(signal.ITIMER_REAL,30)
temp=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
dest=temp/"p196-hosted-outercatalog-seal-failure"
dest.mkdir(mode=0o700,exist_ok=False)
native=os.environ["P196_NATIVE_OUTCOME"]; seal=os.environ["P196_SEAL_OUTCOME"]
assert native in ("success","failure","cancelled") and seal in ("failure","cancelled","skipped")
receipt={"schema":"p196.hosted.outercatalog.v1.seal-failure","status":"FAILED_OUTPUT_SEAL_NO_COMPLETE_CUSTODY",
         "native_step_outcome":native,"seal_step_outcome":seal,"complete_output_publication":False,
         "output_root_trimmed":False,"bootstrap_identity":None,"bootstrap_read_failure":None,
         "exact_seal_error_retained_in_job_log":True,"native_acceptance":None}
path=temp/"p196-hosted-outercatalog-bundle"/"bootstrap.json"
try:
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC)
    try:
        before=os.fstat(fd)
        assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_uid==os.getuid() and 0<before.st_size<=131072
        parts=[]; count=0
        while True:
            block=os.read(fd,min(65536,131073-count))
            if not block: break
            count+=len(block)
            assert count<=131072
            parts.append(block)
        after=os.fstat(fd)
        assert count==before.st_size and (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==(after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns)
        raw=b"".join(parts)
        receipt["bootstrap_identity"]={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    finally: os.close(fd)
except TimeoutError:
    raise
except Exception as exc:
    receipt["bootstrap_read_failure"]=type(exc).__name__ if type(exc).__name__ in ("AssertionError","OSError","FileNotFoundError","PermissionError","TimeoutError") else "BOUNDED_BOOTSTRAP_READ_FAILURE"
raw=(json.dumps(receipt,sort_keys=True,separators=(",",":"),ensure_ascii=True)+"\n").encode("ascii")
assert len(raw)<=16384
fd=os.open(dest/"FAILURE.json",os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_CLOEXEC,0o600)
try:
    offset=0
    while offset<len(raw):
        written=os.write(fd,raw[offset:])
        assert written>0
        offset+=written
    os.fsync(fd)
finally: os.close(fd)
print("P196_HOSTED_SEAL_FAILURE "+raw.decode("ascii"),end="",flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
