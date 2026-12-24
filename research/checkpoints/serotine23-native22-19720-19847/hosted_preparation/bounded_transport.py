"""Finite artifact transfers with durable evidence; no proof/runtime execution."""
from contextlib import contextmanager
import hashlib,os,signal,time
from common import Path,checked,save,sha
MAX_ATTEMPTS=3
CHUNK_BYTES=64*1024
FALLBACK_CHUNK_BYTES=16*1024
SOCKET_TIMEOUT_SECONDS=30
ARTIFACT_TOTAL_SECONDS=1200
RESTORATION_TOTAL_SECONDS=2250
class DeadlineExpired(TimeoutError):pass
class SizeMismatch(ValueError):pass
class HashMismatch(ValueError):pass

@contextmanager
def deadline_guard(deadline):
 started=time.monotonic();remaining=deadline-started
 if remaining<=0:raise DeadlineExpired('Finite wall deadline exhausted')
 old_handler=signal.getsignal(signal.SIGALRM)
 old_remaining,old_interval=signal.getitimer(signal.ITIMER_REAL)
 def expired(_signum,_frame):raise DeadlineExpired('Finite wall deadline exhausted')
 signal.signal(signal.SIGALRM,expired)
 signal.setitimer(signal.ITIMER_REAL,min(remaining,old_remaining) if old_remaining>0 else remaining)
 try:yield
 finally:
  signal.setitimer(signal.ITIMER_REAL,0);signal.signal(signal.SIGALRM,old_handler)
  if old_remaining>0:
   leftover=old_remaining-(time.monotonic()-started)
   if leftover>0:signal.setitimer(signal.ITIMER_REAL,leftover,old_interval)

def failure_identity(error):
 result={'exception_type':type(error).__name__}
 for attr in ['code','errno']:
  value=getattr(error,attr,None)
  if isinstance(value,int):result[attr]=value
 if getattr(error,'reason',None) is not None:result['reason_type']=type(error.reason).__name__
 return result # No signed URLs, header values, or token data.

def bounded_download(url,path,pin,requester,evidence,deadline):
 path=Path(path);evidence=Path(evidence);evidence.mkdir(parents=True,exist_ok=True)
 assert not path.exists(),'Final archive pathname must be absent'
 expected_bytes=pin['bytes'];expected_sha=pin['sha256'];started=time.monotonic();attempts=[];expired=False
 summary={'schema':'p196-root23-artifact-transfer-v1','status':'STARTED','source_api_url':url,'final_path':str(path),'expected_bytes':expected_bytes,'expected_sha256':expected_sha,'maximum_attempts':MAX_ATTEMPTS,'chunk_bytes':CHUNK_BYTES,'fallback_chunk_bytes':FALLBACK_CHUNK_BYTES,'socket_timeout_seconds':SOCKET_TIMEOUT_SECONDS,'shared_budget_remaining_at_start_seconds':max(0,deadline-started),'started_at_unix':time.time(),'attempts':attempts,'promoted':False}
 summary_path=evidence/'download.json';save(summary_path,summary)
 for attempt in range(1,MAX_ATTEMPTS+1):
  if time.monotonic()>=deadline:
   expired=True;break
  partial=evidence/('attempt_'+str(attempt).zfill(2)+'.partial');receipt=partial.with_suffix('.json')
  assert not partial.exists() and not receipt.exists(),'Preserve prior attempts'
  state={'attempt':attempt,'status':'STARTED','partial_path':str(partial),'bytes_written':0,'started_at_unix':time.time(),'expected_bytes':expected_bytes,'expected_sha256':expected_sha}
  attempts.append({'attempt':attempt,'receipt_path':str(receipt),'partial_path':str(partial)})
  save(receipt,state);save(summary_path,summary)
  digest=hashlib.sha256();count=0;reads=0;last_time=time.monotonic();last_bytes=0
  try:
   with deadline_guard(deadline):
    with partial.open('xb') as output:
     with requester(url,timeout=min(SOCKET_TIMEOUT_SECONDS,max(0.001,deadline-time.monotonic())),deadline=deadline) as response:
      declared=response.headers.get('Content-Length') if hasattr(response,'headers') else None
      if declared is not None:
       state['declared_content_length']=int(declared)
       if int(declared)!=expected_bytes:raise SizeMismatch('Declared size differs')
      reader=getattr(response,'read1',None);chunk_size=CHUNK_BYTES
      if callable(reader):state['reader']='read1'
      else:reader=response.read;chunk_size=FALLBACK_CHUNK_BYTES;state['reader']='bounded_read_fallback'
      state['status']='DOWNLOADING';save(receipt,state)
      while True:
       if time.monotonic()>=deadline:raise DeadlineExpired('Artifact deadline exhausted')
       chunk=reader(chunk_size);reads+=1
       if not chunk:break
       output.write(chunk);digest.update(chunk);count+=len(chunk)
       if count>expected_bytes:raise SizeMismatch('Artifact exceeded exact size')
       now=time.monotonic()
       if now-last_time>=5 or count-last_bytes>=8*1024*1024:
        output.flush();os.fsync(output.fileno())
        state.update(bytes_written=count,read_calls=reads,partial_sha256=digest.hexdigest(),progress_at_unix=time.time())
        save(receipt,state);last_time=now;last_bytes=count
      output.flush();os.fsync(output.fileno())
    if count!=expected_bytes:raise SizeMismatch('Artifact ended before exact size')
    if digest.hexdigest()!=expected_sha:raise HashMismatch('Artifact differs from original hash')
    checked({'path':str(partial),'bytes':expected_bytes,'sha256':expected_sha})
    assert not path.exists(),'Refuse to replace existing final archive'
    os.replace(partial,path)
   checked({'path':str(path),'bytes':expected_bytes,'sha256':expected_sha})
   state.update(status='PASSED_SIZE_AND_SHA256',bytes_written=count,read_calls=reads,sha256=expected_sha,finished_at_unix=time.time(),promoted_to=str(path));save(receipt,state)
   summary.update(status='PASSED_SIZE_AND_SHA256',promoted=True,successful_attempt=attempt,actual_bytes=expected_bytes,actual_sha256=expected_sha,seconds=time.monotonic()-started,finished_at_unix=time.time())
   save(summary_path,summary);return path
  except BaseException as error:
   state.update(status='FAILED',failure=failure_identity(error),bytes_written=count,read_calls=reads,finished_at_unix=time.time())
   if partial.exists():state.update(actual_partial_bytes=partial.stat().st_size,actual_partial_sha256=sha(partial))
   state['final_path_exists']=path.exists();save(receipt,state)
   summary.update(last_failure=state['failure'],seconds=time.monotonic()-started);save(summary_path,summary)
   if isinstance(error,(KeyboardInterrupt,SystemExit)):
    summary.update(status='INTERRUPTED',finished_at_unix=time.time());save(summary_path,summary);raise
   if isinstance(error,DeadlineExpired) or time.monotonic()>=deadline:
    expired=True;break
 summary.update(status='FAILED_DEADLINE' if expired or time.monotonic()>=deadline else 'FAILED_FINITE_ATTEMPTS',finished_at_unix=time.time(),seconds=time.monotonic()-started)
 save(summary_path,summary)
 raise RuntimeError('Bounded artifact transfer failed; durable receipt: '+str(summary_path))
