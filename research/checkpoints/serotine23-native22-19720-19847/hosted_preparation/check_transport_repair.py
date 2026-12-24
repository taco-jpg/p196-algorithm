#!/usr/bin/env python3
"""Synthetic network-free checks of deadline/promotion/failure behavior."""
import hashlib,io,json,signal,tempfile,time
from common import *
from bounded_transport import bounded_download

class Stream:
 def __init__(self,payload,timeout_after=None,stall=False,length=None):
  self.stream=io.BytesIO(payload);self.calls=[];self.timeout_after=timeout_after;self.stall=stall
  self.headers={} if length is None else {'Content-Length':str(length)}
 def __enter__(self):return self
 def __exit__(self,*args):return False
 def read1(self,n):
  self.calls.append(n)
  if self.stall:time.sleep(0.03)
  if self.timeout_after is not None and len(self.calls)>self.timeout_after:raise TimeoutError('synthetic socket timeout')
  return self.stream.read(min(n,4096))
 def read(self,n):raise AssertionError('read1 must be preferred')

class Fallback:
 def __init__(self,payload):self.stream=io.BytesIO(payload);self.calls=[];self.headers={}
 def __enter__(self):return self
 def __exit__(self,*args):return False
 def read(self,n):self.calls.append(n);return self.stream.read(n)


def main():
 data=b'exact-public-artifact-bytes\n'*5000
 pin={'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
 report=[]
 with tempfile.TemporaryDirectory(prefix='p196-root23-transport-check-') as tmp:
  base=Path(tmp)
  def run(name,streams,expect_success,deadline_offset=2):
   folder=base/name;folder.mkdir();final=folder/'final.zip';opened=[]
   def requester(url,**kwargs):
    assert kwargs['timeout']<=30 and kwargs['deadline']>time.monotonic()
    index=len(opened);assert index<len(streams);opened.append(streams[index]);return streams[index]
   try:
    bounded_download('https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17786433755/zip',final,pin,requester,folder/'evidence',time.monotonic()+deadline_offset)
   except RuntimeError:
    assert not expect_success
   else:assert expect_success
   summary=read_json(folder/'evidence/download.json')
   assert final.exists()==expect_success
   if expect_success:assert final.read_bytes()==data and summary['promoted'] is True
   else:assert summary['promoted'] is False and summary['status'].startswith('FAILED_')
   for row in summary['attempts']:
    receipt=read_json(row['receipt_path'])
    if receipt['status']=='FAILED':
     partial=Path(row['partial_path']);assert partial.exists()
     assert receipt['actual_partial_bytes']==partial.stat().st_size and receipt['actual_partial_sha256']==sha(partial)
   report.append({'case':name,'status':'PASS_SYNTHETIC','attempts':len(opened),'outcome':summary['status']})
   return folder,opened,summary
  _,opened,_=run('read1_success',[Stream(data,length=len(data))],True)
  assert all(n==64*1024 for n in opened[0].calls)
  folder,_,_=run('partial_timeout_then_success',[Stream(data,timeout_after=1),Stream(data)],True)
  assert (folder/'evidence/attempt_01.partial').stat().st_size==4096
  assert read_json(folder/'evidence/attempt_01.json')['failure']['exception_type']=='TimeoutError'
  _,opened,_=run('wrong_hash_rejected',[Stream(b'x'*len(data)) for _ in range(3)],False);assert len(opened)==3
  _,opened,_=run('wrong_declared_size_rejected',[Stream(data,length=len(data)+1) for _ in range(3)],False);assert len(opened)==3
  _,opened,_=run('already_expired_deadline',[],False,deadline_offset=-1);assert not opened
  start=time.monotonic();_,opened,_=run('stalled_read_hard_deadline',[Stream(data,stall=True)],False,deadline_offset=0.005)
  assert time.monotonic()-start<0.5 and len(opened)==1
  _,opened,_=run('small_read_fallback',[Fallback(data)],True);assert all(n==16*1024 for n in opened[0].calls)
 assert signal.getitimer(signal.ITIMER_REAL)[0]==0
 save(CONTROL/'transport_repair_check.json',{'schema':'p196-root23-transport-repair-check-v1','status':'PASS_SYNTHETIC_TRANSPORT_ONLY','cases':report,'network_requests':0,'native_process_invocations':0,'accepted_Lean_results':0,'large_artifacts_downloaded':0})
 print(json.dumps({'status':'PASS_SYNTHETIC_TRANSPORT_ONLY','cases':len(report),'network_requests':0,'native_process_invocations':0}))
if __name__=='__main__':main()
