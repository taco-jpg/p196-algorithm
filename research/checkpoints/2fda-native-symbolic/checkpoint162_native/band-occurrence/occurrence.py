#!/usr/bin/env python3
"""Bounded occurrence diagnostic for the new band and its fourteen exact escapes."""
from pathlib import Path
import hashlib,json,time
ROOT=Path(__file__).resolve().parent
ESCAPES={
(10,4,6,8),(10,4,6,17),(10,4,15,8),
(10,13,6,8),(10,13,6,17),(10,13,15,8),(10,13,15,17),
(10,4,7,7),(10,4,16,7),(10,4,16,16),
(10,13,7,7),(10,13,7,16),(10,13,16,7),(10,13,16,16)}
BAND={(1,5,10,14),(1,5,11,14)}
def advance(digits):
 output=[];carry=0
 for i in range(len(digits)):
  total=ord(digits[-1-i])+ord(digits[i])-96+carry
  output.append(chr(48+total%10));carry=total//10
 if carry:output.append(chr(48+carry))
 return "".join(reversed(output))
def main():
 start=time.monotonic();digits="196";hits=[];checked=0
 report={"schema":"p196.native162.new-band-bounded-actual-occurrence-data.v1",
 "status":"RUNNING","source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 "seed":196,"range_inclusive":[0,20000],"minimum_width":5,
 "band":sorted(map(list,BAND)),"escapes":sorted(map(list,ESCAPES)),
 "qualification":"DATA only. A missing hit is not a theorem or an all-time exclusion. Any positive hit requires separate exact Lean certification before mathematical admission.",
 "native_proof_invocations":0,"hits":hits}
 def save():
  report.update(last_checked_t=checked,width=len(digits),elapsed_seconds=time.monotonic()-start)
  tmp=ROOT/"occurrence.json.tmp";tmp.write_text(json.dumps(report,indent=2)+"\n");tmp.replace(ROOT/"occurrence.json")
 for t in range(20001):
  checked=t
  if len(digits)>=5:
   prefix=tuple(ord(digits[i])+ord(digits[-1-i])-96 for i in range(4))
   if prefix in ESCAPES or prefix in BAND:
    hits.append({"t":t,"width":len(digits),"prefix":list(prefix),"kind":"band" if prefix in BAND else "escape","decimal_value":digits})
  if t%250==0:save()
  if t<20000:digits=advance(digits)
 report["status"]="COMPLETED_BOUNDED_DATA_ONLY";save()
 print(json.dumps({"status":report["status"],"checked_states":20001,"terminal_width":len(digits),"hits":[{k:v for k,v in h.items() if k!="decimal_value"} for h in hits],"elapsed_seconds":report["elapsed_seconds"]}),flush=True)
if __name__=="__main__":main()
