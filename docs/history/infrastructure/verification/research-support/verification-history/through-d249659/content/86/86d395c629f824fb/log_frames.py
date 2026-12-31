#!/usr/bin/env python3
"""Bounded exact text framing; raw Base64 requires no archive codec on the reader."""
import base64,hashlib,json
from io_exact import pin,relative
MARKER='P196_EXACT_V2 '
CHUNK=12000
MAX_RAW=18*1024*1024
MAX_ENCODED=24*1024*1024
MAX_FILES=128
def emit(scope,files,qualification):
 assert scope in ('maintenance','native-new-targets')
 assert len(files)<=MAX_FILES and len({n for n,b in files})==len(files)
 assert all(isinstance(b,bytes) for n,b in files)
 raw_total=sum(len(b) for n,b in files);assert raw_total<=MAX_RAW,'Exact log export raw-byte bound exceeded'
 prepared=[];entries=[]
 for i,(name,b) in enumerate(files):
  relative(name);encoded=base64.b64encode(b).decode('ascii')
  chunks=[encoded[j:j+CHUNK] for j in range(0,len(encoded),CHUNK)]
  entries.append(dict(id=i,path=name,raw=pin(b),encoded_bytes=len(encoded),chunks=len(chunks)))
  prepared.append(chunks)
 encoded_total=sum(x['encoded_bytes'] for x in entries)
 assert encoded_total<=MAX_ENCODED,'Exact log export encoded-byte bound exceeded'
 index=dict(schema='p196.exact-job-log-transport.v2',scope=scope,encoding='RAW_BYTES_BASE64_CONCATENATE_IN_NUMBERED_ORDER',entries=entries,raw_bytes=raw_total,encoded_bytes=encoded_total,chunk_characters=CHUNK,max_raw_bytes=MAX_RAW,max_encoded_bytes=MAX_ENCODED,qualification=qualification)
 ib=(json.dumps(index,indent=2)+'\n').encode();identity=pin(ib)
 def frame(x):print(MARKER+json.dumps(x,separators=(',',':')),flush=True)
 frame(dict(tag='BEGIN',index=identity,index_base64=base64.b64encode(ib).decode('ascii')))
 count=0
 for entry,chunks in zip(entries,prepared):
  for j,text in enumerate(chunks):
   frame(dict(tag='CHUNK',index_git=identity['git_blob'],file=entry['id'],part=j,parts=len(chunks),ascii_sha256=hashlib.sha256(text.encode('ascii')).hexdigest(),data=text));count+=1
 frame(dict(tag='END',index=identity,chunk_frames=count,files=len(entries),raw_bytes=raw_total,encoded_bytes=encoded_total))
 return dict(index=identity,files=len(entries),chunk_frames=count,raw_bytes=raw_total,encoded_bytes=encoded_total)
