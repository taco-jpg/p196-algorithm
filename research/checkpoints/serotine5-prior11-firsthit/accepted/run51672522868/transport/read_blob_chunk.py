#!/usr/bin/env python3
"""Read exact existing bytes for immutable raw Git transport."""
import base64,hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1]);chunk=131070;size=p.stat().st_size
if len(sys.argv)==2:
 sha256=hashlib.sha256();git=hashlib.sha1(b"blob "+str(size).encode()+b"\0");count=0
 with p.open("rb") as stream:
  for raw in iter(lambda:stream.read(1048576),b""):
   count+=len(raw);sha256.update(raw);git.update(raw)
 assert count==size==p.stat().st_size
 print(json.dumps({"bytes":size,"sha256":sha256.hexdigest(),"git_blob":git.hexdigest(),
                   "chunk_bytes":chunk,"chunks":(size+chunk-1)//chunk}))
else:
 index=int(sys.argv[2]);assert 0<=index<(size+chunk-1)//chunk
 with p.open("rb") as stream:stream.seek(index*chunk);raw=stream.read(chunk)
 assert len(raw)==min(chunk,size-index*chunk)
 print(json.dumps({"index":index,"bytes":len(raw),"base64":base64.b64encode(raw).decode("ascii")}))
