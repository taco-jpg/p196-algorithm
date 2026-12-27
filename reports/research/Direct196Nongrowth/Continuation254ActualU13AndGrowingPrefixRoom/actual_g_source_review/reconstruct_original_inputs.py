#!/usr/bin/env python3
"""Recover the exact pre-repair reviewer inputs from the complete successor envelope."""
from pathlib import Path
import argparse,base64,hashlib,json,zlib
def js(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
p=argparse.ArgumentParser();p.add_argument('inputs');p.add_argument('output');a=p.parse_args()
e=json.loads(Path(a.inputs).read_text());raw=zlib.decompress(base64.b64decode(e['data']));assert pin(raw)==e['uncompressed'];d=json.loads(raw)
d['files']['CurrentSourcePacket.json']=d['files']['OriginalSourcePacket.json'];d['current_packet']=d['original_packet']
b=js(d).encode();c=zlib.compress(b,9);out=js(dict(schema='p196-lossless-zlib-utf8-input-envelope-v1',uncompressed=pin(b),compressed=pin(c),data=base64.b64encode(c).decode()))
assert pin(out)['git_blob']=='2f51c7965240a95a3027f80f5ba6a05bbfd9bdf8'
Path(a.output).write_text(out);print(js(pin(out)))
