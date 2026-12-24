from pathlib import Path
import base64,hashlib,json,zlib
r=Path('/tmp/p196_x07_triple_zero_chain02_intake_51679531547')
h=lambda b:hashlib.sha256(b).hexdigest()
raw=(r/'INPUT_PLAN.json').read_bytes()
assert h(raw)=='c4565750751aab3443fa83536dba7a7f2e8c2cb388e6cec997002a13d0f9ae55'
p=json.loads(raw); rows=[]; out=r/'decoded'; out.mkdir()
for x in p['targets']:
 s=(r/'inputs'/(x['module']+'.lean')).read_bytes(); e=(r/'inputs'/(x['module']+'.olean.gz.b64')).read_bytes()
 assert (len(s),h(s))==(x['source_bytes'],x['source_sha256'])
 assert (len(e),h(e))==(x['base64_bytes'],x['base64_sha256'])
 g=base64.b64decode(b''.join(e.split()),validate=True)
 assert (len(g),h(g))==(x['gzip_bytes'],x['gzip_sha256']) and g[:3]==b'\x1f\x8b\x08' and g[4:8]==bytes(4)
 assert 0<x['object_bytes']<=33554432
 z=zlib.decompressobj(31); o=z.decompress(g,x['object_bytes']+1)
 assert z.eof and not z.unused_data and not z.unconsumed_tail
 assert (len(o),h(o))==(x['object_bytes'],x['object_sha256'])==(x['roundtrip_bytes'],x['roundtrip_sha256'])
 op=out/(x['module']+'.olean'); sp=out/(x['module']+'.lean')
 with op.open('xb') as f:f.write(o)
 with sp.open('xb') as f:f.write(s)
 assert h(op.read_bytes())==x['object_sha256'] and h(sp.read_bytes())==x['source_sha256']
 rows.append({'module':x['module'],'source_sha256':h(s),'source_bytes':len(s),'object_sha256':h(o),'object_bytes':len(o),'base64_sha256':h(e),'gzip_sha256':h(g),'source_binding':x['source_binding'],'encoded_binding':x['encoded_binding'],'local_source':str(sp),'local_object':str(op),'bounded_decode':True,'readback_pass':True})
v={'schema':'p196-independent-published-object-byte-intake-v1','status':'PASS','source_commit':p['source_commit'],'receipt_commit':p['receipt_commit'],'plan_sha256':h(raw),'master':p['master'],'publication_manifest':p['publication_manifest'],'targets':rows,'compiler_invocations':0,'checker_invocations':0,'graph_queries':0,'artifact_downloaded':False}
b=(json.dumps(v,indent=2)+'\n').encode()
with (r/'BYTE_INTAKE.json').open('xb') as f:f.write(b)
print(json.dumps({'path':str(r/'BYTE_INTAKE.json'),'sha256':h(b),'bytes':len(b),'objects':[[x['module'],x['object_sha256'],x['object_bytes']]for x in rows]}))
