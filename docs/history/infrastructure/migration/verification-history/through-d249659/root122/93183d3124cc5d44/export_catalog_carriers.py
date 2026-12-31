#!/usr/bin/env python3
"""Lossless bounded catalog carriers; no runtime, provider object, credential or proof read."""
from pathlib import Path
import base64,hashlib,json,os,struct
from io_exact import exact,pin,relative
E=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-maintenance'
MARKER='P196_MAINTENANCE_BULK_V1 '
CHUNK=12000;MAX_TRANSPORT=16*1024*1024;MAX_RAW=128*1024*1024
def encode(raw):
 d={bytes([i]):i for i in range(256)};next_code=258;out=bytearray(struct.pack('>H',256));w=b''
 for value in raw:
  c=bytes([value]);wc=w+c
  if wc in d:w=wc;continue
  assert w;out.extend(struct.pack('>H',d[w]))
  if next_code<65536:d[wc]=next_code;next_code+=1
  else:
   out.extend(struct.pack('>H',256));d={bytes([i]):i for i in range(256)};next_code=258
  w=c
 if w:out.extend(struct.pack('>H',d[w]))
 out.extend(struct.pack('>H',257));return bytes(out)
def decode(data,expected):
 assert len(data)%2==0
 table=[];previous=None;out=bytearray();ended=False
 for offset in range(0,len(data),2):
  code=int.from_bytes(data[offset:offset+2],'big')
  if code==256:table=[bytes([i]) for i in range(256)]+[None,None];previous=None;continue
  if code==257:assert offset+2==len(data);ended=True;break
  assert table
  if code<len(table):entry=table[code];assert entry is not None
  else:assert code==len(table) and previous is not None;entry=previous+previous[:1]
  out.extend(entry);assert len(out)<=expected
  if previous is not None and len(table)<65536:table.append(previous+entry[:1])
  previous=entry
 assert ended and len(out)==expected;return bytes(out)
assert decode(encode(b''),0)==b''
for sample in (b'ABABABA',bytes(range(256))*300,b'catalog identity\n'*30000):
 assert decode(encode(sample),len(sample))==sample
if not (E/'result.json').is_file():
 print(MARKER+json.dumps(dict(tag='UNAVAILABLE',reason='No maintenance result; no generated output is claimed')),flush=True);raise SystemExit(0)
result=json.loads((E/'result.json').read_bytes())
declared=json.loads((E/'catalog_outputs.declared.json').read_bytes())['paths']
assert len(declared)==len(set(declared))
metadata={x['path']:x for x in result['generated_catalog_outputs']}
assert set(metadata)==set(declared)
status=(E/'working_tree_status.nul').read_bytes();changed=[];records=status.split(b'\0');i=0
while i<len(records):
 row=records[i];i+=1
 if not row:continue
 assert len(row)>=4
 name=row[3:].decode('utf-8');relative(name)
 if name in metadata:changed.append(name)
 if b'R' in row[:2] or b'C' in row[:2]:i+=1
assert len(changed)==len(set(changed))
inputs=[]
for name in sorted(changed):
 q=E/'generated_files'/name;assert q.is_file() and not q.is_symlink()
 raw=q.read_bytes();exact(raw,metadata[name]);inputs.append(('generated_files/'+name,raw))
q=E/'generated.diff'
if q.is_file():assert not q.is_symlink();inputs.append(('generated.diff',q.read_bytes()))
assert sum(len(b) for _,b in inputs)<=MAX_RAW
prepared=[];entries=[];omitted=[];used=0
for name,raw in sorted(inputs,key=lambda x:len(x[1])):
 compressed=encode(raw);assert decode(compressed,len(raw))==raw
 codec='LZW16_BE_CLEAR256_END257' if len(compressed)<len(raw) else 'RAW'
 transport=compressed if codec!='RAW' else raw
 if used+len(transport)>MAX_TRANSPORT:
  omitted.append(dict(path=name,raw=pin(raw),codec=codec,transport=pin(transport),reason='Sixteen MiB carrier bound; exact original remains in the required artifact'));continue
 encoded=base64.b64encode(transport).decode('ascii')
 chunks=[encoded[j:j+CHUNK] for j in range(0,len(encoded),CHUNK)]
 entries.append(dict(id=len(entries),path=name,raw=pin(raw),codec=codec,transport=pin(transport),encoded_bytes=len(encoded),chunks=len(chunks)))
 prepared.append(chunks);used+=len(transport)
index=dict(schema='p196.catalog-carriers.v1',run_id=int(os.environ['GITHUB_RUN_ID']),run_attempt=int(os.environ['GITHUB_RUN_ATTEMPT']),commit=os.environ['GITHUB_SHA'],entries=entries,omitted=omitted,all_changed_output_paths=sorted(changed),max_raw_bytes=MAX_RAW,max_transport_bytes=MAX_TRANSPORT,chunk_characters=CHUNK,proof_actions=0,provider_binary_reads=0,ref_mutations=0)
ib=(json.dumps(index,indent=2)+'\n').encode();identity=pin(ib)
def frame(x):print(MARKER+json.dumps(x,separators=(',',':')),flush=True)
frame(dict(tag='BEGIN',index=identity,index_base64=base64.b64encode(ib).decode('ascii')))
count=0
for entry,chunks in zip(entries,prepared):
 for part,text in enumerate(chunks):
  frame(dict(tag='CHUNK',index_git=identity['git_blob'],file=entry['id'],part=part,parts=len(chunks),ascii_sha256=hashlib.sha256(text.encode('ascii')).hexdigest(),data=text));count+=1
frame(dict(tag='END',index=identity,files=len(entries),chunks=count,transport_bytes=used,omitted_files=len(omitted)))
(E/'catalog_carrier_index.json').write_bytes(ib)
(E/'catalog_carrier_summary.json').write_text(json.dumps(dict(index=identity,files=len(entries),chunks=count,transport_bytes=used,omitted_files=len(omitted),all_bytes_retained_in_required_artifact=True),indent=2)+'\n')
