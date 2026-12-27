#!/usr/bin/env python3
"""Read-only source/DATA collection; no Lean, network, activation or ref actions."""
from pathlib import Path
import argparse, base64, hashlib, json, re, zlib

def js(x): return json.dumps(x, ensure_ascii=False, indent=2)+'\n'
def pin(b):
    if isinstance(b,str): b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def item(p):
    b=p.read_bytes(); return dict(**pin(b),content=b.decode())

ap=argparse.ArgumentParser();ap.add_argument('--root',default='/workspace/scratch/ab208c869d0b');ap.add_argument('--packet');ap.add_argument('--out',required=True);v=ap.parse_args()
R=Path(v.root);C=R/'research_cache';out=Path(v.out);out.mkdir(parents=True,exist_ok=True)
original=C/'actual_nongrowing_seven_nine_ten_preimage/SOURCE_PACKET.json'
current=Path(v.packet) if v.packet else original
files={'OriginalSourcePacket.json':item(original),'CurrentSourcePacket.json':item(current)}
assert files['OriginalSourcePacket.json']['git_blob']=='8fc742d72dc324a5064dfd7389eed31b180b9a75'
for name,path in {
    'prior/Root179SourceReview.json':C/'root179_spatial_seven_nine_ten_review/run1/REVIEW.json',
    'prior/PrefixRoomSourceReview.json':C/'growing_seventeen_zero_prefix_room_native_input/actual/INDEPENDENT_SOURCE_REVIEW.json',
    'prior/PrefixRoomCoreOriginalReview.json':C/'growing_seventeen_zero_prefix_room_original_review/REVIEW.json',
    'context/prepare_leaf_original_flexible_paths.py':R/'recovery/prepare_leaf_original_flexible_paths.py',
}.items(): files[name]=item(path)
e=json.loads((C/'root179_spatial_seven_nine_ten_review/INPUTS.zlib.json').read_text())
raw=zlib.decompress(base64.b64decode(e['data']));assert pin(raw)==e['uncompressed']
prior=json.loads(raw)
for name in ['context/control','context/helper','context/driver','context/runtime_receipt','context/runtime_manifest']:
    files[name]=prior['files'][name]

work=C/'growing_seventeen_zero_prefix_room_native/actual/attempt1/work'
order=[];seen=set()
def visit(m):
    if m in seen:return
    seen.add(m);p=work/(m.replace('.','/')+'.lean');d=item(p)
    files['clock_closure/'+m.replace('.','/')+'.lean']=d
    for row in re.findall(r'^import\s+([^\n]+)',d['content'],re.M):
        for dep in row.split():
            if dep.startswith('P196.'):visit(dep)
    order.append(m)
visit('P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111')
data=dict(schema='p196-actual-G-independent-source-inputs-v1',files=files,
    current_packet=files['CurrentSourcePacket.json']['git_blob'],original_packet=files['OriginalSourcePacket.json']['git_blob'],
    clock_source_closure=order,runtime_binding=prior['runtime_binding'],
    operations=dict(native=0,provider_original_acquisitions=0,refs=0,new_assignment_searches=0),
    custody_qualification='The original packet was fetched whole from its existing immutable Git blob. Embedded members are complete input bytes with computed identities; member creation/readback is recorded separately. Clock closure is read-only local source custody from the already retained failed parent attempt; no object or native action is performed.',
    parent_failure_notification='Root reported the original actual16 parent compile failed on unqualified backCarry. Its fresh namespace-only repair and native custody are Root/Support-owned; this review checks the independently frozen consumer scope and full public interface, not parent admission.')
b=js(data).encode();c=zlib.compress(b,9)
env=dict(schema='p196-lossless-zlib-utf8-input-envelope-v1',uncompressed=pin(b),compressed=pin(c),data=base64.b64encode(c).decode())
(out/'INPUTS.zlib.json').write_text(js(env))
(out/'COLLECTION_RECEIPT.json').write_text(js(dict(schema='p196-actual-G-source-collection-receipt-v1',inputs=pin(b),envelope=pin(js(env)),files=len(files),clock_modules=len(order),all_input_bodies_retained=True,operations=data['operations'])))
print(js(dict(input_envelope=pin(js(env)),raw=pin(b),files=len(files),clock_modules=len(order))))
