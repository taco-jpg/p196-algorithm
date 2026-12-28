from pathlib import Path
from array import array
import base64,hashlib,json,sys,time,zlib
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'five_row_graph_manifest.json'
assert not OUT.exists(), 'Load the saved graph; do not rebuild.'
start=time.monotonic()
raw4=(ROOT.parent.parent/'checkpoint268/research/four_row_graph.json').read_bytes()
assert hashlib.sha256(raw4).hexdigest()=='6b7c1ed80d92b372781427eeb2b36b3baf4cd722947d02c91d3ba41abed0a54f'
F=json.loads(raw4)['transitions'];assert len(F)==48640
def sid(four,previous,low,high):return (four*10+previous)*4+2*low+high
arcs=array('I')
for f in F:
    for previous in range(10):
        coefficient=f[4]+previous
        for low in range(2):
            for next_high in range(2):
                arcs.extend([sid(f[0],previous,low,(coefficient+next_high)//10),sid(f[1],f[5],(coefficient+low)//10,next_high)])
assert len(arcs)==3891200
native=arcs.tobytes();compressed=zlib.compress(native,9);chunks=[]
for i,offset in enumerate(range(0,len(compressed),147456)):
    block=compressed[offset:offset+147456];path=ROOT/('five_row_graph_chunk_%03d.json'%i)
    path.write_text(json.dumps({'encoding':'base64','index':i,'payload':base64.b64encode(block).decode()},separators=(',',':'))+'\n')
    chunks.append({'path':path.name,'compressed_bytes':len(block),'sha256':hashlib.sha256(block).hexdigest()})
manifest={'schema':'P196_NEW_FIVE_ROW_GRAPH_V1','status':'COMPUTATIONAL_GRAPH_NO_PROOF_CLAIM','states':102400,'arcs':1945600,'format':'two uint32 per arc: from,to; index=40*four_arc+4*previous_D+2*low_E+next_high_E','byteorder':sys.byteorder,'raw_bytes':len(native),'raw_sha256':hashlib.sha256(native).hexdigest(),'compressed_bytes':len(compressed),'compressed_sha256':hashlib.sha256(compressed).hexdigest(),'four_row_graph_sha256':hashlib.sha256(raw4).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'old_graph_rebuilds':0,'chunks':chunks,'elapsed_seconds':time.monotonic()-start}
OUT.write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:manifest[k] for k in ['states','arcs','raw_bytes','compressed_bytes','elapsed_seconds']}))
