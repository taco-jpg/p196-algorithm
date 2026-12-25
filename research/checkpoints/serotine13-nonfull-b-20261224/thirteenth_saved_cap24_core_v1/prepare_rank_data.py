from pathlib import Path
from array import array
import datetime,gzip,hashlib,json,sys
D=Path(__file__).resolve().parent;R=D/'result';sha=lambda b:hashlib.sha256(b).hexdigest()
report=json.loads((R/'report.json').read_text());assert report['status']=='NO_ACCEPTING_CAP24_PATH_IN_CURRENT_SAVED_GRAPH'
ids=json.loads(gzip.decompress((R/'core_nodes.json.gz').read_bytes()));rows=json.loads(gzip.decompress((R/'core_edges.json.gz').read_bytes()));assert len(ids)==94 and len(rows)==116
index={v:i for i,v in enumerate(ids)};rank=[-1]*94
for depth in range(25):
 m=array('H');m.frombytes(gzip.decompress((R/f'layer_{depth:03d}.u16le.gz').read_bytes()))
 if sys.byteorder!='little':m.byteswap()
 assert len(m)==94
 for i,x in enumerate(m):
  if x:rank[i]=depth
assert all(0<=x<=16 for x in rank) and rank[index[0]]==0
edges=[(index[u],index[v],a) for ei,u,v,a,y in rows];assert all(rank[u]+1<=rank[v] for u,v,a in edges)
record={'schema':'p196-r13-saved-core-rank-certificate-v1','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'FINITE_RANK_DATA_CHECKED_LEAN_PENDING','physical_node_ids':ids,'original_edge_ids':[x[0] for x in rows],'labelled_local_edges':edges,'ranks':rank,'rank_bound':16,'every_saved_core_edge_strictly_increases_rank':True,'core_nodes':94,'core_edges':116,'global_saved_edges_sha256':report['input_edges_sha256'],'graph_closed':False,'new_physical_transitions':0,'numeric_orbit_evaluations':0,'native_processes':0}
(R/'rank_certificate.json').write_text(json.dumps(record,indent=2)+'\n')
L=lambda xs:json.dumps(xs,separators=(',',':'))
s='''import P196Research13.BThirteenthLargeWidthSearchSpec

/-! Certificate for the extracted94-node,116-edge SAVED coaccessible core.
Every labelled core walk has length at most16, so none reaches length24.
The original169933-node graph remains open with52907 unexpanded nodes.
This module does not prove physical graph completeness or exclude196.
The extraction is recorded data analysis; precisely the displayed finite
labelled core is formalized here. Native verification remains pending. -/
namespace P196Research13.BThirteenthSavedWidth22Core
open P196Research13.BThirteenthCenterSearch
open P196Research13.BThirteenthLargeWidthSearch
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Vertex := Fin 94
'''
s+='def physicalNodes : List Nat := '+L(ids)+'\n'
s+='def originalEdgeIds : List Nat := '+L(record['original_edge_ids'])+'\n'
s+='def ranks : List Nat := '+L(rank)+'\n'
s+='def edges : List (Nat × Nat × Nat) :=\n  ['+',\n   '.join('('+str(u)+','+str(v)+','+str(a)+')' for u,v,a in edges)+']\n'
(D/'BThirteenthSavedWidth22Core.lean.txt').write_text(s);print(json.dumps({'data_sha256':sha((R/'rank_certificate.json').read_bytes()),'header_bytes':len(s.encode()),'rank_max':max(rank),'physical_queries':0}))
