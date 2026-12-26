"""INACTIVE fourth-pair supplement using the original existing-literal blocker."""
from pathlib import Path
from types import SimpleNamespace
import ast,hashlib,itertools,json,zipfile
P=Path(__file__).resolve().parent
PINS={
"input.zip":"f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777",
"cdcl-model.json":"f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
"sat-mapping.json":"68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b",
"encoding-receipt.json":"6308da104a076301478d199dcf3d0e9918e9a63f4f15e0b1e88b9fdb576068ca",
"reference_cdcl_encoding.py":"7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488",
"fourth-projected-pairs.json":"b0987188685aa9b72c34513abb3a22c6d6a1c30b3be2df2005249bbe7eff5576"}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def norm(row):
 if row is None:return None
 s=set(row)
 if 1 in s or any(-v in s for v in s):return None
 s.discard(-1)
 assert all(2<=abs(v)<=306606 for v in s)
 return sorted(s,key=lambda x:(abs(x),x<0))
def truth(lit,a):
 v=True if abs(lit)==1 else a[abs(lit)]
 return v if lit>0 else not v
def value(bits,a):return sum(1<<i for i,b in enumerate(bits) if truth(b,a))
def main():
 for name,pin in PINS.items():assert sha(P/name)==pin,name
 m=json.loads((P/"cdcl-model.json").read_text());b=json.loads((P/"sat-mapping.json").read_text())
 e=json.loads((P/"encoding-receipt.json").read_text());tab=json.loads((P/"fourth-projected-pairs.json").read_text())
 assert e["variables"]==306606 and e["clauses"]==1181020
 assert e["cnf_sha256"]=="0c0bd25b053d6a1c235525b49f2e7aaf4c1a1f2df73e5fafbc9307c9304b05ad"
 assert len(m["X"])==240 and all(len(r)==23 for r in m["X"])
 assert tab["code"]=="19*x+z" and sum(map(len,tab["removed_pairs"]))==12
 assert sum(map(len,tab["final_pairs"]))==130
 with zipfile.ZipFile(P/"input.zip") as z:
  with z.open("research/checkpoints/4363-w20-t240/remaining.cnf") as f:
   assert f.readline().split()==[b"p",b"cnf",b"306606",b"1181020"]
   assert f.readline().split()==[b"1",b"0"]
 # Load only the exact pinned blocker definition; never execute the query builder.
 tree=ast.parse((P/"reference_cdcl_encoding.py").read_text())
 defs=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=="blocker_clause"]
 assert len(defs)==1
 scope={};exec(compile(ast.Module(body=defs,type_ignores=[]),"pinned_blocker","exec"),scope)
 blocker=scope["blocker_clause"];enc=SimpleNamespace(model=SimpleNamespace(dom=m["dom"]),bits=b["bits"])
 clauses=[];bindings=[];skipped=[];rowclauses=[[] for _ in range(240)]
 for t,ids in enumerate(m["X"]):
  zvar,xvar=ids[20],ids[21]
  for code in tab["removed_pairs"][t%12]:
   z,x=code%19,code//19
   assert code not in tab["final_pairs"][t%12]
   c=norm(blocker(enc,[(zvar,z),(xvar,x)]))
   item={"row":t,"phase":t%12,"code":code,"z":z,"x":x,"z_id":zvar,"x_id":xvar,
         "z_bits":b["bits"][zvar],"x_bits":b["bits"][xvar],"clause":c}
   bindings.append(item)
   if c is None:skipped.append(item)
   else:
    assert c and c not in clauses
    clauses.append(c);rowclauses[t].append(c)
 assert len(clauses)+len(skipped)==240
 # Independent inverse bit decoding enumerates every Boolean assignment to the
 # actual row literals, including signed and constant aliases. No SAT/UP call.
 controls={"assignments":0,"domain_admissible":0,"domain_excluded":0,"forbidden":0}
 rowcontrols=[]
 for t,ids in enumerate(m["X"]):
  zi,xi=ids[20],ids[21];zb,xb=b["bits"][zi],b["bits"][xi]
  vs=sorted({abs(v) for v in zb+xb if abs(v)!=1})
  local={"row":t,"variables":len(vs),"assignments":0,"domain_admissible":0,"forbidden":0}
  for bs in itertools.product((False,True),repeat=len(vs)):
   a=dict(zip(vs,bs));controls["assignments"]+=1;local["assignments"]+=1
   z,x=value(zb,a),value(xb,a)
   if not(m["dom"][zi]>>z&1 and m["dom"][xi]>>x&1):
    controls["domain_excluded"]+=1;continue
   controls["domain_admissible"]+=1;local["domain_admissible"]+=1
   expected=19*x+z not in tab["removed_pairs"][t%12]
   observed=all(any(truth(v,a) for v in c) for c in rowclauses[t])
   assert expected==observed,(t,z,x)
   if not expected:controls["forbidden"]+=1;local["forbidden"]+=1
  rowcontrols.append(local)
 assert controls["forbidden"]==len(clauses)
 data=("c INACTIVE pending exact Lean gate/export binding\np cnf 306606 "+str(len(clauses))+"\n"+
       "".join(" ".join(map(str,c))+" 0\n" for c in clauses)).encode()
 (P/"fourth-pairs-extra.cnf").write_bytes(data)
 lengths={}
 for c in clauses:lengths[len(c)]=lengths.get(len(c),0)+1
 receipt={"status":"PREPARED_INACTIVE_PENDING_LEAN_GATE","query_unchanged":True,"solver_calls":0,
  "propagation_calls":0,"new_variables":0,"existing_max_variable":306606,"clauses":len(clauses),
  "clause_length_counts":lengths,"max_used_literal_id":max(abs(v) for c in clauses for v in c),
  "source_sha256":sha(__file__),"input_pins":PINS,
  "input_archive_commit":"78cd3c9cd9c5133d743ef1934547c9212242af65",
  "table_commit":"1d2bf2fd46cd09f75a4718e5b6e54a3f876d46e3",
  "table_sha256":sha(P/"fourth-projected-pairs.json"),
  "formal_basis":{"status":"PENDING_ROOT_GATE_AND_EXACT_LEAN_EXPORT",
   "theorem":"W20ScalarT240.caps_fourth_projected_pairs",
   "premises":"capsB width rows=true,4<=width,t<240; actual width23",
   "scope":"Necessary restriction; no cap existence or P196 verdict"},
  "supplement_sha256":hashlib.sha256(data).hexdigest(),"supplement_bytes":len(data),
  "controls":controls,"rowcontrols":rowcontrols,"bindings":bindings,"skipped":skipped,
  "limitations":["No live input, learning or cursor modified.",
   "Exhaustive Boolean controls apply to the pinned original root domains.",
   "No search-speed, nonredundancy or refutation claim."]}
 (P/"fourth-pairs-supplement.json").write_text(json.dumps(receipt,indent=2)+"\n")
 print(json.dumps({k:receipt[k] for k in ["status","clauses","new_variables","clause_length_counts",
  "max_used_literal_id","supplement_sha256","supplement_bytes","controls"]}))
if __name__=="__main__":main()
