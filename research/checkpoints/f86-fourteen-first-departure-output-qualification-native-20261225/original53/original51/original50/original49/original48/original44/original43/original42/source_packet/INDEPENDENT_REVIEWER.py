from pathlib import Path
import hashlib,json,re
BASE=Path("/workspace/scratch/f86b97150128/root_eight_ninth42_review_0001")
P=BASE/"packet"
checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def read(p):return (P/p).read_bytes()
def text(p):return read(p).decode()
def js(p):return json.loads(text(p))
def need(ok,claim,**evidence):
 checks.append(dict(claim=claim,passed=bool(ok),**evidence))
 if not ok:raise AssertionError(claim)
meta=json.loads((BASE/"REMOTE_METADATA.json").read_text())
rows=[r for r in meta["tree"] if r["type"]=="blob"]
files={r["path"] for r in rows}
need(len(rows)==len(files)==86,"exact complete86-file actual Git packet")
for r in rows:
 b=read(r["path"])
 need(len(b)==r["size"] and blob(b)==r["sha"] and r["mode"]=="100644","exact Git bytes mode size "+r["path"])
for path in ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]:
 m=js(path);need({r["file"] for r in m["files"]}==files-set(m["excludes"]),"complete manifest coverage "+path)
 for r in m["files"]:
  b=read(r["file"])
  need(len(b)==r["bytes"] and sha(b)==r["sha256"] and blob(b)==r["git_blob"] and r["mode"]=="100644","complete file binding "+path+" "+r["file"])
s=text("draft/OuterElevenTenEighthNinthCompatibility.lean.txt")
a=text("FullTypeAudit.lean.txt");ep=js("ENDPOINTS.json")
need(sha(s.encode())=="6a31981e48c1112b4975b426766cea4607a3c5aa3b01f51c7c19e47bfcf07f0b" and sha(a.encode())=="3cfcbb165e19cf28dadf8487e32e2ef4124567e42315f7fa32445fc4fe11b267","exact frozen source/audit identities")
short=ep["name"].split(".")[-1]
literal=s.split("\ntheorem "+short+"\n",1)[1].split(" := by",1)[0]
audit_type=a.split("\nexample\n",1)[1].split(" :=\n",1)[0]
need(literal==audit_type==ep["literal_type"],"full actual type equals full imported audit type")
need(ep["binders"]==17 and ep["premises"]==14 and literal.startswith("    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)"),"original17 binders14 premises")
need(a.count("example\n")==1 and a.count("#print axioms "+ep["name"])==1 and ep["name"]+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree" in a,"exact imported full argument vector and axiom endpoint")
bare=re.sub(r"/\-[\s\S]*?\-/","",s);bare=re.sub(r"--[^\n]*","",bare)
need(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b",bare),"no proof escape in new source")
def imports(t):return [x for line in re.findall(r"^import\s+([^\n]+)",t,re.M) for x in line.strip().split()]
need(imports(s)==["P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation"],"sole accepted Eight dependency")
old=js("authority/ORIGINAL41_ACCEPTED_INPUTS.json");new=js("ACCEPTED_INPUTS42.json");added=js("accepted_eight/NEW_REUSE_RECORD.json")
oldhash=sha(read("authority/ORIGINAL41_ACCEPTED_INPUTS.json"))
original_base=Path("/workspace/scratch/f86b97150128/root_eight_carry41_original_51849676792")
original_export=json.loads((original_base/"r64-ten-eight-carry-proof-repair-native-export-manifest.json").read_text())
need(oldhash=="848dee6c388001cc49caaf68ef8e8be3d79bdec5ca7384c0d0c1ad6423902f93" and any(r["sha256"]==oldhash and r["bytes"]==173757 for r in original_export["members"].values()),"old41 manifest exact authenticated already accepted original archive")
need(len(old["imports"])==41 and len(new["imports"])==42 and new["imports"][-1]==added,"exact41 plus one genuine accepted object")
for k in set(old)-{"imports","purpose","accepted_roots"}:need(old[k]==new[k],"unchanged original manifest authority "+k)
for i,r in enumerate(old["imports"]):need(r==new["imports"][i],"unchanged full original41 record "+r["module"])
need(set(new)-set(old)=={"eight_extension_authority"},"only added acceptance metadata")
need(added["source"]["sha256"]=="e33b2d7d4cdda96b29498a681d1adcdbc92109eb3e8e51d712e18037ada71081" and added["object"]["sha256"]=="758b1f41873576c87ec7b6ea5adf21c9381d2b6dd2f0022f123308fafa7c6b2d" and added["object"]["git_blob"]=="b37feee6ec1728aa0fdab22414eb35e4220c1165","exact genuine source and original raw Eight object")
ar=added["original_acceptance"];o=ar["original"]
need(o["run_id"]==51849676792 and o["job_id"]==160299304202 and o["run_attempt"]==1 and o["head_sha"]=="3d398badc1bb168e18b4d10ddbb3f17e0c003869","genuine original Eight native identity")
receipt_rel="r64-ten-eight-carry-proof-repair-native/evidence/run.json"
need(read("accepted_eight/original/"+receipt_rel)==(original_base/receipt_rel).read_bytes(),"original receipt exact already acquired bytes")
rr=js("accepted_eight/original/"+receipt_rel)
need(ar["original_target"]==rr["targets"][0] and ar["original_stage_records"]==rr["stages"],"all original3stages and target reused exactly")
need(added["source"]["original_mode"] is None and added["object"]["original_mode"] is None and ar["trace_provider"] is None and ar["original_canonical_replay_key"] is None and ar["original_trace_sha256"] is None and ar["new_ledger_membership"] is False,"unknown modes and null trace/key preserved")
for k,f in [("original_run_record","accepted_eight/original/"+receipt_rel),("original_outcome_record","accepted_eight/OUTCOME.json"),("original_export_manifest","accepted_eight/original/r64-ten-eight-carry-proof-repair-native-export-manifest.json")]:
 r=ar[k];b=read(f);need(len(b)==r["bytes"] and sha(b)==r["sha256"] and blob(b)==r["git_blob"] and r["commit"]=="af3220fe271042667bcbff42508af6da46e621b4","genuine copied metadata binding "+k)
graph={}
for r in new["imports"]:
 path="reference/accepted_sources/"+r["module"].replace(".","/")+".lean.txt";b=read(path)
 need(sha(b)==r["source"]["sha256"] and len(b)==r["source"]["bytes"],"complete accepted source "+r["module"])
 graph[r["module"]]=imports(b.decode());need(graph[r["module"]]==r["imports"],"source import graph "+r["module"])
graph[ep["module"]]=imports(s)
cl=js("SOURCE_CLOSURE.json")
need(graph==cl["graph"],"independently parsed complete source graph")
pedges=sedges=0
for n,ds in graph.items():
 for d in ds:
  if d in graph:pedges+=1
  else:
   need(d.startswith("Std"),"only standard external import "+d);sedges+=1
need(len(graph)==43 and pedges==79 and sedges==5,"43nodes79project5Stdedges")
seen=set();active=set()
def visit(n):
 need(n not in active,"acyclic visit "+n)
 if n in seen:return
 active.add(n)
 for d in graph[n]:
  if d in graph:visit(d)
 active.remove(n);seen.add(n)
visit(ep["module"])
need(len(seen)==43,"all42 accepted source dependencies reachable")
for x in js("API_BINDINGS.json")["project_API_headers"]:
 b=read("reference/accepted_sources/"+x["provider_module"].replace(".","/")+".lean.txt")
 need(sha(b)==x["provider_source"]["sha256"] and x["literal_header"] in b.decode(),"literal accepted API "+x["name"])
 if "header_sha256" in x:need(sha(x["literal_header"].encode())==x["header_sha256"],"API literal header hash "+x["name"])
for x in js("SOURCE_COMPOSITION.json")["unchanged_copied_spans"]:
 need(x["exact_span"] in s and x["exact_span"] in text("prior/OuterElevenTenNinthEightEighthContinuation.lean.txt") and sha(x["exact_span"].encode())==x["span_sha256"],"exact preserved helper "+x["description"])
def nxt(p,cut,growth):
 low=[0];high=[0]*11;high[10]=cut
 for i in range(10):low.append((p[i]+low[i])//10)
 for i in range(9,-1,-1):high[i]=(p[i]+high[i+1])//10
 return [(p[i]+low[i])%10+((1 if i==0 else (p[i-1]+high[i])%10) if growth else (p[i]+high[i+1])%10) for i in range(10)]
def incoming(x,y,z):
 return (x!=6 or y!=7 or 3<=z) and (x!=7 or y!=5 or z<=9) and (x!=10 or y!=10 or z<=11) and (x!=11 or y!=9 or z<=9) and (x!=9 or y!=9 or z<=11) and (x!=10 or y!=17 or z<=1 or z==9)
def future(x,y,z):
 return (x!=6 or y!=7 or z<=1) and (x!=7 or y!=5 or 15<=z) and (x!=10 or y!=10 or 14<=z) and (x!=11 or y!=9 or 10<=z) and (x!=9 or y!=9 or z==9 or 14<=z) and (x!=10 or y!=17 or 2<=z)
ic=fc=0;failures=[];pairs=[(6,7),(7,5),(10,10),(11,9),(9,9),(10,17)]
ivals={str(p):set() for p in pairs};fvals={str(p):set() for p in pairs}
for x in [6,7,9,10,11]:
 for a8 in range(19):
  for a9 in range(19):
   for mask in range(4):
    u=nxt(nxt([9,16,11,9,7,2,9,x+7,a8,a9],mask&1,True),(mask>>1)&1,True);ic+=1
    if not incoming(x,u[8],u[9]):failures.append(["incoming",x,a8,a9,mask,u])
    if (x,u[8]) in pairs:ivals[str((x,u[8]))].add(u[9])
for x,y in pairs:
 for z in range(19):
  for mask in range(64):
   p=[1,7,15,10,9,8,3,x,y,z]
   for i in range(6):p=nxt(p,(mask>>i)&1,i==3)
   fc+=1
   if all(v<=9 for v in p):
    fvals[str((x,y))].add(z)
    if not future(x,y,z):failures.append(["future",x,y,z,mask,p])
need(ic==7220 and fc==7296 and not failures,"independent data evaluation of all14516 closed leaves",incoming=ic,future=fc,failures=failures)
ir=[tuple(map(int,x)) for x in re.findall(r"^private theorem incoming_row_(\d+)_(\d+) :",s,re.M)]
fr=[tuple(map(int,x)) for x in re.findall(r"^private theorem future_row_(\d+)_(\d+)_(\d+) :",s,re.M)]
need(len(ir)==95 and set(ir)=={(x,y) for x in [6,7,9,10,11] for y in range(19)},"exact95 incoming row coverage")
need(len(fr)==114 and set(fr)=={(x,y,z) for x,y in pairs for z in range(19)},"exact114 future row coverage")
for x,y in ir:
 segment=s.split("private theorem incoming_row_"+str(x)+"_"+str(y)+" :",1)[1].split("\nprivate ",1)[0]
 need("incomingCheck "+str(x)+" "+str(y)+" a9.val a.val b.val = true" in segment and "∀ (a9 : Fin 19) (a b : Fin 2)" in segment and "all_goals rfl" in segment,"closed incoming row exact "+str((x,y)))
for x,y,z in fr:
 segment=s.split("private theorem future_row_"+str(x)+"_"+str(y)+"_"+str(z)+" :",1)[1].split("\nprivate ",1)[0]
 need("futureCheck "+str(x)+" "+str(y)+" "+str(z) in segment and "∀ (a b c d e f : Fin 2)" in segment and "all_goals rfl" in segment,"closed future row exact "+str((x,y,z)))
for fragment in ["carry A (V - 10)","carry P (W - 10)","carry U (L - 10)","carry (T U L) (L - 10)","carry (R U L) (L - 10)","carry (Q U L) (L - 10)","carry B ((L + 1) - 10)","carry C ((L + 1) - 10)"]:
 need(fragment in s,"actual bounded cut bit "+fragment)
need("15 ≤" not in literal and "17 ≤" not in literal and "∃" not in literal,"widths and predecessor witnesses derived internally")
result={"schema":1,"status":"PASS_UNCOMPILED","source_commit":meta["source_commit"],"source_root":meta["root"],"source_sha256":sha(s.encode()),"audit_sha256":sha(a.encode()),"check_count":len(checks),"checks":checks,"finite_data":{"incoming":ic,"future":fc,"incoming_possible_U9":{k:sorted(v) for k,v in ivals.items()},"future_possible_U9":{k:sorted(v) for k,v in fvals.items()},"failures":failures},"closure":{"accepted_inputs":42,"nodes":43,"project_edges":pedges,"std_edges":sedges},"original_binders":17,"original_premises":14,"new_native_processes":0,"new_provider_acquisitions":0,"source_review_only":True,"conjecture":"UNDECIDED"}
(BASE/"INDEPENDENT_STATIC_CHECKS.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:v for k,v in result.items() if k not in ["checks","finite_data"]}))
print(json.dumps(result["finite_data"]))
