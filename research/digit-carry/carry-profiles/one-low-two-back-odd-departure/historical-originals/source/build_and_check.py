#!/usr/bin/env python3
"""Data-only source/audit author checks; never imports or executes Lean."""
from pathlib import Path
import argparse, hashlib, json, re
parser=argparse.ArgumentParser()
parser.add_argument("--root",default="/workspace/scratch/ab208c869d0b/research_cache/one_low_two_back_odd_departure")
args=parser.parse_args(); root=Path(args.root)
def pin(b):
 if isinstance(b,str): b=b.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def dumps(x): return json.dumps(x,ensure_ascii=False,indent=2)+"\n"
def save(name,text):
 p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text);assert p.read_text()==text
 return pin(text)
checks=[]
def ck(name,value,evidence=None):
 row={"name":name,"passed":bool(value)}
 if evidence is not None: row["evidence"]=evidence
 checks.append(row)
 if not value: raise ValueError(name)
expected={
 "source":("OneLowTwoBackOddDeparture.lean.txt",25192,"62be61099e22724fe76857978a4769a7ca0b27ecc2bbe4a789aa4c9067ec92f7","ebbb2314495a53296b8bade9416fe895653bec9b"),
 "boundary":("context/boundary.lean.txt",11946,"296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb","139d6701dc53c4101444fd641a96917c2d38aa4b"),
 "ancestry":("context/ancestry.lean.txt",45566,"b7783e2c844b81d32a47a9e225e57a2dbda95cb8b3e92c7a6264bb9a0239ff7c","5b3fb39c6157860461d4780755f8e8a26abbd4a4"),
 "foundation":("context/foundation.lean.txt",218799,"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","8a865176625283648a8a20dd2411ed77670eb0a2")
}
texts={}; normalizations=[]
for name,(path,n,sha,git) in expected.items():
 p=root/path;b=p.read_bytes()
 if pin(b)["sha256"]!=sha and b.endswith(b"\n") and pin(b[:-1])["sha256"]==sha:
  normalizations.append({"path":path,"action":"Remove exactly one patch-added final LF after matching the previously pinned complete source"})
  p.write_bytes(b[:-1]);b=p.read_bytes()
 ck("Exact complete input "+name,pin(b)=={"bytes":n,"sha256":sha,"git_blob":git},pin(b));texts[name]=b.decode()
source=texts["source"]; module="P196.Direct196Nongrowth.OneLowTwoBackOddDeparture"
def declaration(text,name):
 m=re.search(r"^(?:private )?(?:theorem|def) "+re.escape(name)+r"\b",text,re.M)
 if not m:raise ValueError(name)
 tail=text[m.start():];n=re.search(r"^(?:private )?(?:theorem|def) ",tail[1:],re.M)
 return (tail if not n else tail[:n.start()+1]).rstrip()+"\n"
helper_records={}
for name in ["back_equation","growth_identity","incoming_a_base","matched_growth_upper"]:
 body=declaration(source,name);parent=texts["boundary"] if name in ["back_equation","growth_identity"] else texts["ancestry"]
 original=declaration(parent,name);ck("Exact copied helper "+name,body==original)
 helper_records[name]={"body":body,"pin":pin(body),"origin":"139d6701" if name in ["back_equation","growth_identity"] else "5b3fb39c"}
ck("Only boundary literal import",re.findall(r"^import (.+)$",source,re.M)==["P196.Direct196Nongrowth.OneLowTwoBackBoundary"])
ck("No proof escape",not re.search(r"\bsorry\b|\badmit\b|^axiom\b|^opaque\b|\bunsafe\b|native_decide|^#eval\b",source,re.M))
ck("Supported contradiction API",not re.search(r"\bby_contra\b",source))
ck("Fixed source options",all(s in source for s in ["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 100000"]))
rows=[[4,9,9,9,1,1,1],[7,14,9,9,0,1,1],[8,17,14,9,1,0,1],[8,17,15,10,1,1,0],[8,17,15,11,1,1,1],[9,18,17,14,0,1,0]]
strict=[[r[0],r[1],r[2],r[4],r[5],r[6]] for r in rows[:3]]
exits=rows[3:]
for name,table,variables in [("FourNextRows",rows,["x","t","r","q","eta","theta","phi"]),("FourNextStrictRows",strict,["x","t","r","eta","theta","phi"]),("FourNextExitRows",exits,["x","t","r","q","eta","theta","phi"])]:
 body=" ∨\n  ".join("("+" ∧ ".join(v+"="+str(n) for v,n in zip(variables,row))+")" for row in table)
 ck("Literal declared rows "+name,body in declaration(source,name))
def binder_args(t):
 p=0;out=[]
 while True:
  while p<len(t) and t[p].isspace():p+=1
  if p>=len(t) or t[p]!="(":break
  start=p;depth=0
  while p<len(t):
   if t[p]=="(":depth+=1
   elif t[p]==")":
    depth-=1
    if depth==0:p+=1;break
   p+=1
  if depth:raise ValueError("unclosed binder")
  names=t[start+1:p-1].split(":",1)[0].strip().split();out.extend(names)
 if t[p]!=":":raise ValueError("missing result colon")
 return out
def read_terms(s,p,count):
 terms=[]
 for _ in range(count):
  while p<len(s) and s[p].isspace():p+=1
  if s[p]!="(":raise ValueError("non-parenthesized actual term")
  start=p;depth=0
  while p<len(s):
   if s[p]=="(":depth+=1
   elif s[p]==")":
    depth-=1
    if depth==0:p+=1;break
   p+=1
  if depth:raise ValueError("unclosed actual term")
  terms.append(s[start:p])
 return terms,p
def expand_rows(s,name,table,count):
 p=0
 while True:
  at=s.find(name,p)
  if at<0:return s
  terms,end=read_terms(s,at+len(name),count)
  literal="("+" ∨\n    ".join("("+" ∧ ".join("("+terms[k]+")="+str(n) for k,n in enumerate(row))+")" for row in table)+")"
  s=s[:at]+literal+s[end:];p=at+len(literal)
following=declaration(source,"FourFollowing").split(" : Prop :=\n",1)[1].rstrip()
def expand(t):
 t=t.replace("FourFollowing e u E L i","(\n"+following+"\n)")
 for name,table,count in [("FourNextRows",rows,7),("FourNextStrictRows",strict,6),("FourNextExitRows",exits,7)]:
  t=expand_rows(t,name,table,count)
 ck("All custom public aliases expanded",not re.search(r"\bFourFollowing\b|\bFourNextRows\b|\bFourNextStrictRows\b|\bFourNextExitRows\b",t))
 return t
endpoints=[]
for m in re.finditer(r"^theorem (\w+)([\s\S]*?) := by",source,re.M):
 argv=binder_args(m[2]);endpoints.append({"name":m[1],"arguments":len(argv),"argument_names":argv,"source_type":m[2],"full_type":expand(m[2])})
ck("Exact full3 endpoint inventory",[x["name"] for x in endpoints]==["physical_matched_one_no_six","physical_matched_one_four_following","selected_matched_one_four_following"])
ck("Full argument counts",[x["arguments"] for x in endpoints]==[24,26,29])
audit="import "+module+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen "+module+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"
for index,e in enumerate(endpoints):
 defs=[] if index==0 else ["FourFollowing","FourNextRows"] if index==1 else ["FourFollowing","FourNextRows","FourNextStrictRows","FourNextExitRows"]
 method="simpa only ["+",".join(defs)+"] using " if defs else "exact "
 audit+="example"+e["full_type"]+" := by\n  "+method+"("+e["name"]+" "+" ".join(e["argument_names"])+")\n\n"
audit+="\n".join("#print axioms "+e["name"] for e in endpoints)+"\n"
for e in endpoints:
 ck("Source full public header "+e["name"],"theorem "+e["name"]+e["source_type"]+" := by" in source)
 ck("Full literal audit example "+e["name"],"example"+e["full_type"]+" := by" in audit)
 ck("Exact audit application "+e["name"],"("+e["name"]+" "+" ".join(e["argument_names"])+")" in audit)
 ck("Matched low input preserved "+e["name"],"(hELow : carry e i=carry e (E-(i-1)))" in e["source_type"])
 ck("No free carry-bit public variable "+e["name"],not set(e["argument_names"])&{"alpha","beta","delta","eta","theta","phi"})
ck("Three full examples",len(re.findall(r"^example\b",audit,re.M))==3)
ck("Three exact query names",re.findall(r"^#print axioms (.+)$",audit,re.M)==[e["name"] for e in endpoints])
lower=declaration(source,"actual_zero_one_three_back_lower")
no_six=declaration(source,"physical_matched_one_no_six")
four=declaration(source,"physical_matched_one_four_following")
selected=declaration(source,"selected_matched_one_four_following")
ck("U6 successor lower independent of Q","17≤u j" in lower and "hCover" not in lower and "hQ" not in lower)
ck("U6 current E5/14 proof","matched_incoming e u E L i 1 5" in no_six and "e (j-1)=5+9*carry e (E-(j-1))" in no_six)
ck("U6 contradiction17 versus15","have hUpper : u j≤15" in no_six and "have hLower : 17≤u j" in no_six)
ck("U6 requires no future Q cover","hNextCover" not in endpoints[0]["argument_names"])
ck("U6 room derived from U","room_from_zero_low_one_back u L j hu hjL hU0 hULJ hUBJ" in no_six)
ck("U4 current E3/12 proof","matched_incoming e u E L i 1 3" in four and "e (j-1)=3+9*carry e (E-(j-1))" in four)
ck("U4 room derived from T","room_from_zero_low_one_back T L j hTAdm hjL hT0 hTLJ hTBJ" in four)
ck("No new next-room public premise",all("i+1<E" not in e["source_type"] for e in endpoints))
ck("Physical future cover explicit","hNextCover" in endpoints[1]["argument_names"])
ck("Selected future cover internally derived","hNextCover" not in endpoints[2]["argument_names"] and "have hCover : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14" in selected)
ck("SAME selected no reselection",endpoints[2]["argument_names"].count("selected")==1 and "∃" not in endpoints[2]["source_type"])
ck("Original selected certificate retained","(i<selected ∧ selected<L ∧" in endpoints[2]["source_type"] and "(∀ k, i≤k → k<selected → Q k=9)" in endpoints[2]["source_type"])
ck("Selected equality retained","j=selected" in endpoints[2]["source_type"] and "Or.inr ⟨hEqual" in selected)
ck("Strict branch retained","j<selected ∧ Q j=9" in endpoints[2]["source_type"] and "Or.inl ⟨hStrict,hQ" in selected)
ck("Matched next E and low retain every alias","e j=(u j-3)+9*carry e (E-j)" in following and "carry e (j+1)=carry e (E-j)" in following)
ck("All exact outgoing carries","carry u (j+1)=u j/10" in following and "carry T (j+1)=T j/10" in following and "carry R (j+1)=R j/10" in following)
lows=[[0,0,0],[0,1,0],[0,1,1],[0,1,1],[0,1,1],[0,1,1]]
for i,(x,t,r,q,eta,theta,phi) in enumerate(rows):
 values=[((x+eta)//10,0),((t+theta)//10,1),((r+phi)//10,1),(x%10+(x+eta)%10,t),(t%10+(t+theta)%10,r),(r%10+(r+phi)%10,q),(x//10,lows[i][0]),(t//10,lows[i][1]),(r//10,lows[i][2])]
 for k,(actual,wanted) in enumerate(values):ck("Supplied row"+str(i)+" literal equation"+str(k),actual==wanted)
ck("Strict rows U4/7/8",[r[0] for r in strict]==[4,7,8])
ck("Selected rows U8/8/9",[r[0] for r in exits]==[8,8,9])
ck("Next E bases1/4/5/5/5/6",[r[0]-3 for r in rows]==[1,4,5,5,5,6])
for api in ["carry_bounded","column_equation","folded_emission_no_overflow","next_column_overflow_interior","folded_carry_transition","output_bounded"]:
 ck("Actual Foundation API "+api,"theorem "+api+" " in texts["foundation"])
ck("Literal typed nextWidth normalization","exact if_pos (show carry q N=0 from h0)" in source)
findings=[
"Exact complementary matched E1/10 low100/back011 source; sole literal import is the reviewed/native-PASS boundary module.",
"Four private helpers are copied literally from exact boundary/cc808 sources. No nearby supplier with different ports is substituted.",
"U6 gives E5/14 with matched outgoing E low; U4 gives E3/12.",
"Zero-low/one-back in a nongrowing admissible word excludes its last column. Both successor room obligations are proved internally.",
"Low010/back111 forces next U>=17 without Q cover; matched E5/14 forces U<=15, so U6 is impossible.",
"U4 next low000/back011 has six constructive rows, proved by t9/r9 and supplied Q alternatives.",
"Both E aliases survive at next bases1/4/5/5/5/6, with exact actual low/reflected correlations.",
"SAME selected wrapper derives the future cover, retains its full certificate, strict U4/7/8 and equality U8/8/9.",
"Three full literal type audits preserve24/26/29 public arguments; no extra future room or free carry-bit premise.",
"Only the six declared rows are substituted numerically. No assignment search or native proof execution is performed.",
"Author checks are source/data checks, not independent source review or Lean elaboration. New native status remains pending.",
"Functions reset interrupted the first final-check construction; no verdict from that interrupted call is claimed. Exact source survived locally and was recovered to its prior pinned bytes."
]
report={"schema":"p196-one-low-two-back-odd-departure-author-check-v1","status":"PASS_SOURCE_DATA_ONLY","module":module,"source":pin(source),"audit":pin(audit),"full_endpoints":3,"endpoints":endpoints,"argument_counts":[e["arguments"] for e in endpoints],"checks_count":len(checks),"checks":checks,"findings_count":len(findings),"findings":findings,"supplied_rows":rows,"next_low_rows":lows,"native_processes":0,"provider_original_requests":0,"git_ref_actions":0,"assignment_searches":0,"independent_review_pending":True}
save("ImportedAudit.lean.txt",audit);save("ENDPOINTS.json",dumps(endpoints));save("AUTHOR_CHECK.json",dumps(report))
provenance={"schema":"p196-one-low-two-back-odd-departure-provenance-v1","source":pin(source),"audit":pin(audit),"module":module,"imports":["P196.Direct196Nongrowth.OneLowTwoBackBoundary"],"boundary_packet":"93e7da541490ece21974bb6c1f9bfacb3fc9a29e","boundary_owner":"55959f463db0809c544a9009fd816739ad6db07d","boundary_source_review":"ac17f41e7bb44eace550f2b1c082b64c7a36efa6","boundary_original_review":"86020af3f1cb9ec4e76260621d43d98d98f97315","boundary_final_root_admission":"Bind the genuine Root admission separately when supplied; no admission is invented by this author.","ancestry_packet":"cc80841a2829be4eb350802fc255224cdb07195a","ancestry_is_literal_import":False,"copied_helpers":helper_records,"point_supplier_reuse":"Both current physical proofs call OneLowTwoBackBoundary.actual_boundary_rows once.","new_points":"No exact held public supplier was found for low000/back011 or low010/back111. Nearby010/101,001/111,010/001 do not match.","native_processes":0}
save("PROVENANCE.json",dumps(provenance))
recovery_path=root/"RECOVERY_HISTORY.json"
if not recovery_path.exists():
 save("RECOVERY_HISTORY.json",dumps({"source_recovered_to_exact_prior_pin":True,"source_git":"ebbb2314495a53296b8bade9416fe895653bec9b","interrupted_author_completion_claimed":False,"patch_normalizations":normalizations,"native_processes":0}))
print(dumps({"status":report["status"],"checks":len(checks),"findings":len(findings),"source":pin(source),"audit":pin(audit),"arguments":report["argument_counts"]}),end="")

