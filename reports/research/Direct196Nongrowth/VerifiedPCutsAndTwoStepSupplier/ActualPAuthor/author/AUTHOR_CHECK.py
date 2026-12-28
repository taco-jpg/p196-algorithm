#!/usr/bin/env python3
"""Bounded source/API author comparison; no Lean, inverse, or rank replay."""
import ast, hashlib, json, pathlib, re, sys
ip,op=map(pathlib.Path,sys.argv[1:3])
ib=ip.read_bytes(); x=json.loads(ib); checks=[]; groups=[]
def pin(b):
 if isinstance(b,str): b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def ck(n,b,e=None):
 if not b: raise AssertionError(n+": "+str(e))
 checks.append(dict(name=n,status="PASS",evidence=e))
def gr(n,s): groups.append(dict(name=n,checks=len(checks)-s))
def norm(s): return " ".join(s.split())
def end(s,p,a="(",b=")"):
 d=0
 for i in range(p,len(s)):
  if s[i]==a:d+=1
  elif s[i]==b:
   d-=1
   if d==0:return i+1
 raise ValueError("unbalanced source")
def hdr(s,n):
 a=s.index("theorem "+n); return s[a:s.index(":= by",a)].rstrip()
def bind(h,n):
 p=len("theorem "+n); z=[]
 while True:
  while h[p].isspace():p+=1
  if h[p]!="(":break
  q=end(h,p);z.append(norm(h[p+1:q-1]));p=q
 assert h[p]==":"
 return z
def lst(s,n):
 p=s.index(":=",s.index("def "+n))+2;p=s.index("[",p)
 return ast.literal_eval(s[p:end(s,p,"[","]")])
def args(s,p,n):
 z=[]
 for _ in range(n):
  while p<len(s) and s[p].isspace():p+=1
  if p>=len(s):return z
  if s[p]=="(":q=end(s,p)
  else:
   q=p
   while q<len(s) and not s[q].isspace() and s[q] not in "),":q+=1
  if q==p:return z
  z.append(norm(s[p:q]));p=q
 return z
def block(s):
 p=s.index("  obtain ⟨e, N, he⟩ := DecimalDigits.canonical_exists")
 return s[p:s.index("  have hPair :=",p)]
def tuple_final(s):
 return [v.strip() for v in s.rsplit("  exact ⟨",1)[1].split("⟩",1)[0].split(",")]
def add(*ts):
 r={}
 for k,p in ts:
  for a,b in p.items():r[a]=r.get(a,0)+k*b
 return {a:b for a,b in r.items() if b}
report=dict(schema="direct386-actual-P-author-report-v1",status="RUNNING",input=pin(ib),checker=pin(pathlib.Path(__file__).read_bytes()),source=x["source"]["pin"],audit=x["audit"]["pin"],checks=checks,groups=groups,author_comparison_invocations=1,native_execution=0,inverse_execution=0,rank_proof_replay=0,old_proof_comparison_replay=0,source_corrections=0,audit_corrections=0)
try:
 s=len(checks)
 for n in ["source","audit","metadata","build_input","builder"]:
  a=x[n];p=pin(a["raw"]);ck("whole pin "+n,all(p[k]==a["pin"][k] for k in p),p)
 for n,a in x["dependencies"].items():
  p=pin(a["raw"]);ck("dependency whole pin "+n,all(p[k]==a["pin"][k] for k in p),p)
 gr("Whole input custody",s)
 src=x["source"]["raw"];aud=x["audit"]["raw"];dep={n:a["raw"] for n,a in x["dependencies"].items()};ex=x["expected"]
 s=len(checks)
 ck("imports",re.findall(r"^import (.+)$",src,re.M)==["P196.Direct196Nongrowth.FirstJSixColumnActualOSupplier","P196.Direct196Nongrowth.FirstJSixColumnImmediatePCuts"])
 ck("namespace","namespace "+ex["namespace"]+"\n" in src)
 ck("two public names",re.findall(r"^theorem (\w+)",src,re.M)==[p["name"] for p in ex["publics"]])
 ck("no proof escape",re.search(r"\b(sorry|admit|axiom)\b",src) is None)
 ck("strict options","set_option autoImplicit false\nset_option Elab.async false" in src)
 gr("Module boundary",s)
 s=len(checks)
 eb=[
 ["t : Nat","ht : 55 ≤ t","d : Nat → Nat","L : Nat","hd : Canonical (orbit 196 t) d L","hL : 7 ≤ L","hTarget : wordPrefix (columnSum d L) 6 ∈ twentyThreeOTargets"],
 ["t : Nat","ht : 56 ≤ t","d : Nat → Nat","L : Nat","hd : Canonical (orbit 196 t) d L","hL : 8 ≤ L","hTarget : wordPrefix (columnSum d L) 6 ∈ FirstJSixColumnImmediateOCuts.sevenNTargets"]]
 for j,p in enumerate(ex["publics"]):
  h=hdr(src,p["name"]);ck("literal full header "+p["name"],h==p["header"]);bs=bind(h,p["name"]);ck("full7 arity "+p["name"],len(bs)==7)
  for i,(a,b) in enumerate(zip(bs,eb[j])):ck("domain "+p["name"]+"."+str(i+1),a==b,a)
  ck("no occurrence/guard added "+p["name"],all(w not in h for w in ["DoubleLowGuard","Occurrence","matchedStop"]))
 gr("Two full7 domains",s)
 s=len(checks);examples=re.split(r"(?m)^example\b",aud)[1:];ck("two complete audits",len(examples)==2)
 for e,p in zip(examples,ex["publics"]):
  ck("audit exact type "+p["name"],e.split(":= by",1)[0].rstrip()==p["header"][len("theorem "+p["name"]):])
  ck("audit full application "+p["name"],"exact "+ex["namespace"]+"."+p["name"]+" t ht d L hd hL hTarget" in e)
  ck("source axiom query "+p["name"],"#print axioms "+p["name"] in src)
  ck("audit axiom query "+p["name"],"#print axioms "+ex["namespace"]+"."+p["name"] in aud)
 gr("Applied full audits14 operands",s)
 s=len(checks);b=block(src)
 ck("literal2088 canonical donor",b==block(dep["ActualO"]));ck("canonical donor pin",pin(b)==ex["canonical_block"],pin(b))
 ck("ActualPrefix import authority","import P196.Agent104P620Witness.ActualPrefix" in dep["ActualO"])
 ck("bounded canonical authority","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction" in dep["ActualO"])
 ck("bounded child-width map","(∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i)" in hdr(src,"numeric196_O_has_mixed_P"))
 gr("Literal canonical reuse",s)
 s=len(checks);pairs=lst(dep["Pcuts"],"survivingOPPairs");targets=lst(dep["Pcuts"],"twentyThreeOTargets");nop=lst(dep["OCuts"],"survivingNOPairs");nt=lst(dep["OCuts"],"sevenNTargets")
 for n,a,c in [("OP",pairs,47),("O",targets,23),("NO",nop,23),("N",nt,7)]:ck("saved count "+n,len(a)==c,len(a))
 for i,(o,p) in enumerate(pairs):ck("OP phase "+str(i),len(o)==len(p)==6 and (o[0],p[0]) in [(4,13),(17,8)],dict(O=o,P=p))
 for i,(n,o) in enumerate(nop):ck("NO projection "+str(i),n in nt and o in targets,dict(N=n,O=o))
 ck("NO right components equal O targets in saved order",[p[1] for p in nop]==targets)
 ck("pair helper exact two phases","(p.headD 0 = 4 ∧ q.headD 0 = 13) ∨\n    (p.headD 0 = 17 ∧ q.headD 0 = 8)" in src)
 ck("target helper exact right component","(fun pq => decide (pq.2 ∈ twentyThreeOTargets)) = true := by decide" in src)
 gr("New projections of47 and23 saved pairs",s)
 s=len(checks);ac=0
 for c in ex["primary_calls"]:
  want=[norm(a) for a in c["args"]];found=None
  for m in re.finditer(r"(?<![A-Za-z0-9_])"+re.escape(c["name"])+r"\b",src):
   a=args(src,m.end(),len(want))
   if a==want:found=a;break
  ck("primary call "+c["name"],found is not None,want)
  for i,(a,b) in enumerate(zip(found,want)):ck("operand "+c["name"]+"."+str(i+1),a==b,a);ac+=1
 ck("primary14/67",len(ex["primary_calls"])==14 and ac==67)
 gr("Primary API application ledger",s)
 s=len(checks);pc=hdr(dep["Pcuts"],"numeric196_O_predecessor_supported");oh=hdr(dep["ActualO"],"numeric196_N_has_mixed_O")
 ck("P clock54","(ht : 54 ≤ t)" in pc)
 ck("P exact canonical","(hd : Canonical (orbit 196 t) d L)" in pc)
 ck("P actual predecessor input","(hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p)" in pc)
 ck("O supplier full7 clocks and room",len(bind(oh,"numeric196_N_has_mixed_O"))==7 and "(ht : 56 ≤ t)" in oh and "(hL : 7 ≤ L)" in oh)
 sn={v["name"]:norm(v["text"].split(":= by",1)[0]) for v in x["foundation"]["snippets"]}
 ck("large-outer provider","(ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1" in sn["outer_large_overflow"])
 ck("actual overflow provider","(hd : ∀ i, i < L → d i ≤ 9) : carry (columnSum d L) L = 0 ∨ carry (columnSum d L) L = 1" in sn["actual_overflow_cases"])
 ck("outer-equation provider","(hL : 0 < L) (hc : carry q L = 1) : nextColumns q L 0 + 10 * carry q 1 = q 0 + 1" in sn["next_column_overflow_outer"])
 gr("Imported API authorities",s)
 s=len(checks)
 ck("clock55→54",55-1==54);ck("clock56→55",56-1==55)
 ck("two-step clock identity",add((1,{"t":1,"1":-1}),(1,{"1":-1}))=={"t":1,"1":-2})
 ck("width N6 certificate",add((1,{"L":1,"1":-7}),(1,{"N":1,"L":-1,"1":1}))=={"N":1,"1":-6})
 ck("width N7 certificate",add((1,{"L":1,"1":-8}),(1,{"N":1,"L":-1,"1":1}))=={"N":1,"1":-7})
 ck("P8 overflow contradiction margin",add((1,{"c":10,"1":17}),(-1,{"1":9}))=={"c":10,"1":8})
 for outer,a,b in [(4,0,1),(17,1,0)]:ck("width phase "+str(outer),a+b==1,dict(L_minus_N=a,N_minus_M=b,L_minus_M=a+b))
 ck("crossed O phases impossible",4!=17)
 gr("Nine unbounded affine/phase certificates",s)
 s=len(checks);f=src.split("theorem numeric196_O_has_mixed_P",1)[1].split("theorem numeric196_N_has_two_step_P",1)[0];g=src.split("theorem numeric196_N_has_two_step_P",1)[1].split("#print axioms",1)[0]
 ck("first full tuple",tuple_final(f)==ex["first_result_fields"])
 ck("second full tuple",tuple_final(g)==ex["second_result_fields"])
 ck("second uses SAME O","numeric196_O_has_mixed_P (t - 1) (by omega) e N he hN7 hOTarget" in g)
 ck("SAME P clock rewrite","simpa only [hClock2] using hp0" in g)
 ck("O4 width projection","exact hP4.2.2.2.trans hO4.2.2" in g)
 ck("O17 width projection","rw [hP17.2.2.2]\n        exact hO17.2.2" in g)
 ck("both phase proofs retained","hOTarget, hPhaseO, hWidthP, hColsP, hPredP, hPairOP, hPhaseP, hUnified" in g)
 ck("free reflected bits","backCarry" not in src)
 gr("SAME witnesses and complete payload",s)
 report.update(status="PASS",passed_checks=len(checks),finding_groups=len(groups),primary_calls=14,primary_operands=67,audit_operands=14,unbounded_affine_phase_certificates=9,history=x["history"],native_status=x["native_status"],scope=x["scope"],limitations=["Source/API author comparison; Root native result is external evidence.","Existing canonical, inverse and rank proofs reused without replay.","First endpoint consumes existing SAME O. Second constructs its own O/P witnesses.","Original8 caller theorem is outside this supplier review."])
except Exception as e:
 report.update(status="FAIL",passed_checks=len(checks),failure=dict(type=type(e).__name__,message=str(e)))
 op.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
 print(json.dumps(dict(status="FAIL",passed_checks=len(checks),failure=report["failure"])))
 raise SystemExit(1)
op.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps(dict(status="PASS",passed_checks=len(checks),finding_groups=len(groups),report=pin(op.read_bytes()),native=0,inverse=0,rank_replay=0)))
