#!/usr/bin/env python3
"""Independent source/API/DATA review; no native Lean execution or model search."""
from pathlib import Path
import json,hashlib,re,sys
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def norm(s):return re.sub(r"\s+","",s)
def head(s,name,private=False):
 m=re.search(r"(?m)^"+("private " if private else "")+r"theorem "+re.escape(name)+r"\b",s);assert m,name
 end=re.search(r":=\s*by\b",s[m.end():]);assert end,name
 return s[m.start():m.end()+end.start()].rstrip()
def names(t):
 t=t[t.index("\n"):];i=0;out=[]
 while True:
  while i<len(t) and t[i].isspace():i+=1
  if i==len(t) or t[i]!="(":break
  start=i;depth=0
  while i<len(t):
   if t[i]=="(":depth+=1
   if t[i]==")":
    depth-=1
    if depth==0:i+=1;break
   i+=1
  out.extend(t[start+1:i-1].split(":",1)[0].split())
 return out
D=json.loads(Path(sys.argv[1]).read_bytes());P=json.loads(D["packet"]);S=D["source"];A=D["audit"];M=json.loads(D["metadata"]);F=D["foundation"]
checks=[]
def ck(name,p,e=None):
 assert p,name
 r={"name":name,"status":"PASS"}
 if e is not None:r["evidence"]=e
 checks.append(r)
def bind(name,p,w):
 for k in ["bytes","sha256","git_blob"]:
  if k in w:ck(name+" "+k,p[k]==w[k],p[k])
bind("Genuine source packet",pin(D["packet"]),{"bytes":17675,"sha256":"27805c528e4744670b2468a60af97651625a462268cf373e2ecf53b86a8cc0ec","git_blob":"c06444fea56d993a294b42e1187d1ba140c9a832"})
ck("Six complete payload files",len(P["files"])==6)
for item in P["files"]:bind("Payload "+item["path"],pin(item["content"]),item)
files={x["path"]:x["content"] for x in P["files"]}
ck("Exact local source",S==files[P["source_path"]])
ck("Exact local audit",A==files[P["audit_path"]])
ck("Exact local metadata",D["metadata"]==files["ENDPOINTS.json"])
ck("Exact author DATA",D["author"]==files["AUTHOR_CHECKS.json"])
bind("Frozen source",pin(S),{"bytes":3682,"sha256":"9605eb380ba7880d549bc56694d7e86af4f57a7fe1dd147fb5e291eb850b6996","git_blob":"bc330ea01ab380d3700bb34ad24899c59cf96df8"})
bind("Frozen audit",pin(A),{"bytes":879,"sha256":"903730993d749360dce6c57cb20ec15017aa6757f272e45e91a2de8c301a74e4","git_blob":"66a8166049d74ad485c96f1e16e39fb167026b33"})
bind("Accepted exact Foundation",pin(F),{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"})
module="P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor";endpoint="growing_seventeen_zero_predecessor";fq=module+"."+endpoint
header=head(S,endpoint);params=header[len("theorem "+endpoint):]
args=["f","a","F","A","v","hf","hAF","hfg","hfa","hRoom","hSeventeen","hZero"]
example="example"+params+" := by\n  exact "+fq+" "+" ".join(args)+"\n"
audit="import "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap\nset_option autoImplicit false\nset_option Elab.async false\n\n"+example+"\n#print axioms "+fq+"\n"
ck("Exact full12 public binders",names(header)==args)
ck("Exact literal full audit independently reconstructed",A==audit)
ep=M["endpoints"][0]
ck("Complete metadata full header",ep["complete_public_header"]==header)
ck("Complete metadata literal audit",ep["complete_literal_audit"]==example)
ck("Metadata12 argument names",ep["argument_count"]==12 and ep["argument_names"]==args)
ck("One complete public endpoint",P["endpoint_count"]==1 and P["argument_counts"]==[12] and re.findall(r"(?m)^theorem (\w+)",S)==[endpoint])
ck("One narrow private scalar",re.findall(r"(?m)^private theorem (\w+)",S)==["seventeen_zero_carries"])
ck("Only Foundation import",re.findall(r"(?m)^import (.+)$",S)==["P196.Foundations.LychrelDigitSums"])
ck("Namespace and exact axiom queries",("namespace "+module) in S and re.findall(r"(?m)^#print axioms (.+)$",S)==[endpoint] and re.findall(r"(?m)^#print axioms (.+)$",A)==[fq])
ck("Strict source options retained",all(x in S for x in ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]))
clean=re.sub(r"/-.*?-/","",S,flags=re.S)
ck("No holes/custom axioms/unsafe/native decider",not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",clean))
ck("No a(v)=11 premise or equivalent guard","a v" not in header and "11" not in header)
ck("No assumed predecessor triple or carries",all(x not in params.split(" :\n    f v=7")[0] for x in ["f v=7","f (v+1)=9","backCarry","carry f (v+1)"]))
ck("No additional admissibility on a","Admissible A a" not in header)
ck("All nine conclusion clauses explicit",norm(header.split(" :\n")[-1])==norm("f v=7 ∧ f (v+1)=9 ∧ f (v+2)=10 ∧ carry f (v+1)=0 ∧ carry f (v+2)=0 ∧ carry f (v+3)=1 ∧ backCarry f F v=0 ∧ backCarry f F (v+1)=1 ∧ backCarry f F (v+2)=1"))
api={
 "column_equation":"theorem column_equation (q : Nat → Nat) (i : Nat) :\n    output q i + 10 * carry q (i + 1) = q i + carry q i",
 "carry_bounded":"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
 "output_bounded":"theorem output_bounded (q : Nat → Nat) (i : Nat) : output q i ≤ 9",
 "folded_emission_overflow":"theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)",
 "back_column_equation":"theorem back_column_equation (q : Nat → Nat) (L i : Nat)\n    (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L) :\n    backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)",
 "backCarry_bounded":"theorem backCarry_bounded (q : Nat → Nat) (L i : Nat)\n    (hq : ∀ j, j < L → q j ≤ 18) : backCarry q L i ≤ 1",
 "next_zero_overflow":"theorem next_zero_overflow (q : Nat → Nat) (L i : Nat)\n    (hL : 0 < L) (hc : carry q L = 1) (hi : i < L + 1)\n    (hz : nextColumns q L i = 0) :\n    0 < i ∧ i < L ∧ output q i = 0 ∧ backOutput q L (i - 1) = 0"
}
for name,h in api.items():ck("Exact accepted API "+name,norm(head(F,name))==norm(h))
for text in [
 "def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)",
 "def backOutput (q : Nat → Nat) (L i : Nat) : Nat := output q (L - 1 - i)",
 "def extended (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L then output q i else carry q L",
 "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"
]:ck("Exact Foundation definition "+text.split()[1],norm(text) in norm(F))
source_spans=[
 "(hfa (v+2) hRoom).trans hZero",
 "next_zero_overflow f F (v+2) hf.1 hfg hRoomF hZeroNext",
 "have hs : v+2<F := hZeroDigits.2.1",
 "have hBackZero := hZeroDigits.2.2.2\n  change backOutput f F (v+1)=0 at hBackZero",
 "have hIndex : F-(v+1)=F-1-v := by omega",
 "have hDelayed : extended f F (F-(v+1))=backOutput f F v",
 "folded_emission_overflow f F (v+1) hp hfg",
 "rw [hfa (v+1) hpA,hSeventeen,hDelayed] at hEmit",
 "back_column_equation f F (v+1) hf.2.2.2.1 hp",
 "rw [hBackZero] at hBackP",
 "(output_bounded f (v+1)) (output_bounded f (F-1-v))",
 "(carry_bounded f F hf.2.2.1 (v+1) (Nat.le_of_lt hp))",
 "(backCarry_bounded f F (v+1) hf.2.2.1)",
 "(backCarry_bounded f F (v+2) hf.2.2.1) hBalance hEmit.symm",
 "back_column_equation f F v hf.2.2.2.1 hv",
 "back_column_equation f F (v+2) hf.2.2.2.1 hs",
 "carry_bounded f F hf.2.2.1 (v+3) (by omega)",
 "have hZeroOutput : output f (v+2)=0 := hZeroDigits.2.2.1",
 "exact ⟨hSeven.1,hFNine,hTen.1,hLowZero,hNextLowZero,hTen.2,\n    hSeven.2,hBackOne,hNextBackOne⟩"
]
for i,x in enumerate(source_spans):ck("Actual-index API/constructor binding "+str(i+1),x in S)
# Exact universal linear certificates. Every inequality is represented as a
# nonnegative affine polynomial. Equalities may enter with either sign.
def pol(**x):return {k:v for k,v in x.items() if v}
def combine(terms):
 out={}
 for c,p in terms:
  for k,v in p.items():out[k]=out.get(k,0)+c*v
 return {k:v for k,v in out.items() if v}
certs=[]
def cert(name,target,ineq,eq):
 ck("Certificate nonnegative multipliers "+name,all(c>=0 for c,_ in ineq))
 got=combine(ineq+eq);ck("Exact universal linear identity "+name,got==target,{"target":target,"combination":got})
 certs.append({"name":name,"target_nonnegative":target,"inequality_terms":ineq,"equality_terms":eq})
d9=pol(C=9,d=-1);b9=pol(C=9,e=-1);l1=pol(C=1,l=-1);b1=pol(C=1,b=-1);c1=pol(C=1,c=-1)
mid=pol(d=1,e=1,C=-17);bal=pol(d=1,n=10,c=1,b=-10,l=-1)
d8=pol(d=1,C=-8)
cert("digit at least eight",d8,[(1,b9)],[(1,mid)])
nBound=pol(C=3,n=-10)
cert("nextLow at most floor three tenths",nBound,[(10,b1),(1,l1),(1,d8),(1,pol(c=1))],[(-1,bal)])
ck("Natural integer cut nextLow zero",3//10==0)
bal0=pol(d=1,c=1,b=-10,l=-1)
cert("back at least ceil seven tenths",pol(b=10,C=-7),[(1,d8),(1,pol(c=1)),(1,l1)],[(-1,bal0)])
ck("Natural integer cut back one",(7+9)//10==1)
bal1=pol(d=1,c=1,l=-1,C=-10)
cert("low at most zero",pol(l=-1),[(1,d9),(1,c1)],[(1,bal1)])
ck("Natural zero sandwich low zero",combine([(1,pol(l=-1)),(1,pol(l=1))])=={})
bal2=pol(d=1,c=1,C=-10)
cert("digit at least nine",pol(d=1,C=-9),[(1,c1)],[(1,bal2)])
ck("Digit equals nine by two bounds",combine([(1,d9),(1,pol(d=1,C=-9))])=={})
ck("nextBack one and previousBack eight substitutions",9+1==10 and 9+8==17)
lowv=pol(o=1,x=-1,l0=-1);backv=pol(C=7,b0=10,x=-1)
cert("preceding coefficient at most nine",pol(C=9,x=-1),[(1,pol(C=9,o=-1)),(1,pol(l0=1))],[(1,lowv)])
cert("preceding reflected carry zero cut",pol(C=2,b0=-10),[(1,pol(C=9,x=-1))],[(-1,backv)])
ck("Natural preceding back zero and coefficient seven",2//10==0 and 7+10*0==7)
lows=pol(n3=10,z=-1);backs=pol(bo=1,C=10,z=-1,b3=-1)
cert("following coefficient at least nine",pol(z=1,C=-9),[(1,pol(bo=1)),(1,pol(C=1,b3=-1))],[(-1,backs)])
cert("following low at least ceil nine tenths",pol(n3=10,C=-9),[(1,pol(z=1,C=-9))],[(1,lows)])
ck("Natural following low one and coefficient ten",(9+9)//10==1 and 10*1==10)
# Check only the author's four supplied local rows; no enumeration is rerun.
author=json.loads(D["author"]);rows=author["matching_models"]
ck("Author census historical only",author["models_checked"]==27436 and len(rows)==4)
ck("Exactly four supplied free-boundary combinations",{(x["low"][0],x["back"][3]) for x in rows}=={(0,0),(0,1),(1,0),(1,1)})
for i,r in enumerate(rows):
 x,y,z=r["f"];l0,l1_,l2,l3=r["low"];b0,b1_,b2,b3=r["back"]
 ck("Supplied row triple/carries "+str(i),(x,y,z,l1_,l2,l3,b0,b1_,b2)==(7,9,10,0,0,1,0,1,1))
 ck("Supplied actual forward carries "+str(i),((x+l0)//10,(y+l1_)//10,(z+l2)//10)==(l1_,l2,l3))
 ck("Supplied actual reflected carries "+str(i),((x+b1_)//10,(y+b2)//10,(z+b3)//10)==(b0,b1_,b2))
 ck("Supplied adjacent actual emissions "+str(i),(y+l1_)%10+(x+b1_)%10==17 and (z+l2)%10+(y+b2)%10==0)
findings=[
 "The universal claim is sound without a value for a(v). It uses only a(v+1)=17 and a(v+2)=0 in the same actual growing predecessor transition.",
 "The accepted zero-overflow endpoint gives v+2<F, forward output at v+2 equal to zero, and delayed reflected output at v+1 equal to zero; this excludes the endpoint collision internally.",
 "The delayed reflected index in the middle emission is F-(v+1)=F-1-v, so the preceding backOutput is at v, not v+1. The source keeps that shift exact.",
 "Forward/backward column equations at v+1 give digit+10*nextLow+nextBack=10*back+low, while the middle17 emission gives digit+previousBack=17.",
 "The independent affine certificates prove the private scalar universally: digit>=8 forces nextLow0, then back1, low0, digit9, nextBack1 and previousBack8. No missing upper bound on nextLow is required.",
 "The middle forward column equation then fixes f(v+1)=9.",
 "At v, backOutput8 and inner backCarry1 give f(v)=7+10*backCarry(v). Forward output<=9 with nextLow0 implies f(v)<=9, hence backCarry(v)=0 and f(v)=7.",
 "At v+2, output0 and incoming low0 give f(v+2)=10*carry(v+3). The reflected equation and next reflected carry<=1 give f(v+2)>=9; carry(v+3)<=1 fixes coefficient10 and carry1.",
 "All three strict F index bounds and v+3<=F are derived from the original room and the accepted zero theorem. No new room premise is present.",
 "hf.1, hf.2.2.1 and hf.2.2.2.1 supply the exact Foundation positive-width, coefficient-bound and symmetry premises. No separate admissibility of a is needed.",
 "The public12 input list, full9-clause result and 879-byte imported audit are exact; the audit has no omitted ancestor field, extra premise or selected witness.",
 "The four author-supplied local carry rows were checked against actual recurrence equations. The27436-tuple author census was not rerun or expanded; scalar feasibility is not global orbit occurrence.",
 "This review grants source/API/mathematical approval only. Native compile, official same-object replay and complete audit remain pending Root execution.",
 "No actual196 conclusion, global contradiction, branch elimination or existence of this predecessor pattern is claimed.",
 "The actual older-history consumer is outside this packet. Its use must bind the same f,a,F,A witnesses and derive the stated room; this review adds no whole-parent wrapper."
]
R={"schema":"p196-growing-seventeen-zero-independent-source-review-v1","status":"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING","reviewer":"/root/direct196_frontier","source_author":"/root","check_count":len(checks),"finding_count":len(findings),"checks":checks,"findings":findings,"packet":pin(D["packet"]),"source":pin(S),"audit":pin(A),"foundation":pin(F),"module":module,"endpoint":fq,"argument_count":12,"complete_public_header":header,"complete_literal_audit":example,"linear_certificates":certs,"scope":{"public_endpoints":1,"source_changes":0,"reviewer_native":0,"provider_original_fetch":0,"ref_mutations":0,"new_assignment_searches":0,"supplied_rows_checked":4},"inputs":pin(Path(sys.argv[1]).read_bytes())}
out=(json.dumps(R,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
with Path(sys.argv[2]).open("xb") as f:f.write(out)
print(json.dumps({"status":R["status"],"checks":len(checks),"findings":len(findings),"report":pin(out)}))

