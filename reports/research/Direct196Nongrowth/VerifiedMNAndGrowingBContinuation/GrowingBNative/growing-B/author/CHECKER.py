import json,pathlib,re,hashlib,traceback
B=pathlib.Path("/workspace/scratch/p196-388-NOPQ-compatibility-native-v111/growing-B/author")
x=json.loads((B/"INPUT.json").read_text());checks=[]
def ck(name,ok,detail=None):
 checks.append({"name":name,"pass":bool(ok),"detail":detail})
 if not ok:raise AssertionError(name)
def norm(s):return " ".join(s.split())
def pin(s):
 b=s.encode();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()}
def header(s,name):
 st=s.index("theorem "+name)+len("theorem "+name);return s[st:s.index(" := by",st)]
def names(h):
 ans=[];i=0
 while i<len(h):
  if h[i].isspace():i+=1;continue
  if h[i]==":":return ans
  if h[i] not in "({":raise ValueError("binder opener "+h[i:i+50])
  op=h[i];cl=")" if op=="(" else "}";d=1;j=i+1
  while d:
   if h[j]==op:d+=1
   if h[j]==cl:d-=1
   j+=1
  ans+=h[i+1:j-1].split(":",1)[0].split();i=j
 raise ValueError("no result colon")
def terms(s,marker,n):
 i=s.index(marker)+len(marker);out=[]
 for _ in range(n):
  while s[i].isspace():i+=1
  j=i
  if s[i] in "({[":
   stack=[{"(":")","{":"}","[":"]"}[s[i]]];i+=1
   while stack:
    if s[i] in "({[":stack.append({"(":")","{":"}","[":"]"}[s[i]])
    elif s[i]==stack[-1]:stack.pop()
    i+=1
  else:
   while i<len(s) and not s[i].isspace():i+=1
  out.append(norm(s[j:i]))
 return out
findings=[
 "Source-only full12/full24 author comparison; actual Lean acceptance is separate.",
 "The accepted offset-ten scalar is reused through its exact14 operands.",
 "The old full19 profile is preserved as a whole conjunct.",
 "Only one new finite implication over85 saved P/Q pairs is checked; no inverse is called.",
 "B has20 saved pair occurrences:18 growing-Q candidates and2 nongrowing candidates.",
 "The new high-output relation removes the eight growing-Q candidates ending in9.",
 "The remaining ten saved growing-Q prefixes ending0 are not asserted actually reachable.",
 "P6=10 reduces the retained nine profiles to two correlations with beta free.",
 "Following Q8 and O8 reflected bits are not assigned.",
 "The previously verified physical beta0 example remains compatible and is not actual196.",
 "The25 accepted dependency modules are copy-only; no provider or old theorem execution.",
 "The original300-second family retains48.19417126697954 seconds charged; no reset."
]
try:
 s=x["source"];a=x["audit"]
 for k in ["source","audit"]:ck(k+" exact frozen pin",pin(x[k])==x["pins"][k])
 ck("exact selected source9079",len(s.encode())==9079)
 ck("no proof placeholder",not re.search(r"\b(sorry|admit|axiom)\b",s))
 pubs=re.findall(r"^theorem ([A-Za-z0-9_]+)",s,re.M)
 ck("two public endpoints",pubs==["matched_zero_nine_high_output","retained_B_growing_Q_sixth_profiles"])
 expected=[
 ["q","N","i","h","hq","hi0","hi","hg","hPrevious","hLow","hBackPrevious","hHigh"],
 ["q","p","o","n","m","N","hq","hp","ho","hn","hN","hQGrow","hPZero","hOGrow","hNZero","hQP","hPO","hON","hNM","hPQ","hOP","hNO","hMN","hB"]]
 starts=[m.end() for m in re.finditer(r"^example\b",a,re.M)]
 ck("two full applied examples",len(starts)==2)
 for idx,name in enumerate(pubs):
  h=header(s,name);bn=names(h);ck(name+" exact binder order",bn==expected[idx],bn)
  ah=a[starts[idx]:a.index(" := by",starts[idx])]
  ck(name+" audit literal full type",norm(h)==norm(ah))
  ck(name+" full applied operands",terms(a,"exact "+name,len(bn))==bn)
  ck(name+" fully qualified query",a.count("#print axioms P196.Direct196Nongrowth.NOPQGrowingBCompatibility."+name)==1)
 ck("scalar source exact eaee",pin(x["scalar"])["git_blob"]=="eaee38ac4b15fbfbaf97c665bfd0b861c2725f6b")
 ck("scalar actual three-stage result",x["scalar_result"]["status"]=="THREEPASS_EXACT_SELECTED_TARGET" and len(x["scalar_result"]["stages"])==3 and all(z["status"]=="PASS" for z in x["scalar_result"]["stages"]))
 ck("scalar full14",len(names(header(x["scalar"],"one_eleven_scalar")))==14)
 calls=[
 ("have hScalar := one_eleven_scalar",["(q i)","(carry q (N - i))","(carry q (N - 1 - i))","(carry q (i + 1))","h","(output q i)","(hq.2.2.1 i hi)","hBackBit","hAfterBit","hBackLow","hBackHigh","hNormalized","hColumn","hOutput"]),
 ("have hOld := retained_B_sixth_profiles",["p","o","n","m","(N + 1)","hp","ho","hn","(by omega)","hPZero","hOGrow","hNZero","hPO","hON","hNM","hOP","hNO","hMN","hB"]),
 ("have hQData := matched_zero_nine_high_output",["q","N","6","(carry q 6)","hq","(by decide)","hN","hQGrow","hMatched.1","rfl","(by simpa only [hBefore6] using hMatched.2)","(by rw [hQP 6 (by omega)]; exact hHigh)"])]
 for marker,want in calls:
  got=terms(s,marker,len(want))
  for j,(u,v) in enumerate(zip(got,want)):ck(marker.split(":=")[-1].strip()+" operand"+str(j+1),u==norm(v),u)
 ck("old full19 exact interface",len(names(header(x["old_table"],"retained_B_sixth_profiles")))==19)
 ck("old profile retained", "exact ⟨hOld, hQ5, hQ6" in s)
 block=x["Qcut"].split("def survivingPQPairs : List (Word × Word) :=",1)[1].split("def excludedQ",1)[0]
 pairs=[(list(map(int,p.split(","))),list(map(int,q.split(",")))) for p,q in re.findall(r"\(\[([0-9,]+)\], \[([0-9,]+)\]\)",block)]
 ck("85 saved P/Q pairs",len(pairs)==85,len(pairs))
 Bword=[8,14,13,9,4,2];brows=[q for p,q in pairs if p==Bword]
 ck("20 B pair occurrences",len(brows)==20,len(brows))
 ck("new finite implication",all(q[0]==4 or (q[4]==2 and q[5]==0) or (q[4]==11 and q[5] in [0,9]) for q in brows))
 grows=[q for q in brows if q[0]==17]
 ck("18 growing B prefixes",len(grows)==18)
 ck("eight excluded ninth-ending prefixes",sum(q[5]==9 for q in grows)==8)
 ck("ten zero-ending prefixes remain",sum(q[5]==0 for q in grows)==10)
 ck("only one new kernel table check",s.count("decide +kernel")==1)
 ck("no inverse invocation",not re.search(r"\b(prefixPredecessors|fastPrefixPredecessors)\b",s))
 ck("old nine profiles literal binding","NineProfiles (p 6) (o 6) (n 6) (carry p (N + 1 - 7)) (carry o 7)" in s)
 ck("beta correlation stays symbolic","o 6 = carry p (N + 1 - 7)" in s and "n 6 = 5 + carry p (N + 1 - 7)" in s)
 ck("next Q reflected index7", "carry q (N - 7) = 1" in s)
 ck("no Q8 assignment","carry q (N - 8)" not in s)
 ck("only strict current room",names(header(s,pubs[1])).count("hN")==1 and "(hN : 6 < N)" in s)
 ck("no guard premise","DoubleLowGuard" not in s)
 ck("physical example survives",x["physical_example"]=={"P6":10,"O6":0,"N6":5,"Q5":0,"Q6":9,"beta":0,"actual196":False})
 ni=x["native_input"];ck("25 copied dependency modules",len(ni["closure"]["rows"])==25)
 ck("unchanged cumulative charge",ni["prior_native_authority"]["charged_active_seconds"]==48.19417126697954)
 ck("no allowance reset",ni["bounds"]=={"cumulative_active_seconds":251.80582873302046,"replay_seconds":120})
 ck("current precise claim",ni["claim"]["task"]=="p196-root370-NOPQ-growing-B-sixth-contraction" and ni["claim"]["operator"]==388 and ni["claim"]["holder"]==370)
 status="PASS";error=None
except Exception as exc:status="FAIL";error=repr(exc)
report={"schema":"support388-NOPQ-growing-B-author-report-v1","status":status,"checks":len(checks),"findings":findings,"records":checks,"error":error,"source_native_status_at_author":"UNCOMPILED","inverse_calls":0,"rank_calls":0,"old_proof_calls":0,"author_comparison":1}
with (B/"REPORT.json").open("x") as f:json.dump(report,f,ensure_ascii=False,indent=2);f.write(chr(10))
print(json.dumps({"status":status,"checks":len(checks),"findings":len(findings),"error":error}))
raise SystemExit(0 if status=="PASS" else 1)
