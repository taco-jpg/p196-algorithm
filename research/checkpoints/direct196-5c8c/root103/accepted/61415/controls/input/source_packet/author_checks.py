#!/usr/bin/env python3
"""Static author checks only: source, complete audits and existing dependency records."""
import pathlib,json,re,hashlib
BASE=pathlib.Path(__file__).resolve().parent
def read(p):return (BASE/p).read_text()
def obj(p):return json.loads(read(p))
def pin(t):
 b=t.encode();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
checks=[]
def test(n,b):checks.append({"name":n,"passed":bool(b)})
def header(s,n):
 m=re.search(r"(?m)^(?:private\s+)?(?:theorem|def)\s+"+re.escape(n)+r"\b",s)
 return s[m.start():s.index(":=",m.start())].strip() if m else None
s=read("source/BSixFourteenFifteenReturn.lean");a=read("audit/BSixFourteenFifteenReturn.full2.audit.lean")
p=obj("dependency_plan.json");apis=obj("api_provenance.json")
test("exact primary source",pin(s)=={"bytes":24739,"sha256":"0238d726b73fae4f100755d6ea4b4de9ca4f3b781f43ce143c5aff05b5e48c3e","git_blob":"87adec89381bc13888e81407c2734066297689f1"})
test("exact primary audit",pin(a)=={"bytes":5787,"sha256":"8d482e2c6977f41da0c2b8cfa7fc6d1733e7942aa6cceec7483a73f480536c4e","git_blob":"75b17518ade17e4ce22b83523ed89c5f1a67a32d"})
names=["previous_fifteen_eight_seven_family","previous_six_fourteen_fifteen"]
defs=["FifteenEightSevenFamilyEarlierAt","SixFourteenFifteenEarlierAt"]
test("exact full2 names",re.findall(r"(?m)^theorem\s+(\w+)",s)==names)
test("exact two predicates",re.findall(r"(?m)^def\s+(\w+)",s)==defs)
test("four new specialized private applications",re.findall(r"(?m)^private theorem\s+(\w+)",s)==["nongrowing_fifteen_eight_seven_family_ports","actual_seven_fourteen_three_impossible","nongrowing_six_fourteen_fifteen_ports","growing_six_fourteen_fifteen_ports"])
for token in [r"\bsorry\b",r"\badmit\b",r"(?m)^axiom\b",r"\bby_contra\b",r"\bnative_decide\b",r"set_option\s+(?:warningAsError|linter\.unusedVariables)\s+false"]:
 test("no prohibited proof token "+token,re.search(token,s) is None)
imports=["Lean","P196.Direct196Overflow.BSixFourteenFourteenReturn","P196.Direct196Overflow.BFifteenEightFamilyReturn"]
test("exact imports",re.findall(r"(?m)^import\s+(.+)$",s)==imports)
test("no13911 or source-only dependency",all("ThirteenNineEleven" not in x for x in imports) and len(p["providers"])==99)
expected=[
"\n    (t n a j : Nat) (d : Nat → Nat) (abit : a<2) (jbit : j<2)\n    (room : 5≤n) (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 3=[15,8+9*a,7+9*j]) :\n    FifteenEightSevenFamilyEarlierAt t n a j d",
"\n    (t n : Nat) (d : Nat → Nat) (room : 4≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 3=[6,14,15]) :\n    SixFourteenFifteenEarlierAt t n d"]
arguments=["t n a j d abit jbit room can head","t n d room can head"]
for n,t,args in zip(names,expected,arguments):
 test("complete entrance scope "+n,header(s,n)=="theorem "+n+t)
 test("literal full audit "+n,"example"+t+" :=\n  "+n+" "+args in a)
for n in names+defs:
 line="#print axioms Direct196Overflow.BSixFourteenFifteenReturn."+n
 test("source print "+n,s.count(line)==1);test("audit print "+n,a.count(line)==1)
for n,key,typ,args in [
 (defs[0],"family_predicate","Nat → Nat → Nat → Nat → (Nat → Nat) → Prop","t n a j d"),
 (defs[1],"main_predicate","Nat → Nat → (Nat → Nat) → Prop","t n d")]:
 fragment=read("fragments/"+key+".txt");body=fragment[fragment.index(":=")+2:].strip()
 test("whole predicate appears "+n,fragment in s)
 test("anonymous signature "+n,"#check ("+n+" : "+typ+")" in a)
 marker=n+" "+args+" =\n  ("
 start=a.index(marker)+len(marker);end=a.index(") := rfl",start)
 test("literal complete body audit "+n,a[start:end].strip()==body)
parts=["header","aliases","raw_family","family_predicate","family_proof","raw_main","main_predicate","main_proof","footer"]
test("exact source fragment assembly","\n".join(read("fragments/"+x+".txt") for x in parts)==s)
test("seven direct private aliases",len(apis["private_aliases"])==7 and s.count("mkPrivateNameCore")==7)
for item in apis["private_aliases"]:
 k="61414" if item["module"].endswith("BSixFourteenFourteenReturn") else "1518"
 donor=read("reference/"+k+"/source.lean")
 test("private API exact "+item["private_name"],header(donor,item["private_name"])==item["exact_header"])
 text='macro "'+item["alias"]+'" : term =>\n  pure (mkIdent (mkPrivateNameCore\n    '+chr(96)+item["module"]+'\n    '+chr(96)+item["namespace"]+"."+item["private_name"]+"))"
 test("private reference exact "+item["private_name"],text in s)
 test("generic helper not copied "+item["private_name"],re.search(r"(?m)^(?:private )?(?:def|theorem)\s+"+re.escape(item["private_name"])+r"\b",s) is None)
for item in apis["public_apis"]:
 m=item["module"]
 if m.endswith("BSixFourteenFourteenReturn"):body=read("reference/61414/source.lean")
 elif m.endswith("BFifteenEightFamilyReturn"):body=read("reference/1518/source.lean")
 else:body=read("reference/api/"+m.split(".")[-1]+".lean")
 test("public API exact "+item["name"],header(body,item["name"])==item["exact_header"])
 test("public visibility "+item["name"],item["exact_header"].startswith("theorem "))
 test("bound source identity "+item["name"],pin(body)["sha256"]==p["providers"][m]["source"]["sha256"])
test("old15815 entrance never used","BFifteenEightFamilyReturn.previous_fifteen_eight_family" not in s)
test("whole377 exact call once",s.count("BSixFourteenFourteenReturn.previous_three_seven_seven")==1)
test("whole7147 exact call once",s.count("BFifteenEightFamilyReturn.previous_seven_fourteen_seven")==1)
test("new family attaches same r","previous_fifteen_eight_seven_family\n      (t-1) R a j r abit jbit roomR5 canR source" in s)
test("whole377 retained as conjunct","BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt (t-1) R r" in read("fragments/main_predicate.txt"))
test("whole7147 retained as conjunct","BFifteenEightFamilyReturn.SevenFourteenSevenEarlierAt (t-1) R r" in read("fragments/family_predicate.txt"))
test("whole newfamily retained on same r","FifteenEightSevenFamilyEarlierAt (t-1) R 0 1 r" in read("fragments/main_predicate.txt"))
test("accepted lower reused","accepted61415SevenFourteenLower 3 s tail" in s)
test("accepted NG317 reused","accepted61415SevenFourteenPair q R adR" in s and "actual_three_large_impossible (t-1) R r" in s)
test("accepted718 reused","BFifteenEightFamilyReturn.actual_seven_eighteen_impossible\n        (t-1) R r (by omega) canR bad" in s)
test("raw growing all four bits kept","wordPrefix q 3=[15,8+9*a,7+9*j]" in s and "∃ a j f : Nat,a<2 ∧ j<2 ∧ f<2" in s)
test("public balances exact new arguments","growing_actual_interior_balance q K 1 6 8 1" in s and "growing_actual_interior_balance q K 2 8 7 a" in s)
test("new family physical far3 is j","carry q 3=a ∧ carry q (K-3)=j" in s)
test("retained15816 far3 is one","have far3 : carry q (R-3)=1 := far3raw.trans j1" in s)
test("raw377 far3 is one","carry q 3=0 ∧ carry q (K-3)=1" in s)
test("no false source151816 head","[15,18,16]" not in s)
test("current width4/5 handled","show n=4 ∨ n=5 by omega" in s and "ad.2.2.2.1 1" in s and "ad.2.2.2.2 2" in s)
test("both retained width6 clashes",s.count("rw [show R-3=3 by omega,low3] at clash")==2)
test("growing final f not fixed","∃ f l c : Nat,f<2 ∧ l<2 ∧ c<2" in s and "SevenColumn.carry 16 f=1" in s)
for key in ["family_proof","main_proof"]:
 b=read("fragments/"+key+".txt")
 test("one current selection "+key,b.count("ZeroGapASecondActual.previous_columns")==1)
for key in ["family_predicate","main_predicate"]:
 body=read("fragments/"+key+".txt")
 for phrase in ["Canonical (orbit 196 (t-1)) r R","Admissible R (columnSum r R)","nextWidth (columnSum r R) R=n",
 "(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)","carry (columnSum r R) 4=l",
 "carry (columnSum r R) (R-4)=c","actualState R (columnSum r R) 4"]:
  test(key+" retains "+phrase,phrase in body)
for phrase in [
 "NoOverflow [15,8,16,columnSum d n 3]","SevenColumn.carry (columnSum r R 3) c=1",
 "carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1",
 "actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩"]:
 test("family retained boundary "+phrase,phrase in read("fragments/family_predicate.txt"))
for phrase in ["NoOverflow [6,14,15,columnSum d n 3]","OverflowTail [14,15,columnSum d n 3]",
 "wordPrefix (columnSum r R) 3=[3,7,7]","wordPrefix (columnSum r R) 3=[15,8,16]",
 "columnSum d n 3=(columnSum r R 3+1)%10+(16+f)%10",
 "actualState R (columnSum r R) 1=⟨1,1,0,5,true⟩","actualState R (columnSum r R) 2=⟨1,0,1,9,true⟩"]:
 test("main retained field "+phrase,phrase in read("fragments/main_predicate.txt"))
base=obj("reference/61414/providers.json");other=obj("reference/1518/providers.json")
for m,row in base["providers"].items():
 test("literal base provider "+m,p["providers"].get(m)==row)
 test("literal parent overlap "+m,other["providers"].get(m)==row)
for key,name in [("61414","BSixFourteenFourteenReturn"),("1518","BFifteenEightFamilyReturn")]:
 m="P196.Direct196Overflow."+name;reg=obj("reference/"+key+"/accepted.json")[m];out=obj("reference/"+key+"/outcome.json")
 test("entire accepted parent "+name,p["providers"][m]["original_accepted_record"]==reg)
 test("original four-action receipt "+name,len(out["actions"])==4 and all(x["exit_code"]==0 and x["status"]=="passed" for x in out["actions"]))
 for label in ["source","audit"]:
  test("accepted identity "+name+label,pin(read("reference/"+key+"/"+label+".lean"))=={k:reg[label][k] for k in ["bytes","sha256","git_blob"]})
 test("existing object metadata only "+name,p["providers"][m]["object"]==reg["object"] and out["object"]["sha256"]==reg["object"]["sha256"])
test("99 providers",len(p["providers"])==99 and p["provider_count"]==99)
test("100 graph nodes",len(p["graph"])==100 and p["graph_count"]==100)
seen=set();visiting=set();ext=set();order=[]
def visit(m):
 if not m.startswith("P196."):ext.add(m);return
 if m in seen:return
 assert m in p["graph"] and m not in visiting
 visiting.add(m)
 for dep in p["graph"][m]:visit(dep)
 visiting.remove(m);seen.add(m);order.append(m)
visit("P196.Direct196Overflow.BSixFourteenFifteenReturn")
test("complete minimal graph",seen==set(p["graph"]) and ext=={"Lean","Std"})
test("exact topological order",order==p["topological_order"])
for m,row in p["providers"].items():test("provider imports "+m,p["graph"][m]==row["imports"])
test("no historical qualification change",p["merge"]["historical_rows_changed"]==0)
test("no native/object/query/replay action",all(p[k]==0 for k in ["new_native_actions","provider_replays","provider_object_reads","provider_restorations","transition_queries"]))
result={"schema":"p196-61415-author-static-checks-v1","status":"AUTHOR_SOURCE_CHECKS_ONLY_NATIVE_PENDING",
 "passed":sum(x["passed"] for x in checks),"failed":sum(not x["passed"] for x in checks),"checks":checks,
 "qualification":"Executed text/API/identity checks only, not independent review or Lean acceptance.",
 "native_actions":0,"transition_queries":0,"provider_replays":0,"object_reads":0}
(BASE/"author_checks.json").write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n")
print(json.dumps({k:result[k] for k in ["status","passed","failed","native_actions","transition_queries","provider_replays","object_reads"]}))
if result["failed"]:
 print(json.dumps([x for x in checks if not x["passed"]],ensure_ascii=False,indent=2));raise SystemExit(1)

