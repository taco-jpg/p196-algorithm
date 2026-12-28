from pathlib import Path
import hashlib,json,re,shutil
ROOT=Path(__file__).resolve().parent
def pin(b):
 if isinstance(b,str): b=b.encode()
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def read(p): return (ROOT/p).read_text()
def js(p): return json.loads(read(p))
def save(p,v):
 t=json.dumps(v,ensure_ascii=False,indent=2)+"\n"
 (ROOT/p).parent.mkdir(parents=True,exist_ok=True);(ROOT/p).write_text(t)
 return pin(t)
a=js("COMPLETE_API.json"); olda=js("history/COMPLETE_API.original.json"); inv=js("WHOLE_INVERSE.json")
old=inv["original_source"]; cur=inv["current_source"]; r=inv["regions"][0];off=r["char_offset"]
checks=[]
def ck(n,v): checks.append({"name":n,"pass":bool(v)})
ck("original whole",pin(old)==inv["before"])
ck("current whole",pin(cur)==inv["after"])
ck("local current whole",read("source/P196/W20ScalarT240/Terminal0SixTenFifth.lean")==cur)
ck("forward inverse",old[:off]+r["after"]+old[off+len(r["before"]):]==cur)
ck("reverse inverse",cur[:off]+r["before"]+cur[off+len(r["after"]):]==old)
for pattern in [r"^import .*$",r"^set_option .*$",r"^#print axioms .*$"]:
 ck(pattern,re.findall(pattern,old,re.M)==re.findall(pattern,cur,re.M))
ck("no holes",not re.search(r"\b(sorry|admit|axiom)\b",cur))
for row in a["own"]:
 p=next(x for x in olda["own"] if x["module"]==row["module"] and x["name"]==row["name"])
 ck(row["qualified_name"]+" exact type",row["type"]==p["type"])
 ck(row["qualified_name"]+" exact separator",row["separator"]==p["separator"])
 expected=p["body"].replace(r["before"],r["after"]) if row["name"]=="caps_base_173610_low_fifth_profile" else p["body"]
 ck(row["qualified_name"]+" exact proof delta",row["body"]==expected)
for row in a["own"]+a["called"]:
 s=next(x for x in a["whole_sources"] if x["pin"]["git_blob"]==row["source"]["git_blob"]);t=s["source_text"];sp=row["span"]
 ck(row["qualified_name"]+" complete source",pin(t)==s["pin"])
 ck(row["qualified_name"]+" source pin",s["pin"]==row["source"])
 ck(row["qualified_name"]+" full character interval",t[sp["char_start"]:sp["char_end"]]==row["full"])
 ck(row["qualified_name"]+" full byte interval",t.encode()[sp["byte_start"]:sp["byte_end"]].decode()==row["full"])
 for f in ["full","type","body"]: ck(row["qualified_name"]+" "+f+" identity",pin(row[f])==row[f+"_pin"])
report={"schema":"p196-six-ten-cast-independent-local-readback-v1","status":"PASS" if all(x["pass"] for x in checks) else "FAIL","checks":checks,"pass_checks":sum(x["pass"] for x in checks),"fail_checks":sum(not x["pass"] for x in checks)}
save("LOCAL_READBACK.json",report)
assert report["fail_checks"]==0,report
print(json.dumps({"source":inv["after"],"pass_checks":report["pass_checks"],"fail_checks":report["fail_checks"]}))
