from pathlib import Path
import re,json,hashlib
ROOT=Path(__file__).resolve().parent
s=(ROOT/"BSixFourteenFifteenFourth.lean").read_text()
ns="Direct196Overflow.BSixFourteenFifteenFourth"
def pin(t):
 b=t.encode();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
opens=s[s.index("open Lychrel196"):s.index("open Lean in")]
audit="import P196."+ns+"\n\n"+opens+"open "+ns+"\n\n"
public=[]
for m in re.finditer(r"^theorem ([A-Za-z0-9_]+)\b",s,re.M):
 name=m.group(1);end=s.index(":= by",m.end())
 header=s[m.end():end].strip()
 args=[]
 for b in re.finditer(r"\(([A-Za-z0-9_ ]+)\s*:",header):
  args+=b.group(1).strip().split()
 expected={"sixteen_sixteen_nine_fourth_ne_eighteen_of_history":["t","n","d","h"],
 "actual_sixteen_sixteen_nine_eighteen_impossible":["t","n","d","room","can","head"],
 "refine_seven_fourteen_seven_far_one":["t","n","d","h","lowZero","farOne"],
 "refine_fifteen_eight_seven_fourth":["t","n","a","j","d","h"],
 "six_fourteen_fifteen_fourth_le_nine_of_history":["t","n","d","h"],
 "previous_six_fourteen_fifteen_fourth":["t","n","d","room","can","head"]}[name]
 assert args==expected,(name,args)
 audit+="example "+header+" :=\n  "+ns+"."+name+" "+" ".join(args)+"\n\n"
 public.append({"name":ns+"."+name,"full_header":header,"pin":pin(header),"arguments":args})
defs=[]
for name,params,arrow in [
 ("SevenFourteenSevenFourthAt","t n d","Nat → Nat → (Nat → Nat) → Prop"),
 ("FifteenEightSevenFourthAt","t n a j d","Nat → Nat → Nat → Nat → (Nat → Nat) → Prop")]:
 start=s.index("def "+name)
 end=re.search(r"^(?:theorem|private theorem|/--)",s[start+1:],re.M)
 block=s[start:start+1+end.start()].rstrip()
 signature,body=block[len("def "+name):].split(": Prop :=",1)
 signature=signature.strip();body=body.strip()
 audit+="example "+signature+" :\n    "+ns+"."+name+" "+params+" =\n    ("+body+") := rfl\n\n"
 audit+="#check ("+ns+"."+name+" : "+arrow+")\n\n"
 defs.append({"name":ns+"."+name,"signature":signature,"full_body":body,"pin":pin(body),"arrow":arrow})
for x in public+defs:audit+="#print axioms "+x["name"]+"\n"
(ROOT/"BSixFourteenFifteenFourth.full6.audit.lean").write_text(audit)
(ROOT/"public_types.json").write_text(json.dumps({"theorems":public,"definitions":defs,"full_theorem_count":6,"definition_body_count":2,"axiom_endpoint_count":8},indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"audit":pin(audit),"full_theorems":len(public),"complete_definitions":len(defs)},indent=2))

