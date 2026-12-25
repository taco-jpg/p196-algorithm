#!/usr/bin/env python3
"""Static source/API/copy/audit checks; no Lean invocation or state enumeration."""
import hashlib,json,re,shutil,subprocess,sys,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
read=lambda n:(root/n).read_text(encoding="utf-8")
source=read("ElevenSixFourteenIncomingFiveFourThirteen.lean.txt")
audit=read("ImportedAudit.lean.txt")
metadata=json.loads(read("ENDPOINTS.json"))
construction=json.loads(read("CONSTRUCTION.json"))
provenance=json.loads(read("PROVENANCE.json"))
parent=read("context/FiveFourTwelve.lean.txt")
parent_metadata=json.loads(read("context/FiveFourTwelveEndpoints.json"))
parts=construction["source_parts"]
checks=[]
def check(name,value):
 checks.append({"name":name,"pass":bool(value)})
 if not value: raise AssertionError(name)
def pin(raw):
 data=raw.encode()
 return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(data))+"\0").encode()+data).hexdigest()}
def header(raw,name):
 start=raw.index("theorem "+name+"\n")
 end=raw.index(":= by\n",start)
 full=raw[start:end].rstrip()
 rest=full[len("theorem "+name+"\n"):]
 parameters,conclusion=rest.split(" :\n",1)
 return full,parameters,conclusion
module=construction["module"]; name=construction["name"]
current_header,current_parameters,current_conclusion=header(source,name)
parent_header,parent_parameters,parent_conclusion=header(parent,construction["parent_name"])
check("source reproduces from every construction part","".join(parts)==source)
check("metadata matches construction exactly",metadata==construction["metadata"])
check("source pin matches provenance",pin(source)==provenance["source_pins"]["source"])
check("audit pin matches provenance",pin(audit)==provenance["source_pins"]["audit"])
check("metadata pin matches provenance",pin(read("ENDPOINTS.json"))==provenance["source_pins"]["metadata"])
check("parent complete source is exact",pin(parent)==provenance["parent"]["source_pin"])
check("parent complete audit is exact",pin(read("context/FiveFourTwelveAudit.lean.txt"))==provenance["parent"]["audit_pin"])
check("parent complete metadata is exact",pin(read("context/FiveFourTwelveEndpoints.json"))==provenance["parent"]["metadata_pin"])
check("sole direct project import is the preserved parent",re.findall(r"^import (.+)$",source,re.M)==[construction["parent_module"]])
check("one intended public endpoint",metadata["endpoints"]==[module+"."+name])
check("one public theorem declaration",re.findall(r"^theorem (\w+)",source,re.M)==[name])
check("all original public parameters byte-identical",current_parameters==parent_parameters==construction["parent_parameters"])
check("entire parent conclusion is the first conjunct",current_conclusion.startswith("    (\n"+parent_conclusion+"\n    ) ∧ (\n"))
check("stored parent conclusion is exact",construction["parent_conclusion"]==parent_conclusion)
check("full parent audit type matches its source header",parent_metadata["type_examples"][0].startswith(parent_header.replace("theorem "+construction["parent_name"],"example",1)+" :="))
check("one explicit complete audit example",len(metadata["type_examples"])==1 and metadata["type_examples"][0].startswith(current_header.replace("theorem "+name,"example",1)+" :="))
check("example has terminal LF",metadata["type_examples"][0].endswith("\n"))
check("batched audit enum",metadata["audit_layout"]=="batched")
prints=["#print axioms "+e for e in metadata["endpoints"]]
native=metadata["audit_header"]+"\n".join(metadata["type_examples"])+"\n"+"\n".join(prints)+"\n"
canonical=metadata["audit_header"]+"\n\n".join(x.rstrip() for x in metadata["type_examples"])+"\n\n"+"\n".join(prints)+"\n"
check("native renderer exactly reproduces audit",audit==native)
check("canonical renderer exactly reproduces audit",audit==canonical)
check("exact source axiom print",re.findall(r"^#print axioms (.+)$",source,re.M)==metadata["endpoints"])
check("exact audit axiom print",re.findall(r"^#print axioms (.+)$",audit,re.M)==metadata["endpoints"])
for entry,index in zip(provenance["copied_helpers"],[1,2,3]):
 check(entry["name"]+" copied identity exact",pin(parts[index])==entry["pin"])
 check(entry["name"]+" exact text occurs in original parent",parts[index].rstrip() in parent)
check("no unresolved proof escape",not re.search(r"\b(sorry|sorryAx|admit|native_decide|unsafe)\b",source))
check("no extra axiom declaration",not re.search(r"^\s*axiom\s",source,re.M))
check("no unrelated tactic import",not re.search(r"^import (Mathlib|Lean)",source,re.M))
check("deterministic options retained",all(x in source for x in ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]))
check("public parent endpoint call is exact",construction["parent_module"].split(".")[-1]+"."+construction["parent_name"]+"\n    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal" in parts[10])
check("proof retains whole parent before extension","refine ⟨hparent,?_⟩" in parts[10])
check("new case condition is Q11four","Q 5 = 16 → u 10 = 5 → Q 11 = 4 →" in current_conclusion)
check("current U13 bound appears before supplied predecessor profile","u 13 ≤ u 12+5 ∧\n    (∀ (f a e" in current_conclusion)
check("same canonical time offsets are retained",all(x in current_conclusion for x in ["Canonical (orbit 196 (t-3)) f F","Canonical (orbit 196 (t-2)) a A","Canonical (orbit 196 (t-1)) e E"]))
check("no public free carry or age parameter added",current_parameters==parent_parameters)
check("physical exact three growth inputs",all(x in parts[7] for x in ["(hfg : carry f F = 1)","(hag : carry a A = 1)","(heg : carry e E = 1)"]))
check("physical four exact pointwise agreements",all(x in parts[7] for x in ["(hfa12 : nextColumns f F 12 = a 12)","(hae12 : nextColumns a A 12 = e 12)","(heu12 : nextColumns e E 12 = u 12)","(heu13 : nextColumns e E 13 = u 13)"]))
check("all three actual reflected recurrences at12 are retained",all(x in parts[7] for x in ["back_equation f F 12 hf hF","back_equation a A 12 ha hA","back_equation e E 12 he (by omega)"]))
check("all three actual low column equations at12 are retained",all(x in parts[7] for x in ["column_equation f 12","column_equation a 12","column_equation e 12"]))
check("F-derived A upper14 is explicit","have haUpper : a 12 ≤ 14 := by omega" in parts[7] and "have hfOut := output_bounded f 12" in parts[7])
check("E lower4 precedes last-row classification","have heLower : 4 ≤ e 12 := by omega" in parts[7])
check("last-row scalar retains exact reflected quotient","(hreflection : eb = (e+ebNext)/10)" in parts[4])
check("last-row scalar retains low carry and growth balance","(hcolumn : o+10*el = e)" in parts[4] and "(hbalance : u = o+4+eb)" in parts[4])
check("last-row result is E=U+5 and two actual carries one","e = u+5 ∧ eb = 1 ∧ el = 1" in parts[4])
check("middle-row scalar uses bound14 rather than18","(ha : a ≤ 14)" in parts[5])
check("middle-row scalar preserves AL12 one","(hcolumn : o+10*al = a+1)" in parts[5])
check("first-row scalar preserves F modulo quotient","(hcolumn : o+10*fl = f)" in parts[6])
check("first-row F10 alternative is explicit","f = 10 ∧ fb = 1 ∧ fl = 1" in parts[6])
check("first-row F11 alternative is explicit","f = 11 ∧ fb = 1 ∧ fl = 1" in parts[6])
check("first-row F9 retains adjacent reflected bit one","f = 9 ∧ fb = 1 ∧ fbNext = 1 ∧ fl = 0" in parts[6])
check("next growth identity is actually at index13","growth_identity e E 13 he heg (by decide) hE" in parts[7])
check("next reflected bound is same E row","carry_bounded e E he.2.2.1 (E-13)" in parts[7])
check("next output bound is same E13","have heOut13 := output_bounded e 13" in parts[7])
check("canonical API uses same supplied rows","t f a e d F A E L hf ha he hd" in parts[8])
check("canonical growth history is existing ThirdGrowth","ActualElevenFifthThirdGrowth.actual196_three_incoming_growths" in parts[8])
check("canonical width API is qualified","DecimalWidthGrowth.numeric196_width_bounds t" in parts[8])
check("time room is internal","have ht3 : 3 ≤ t := by omega" in parts[8])
check("all three same-row next-column adapters are present",all(x in parts[8] for x in ["next_agrees (orbit 196 (t-3)) f a F A hf haStep","next_agrees (orbit 196 (t-2)) a e A E ha heStep","next_agrees (orbit 196 (t-1)) e d E L he hdStep"]))
check("universal supplied-row profile is proved before witness extraction",parts[10].index("have hUniversal") < parts[10].index("obtain ⟨f,F,hf⟩"))
check("current bound uses fourth field of exact profile","hForBound.2.2.2.1" in parts[10])
check("parent U12 cover uses exact .1.1 projection","(hparent.2 h16 hU10 hQ11).1.1" in parts[10])
check("public F10 alias retained in source and audit","(columnSum f F) 12 = 10" in current_conclusion and "(columnSum f F) 12 = 10" in audit)
check("public F11 alias retained in source and audit","(columnSum f F) 12 = 11" in current_conclusion and "(columnSum f F) 12 = 11" in audit)
check("public E12 relation uses original current d","(columnSum e E) 12 = (columnSum d L) 12+5" in current_conclusion)
targets=["ElevenSixFourteenIncomingFiveFourThirteen.lean.txt","ImportedAudit.lean.txt","ENDPOINTS.json"]
before={n:(root/n).read_bytes() for n in targets}
with tempfile.TemporaryDirectory(prefix="five-four-text-reproducer-",dir=str(root)) as temporary:
 destination=Path(temporary)
 for n in ["CONSTRUCTION.json","build_source.py"]:shutil.copyfile(root/n,destination/n)
 result=subprocess.run([sys.executable,str(destination/"build_source.py")],capture_output=True,text=True,check=True)
 for n in targets:check("isolated text generator exact "+n,(destination/n).read_bytes()==before[n])
 check("text generator has no unrelated output",result.stdout=="" and result.stderr=="")
check("original targets stay unchanged",all((root/n).read_bytes()==v for n,v in before.items()))
report={"schema":"p196-five-four-incoming-thirteen-author-checks-v1","status":"PASS_STATIC_SOURCE_ONLY_NOT_NATIVE","checks":checks,"check_count":len(checks),"native":0,"queries":0,"finite_state_enumerations":0,"isolated_text_reproducer":True,"parent_native_status":"PENDING"}
raw=json.dumps(report,ensure_ascii=False,indent=2)+"\n"
(root/"AUTHOR_CHECKS.json").write_text(raw,encoding="utf-8")
print(json.dumps({"status":report["status"],"check_count":len(checks),"report_pin":pin(raw)}))
