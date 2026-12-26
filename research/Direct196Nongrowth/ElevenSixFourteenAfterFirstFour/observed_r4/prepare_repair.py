#!/usr/bin/env python3
"""Narrow source-only repair from the preserved original suffix15 failure."""
import argparse,hashlib,json,re
from pathlib import Path
MODULE="P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour"
OLD_PIN={"bytes":25054,"sha256":"8f9a5c3d3ac748eaf75817b43b20da2f07b1cd06d604c345d4b701d172c92af9","git_blob":"6bd35b599547de62b74c0cf0b39e422f35e4f7b2"}
AUDIT_PIN={"bytes":9712,"sha256":"d46a12a41eb165c85b6ef4900e128ecc033d36e7e30824a045e04b05be3ae67a","git_blob":"c9c7ea486c33587bb2701d37604410de509751c2"}
BEFORE="  have hPrev : z-1=j := by dsimp [z]; omega\n"
AFTER="  have hPrev : z-1=j := by dsimp [z]\n"
def pin(s):
 b=s.encode("utf-8") if isinstance(s,str) else s
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def declarations(s):
 ms=list(re.finditer(r"^(?:(private) )?(theorem|def) ([A-Za-z_][A-Za-z_0-9]*)\b",s,re.M));out={}
 for z,m in enumerate(ms):
  end=ms[z+1].start() if z+1<len(ms) else len(s)
  text=re.split(r"^end ",s[m.start():end],flags=re.M)[0].rstrip()+"\n"
  rest=text[m.end()-m.start():];depth=0;split=None
  for i in range(len(rest)-1):
   if rest[i] in "([{":depth+=1
   elif rest[i] in ")]}":depth-=1
   if depth==0 and rest[i:i+2]==":=" and (m[2]=="def" or re.match(r":=\s*by\b",rest[i:])):
    split=i;break
  if split is None:raise ValueError(m[3])
  out[m[3]]={"private":bool(m[1]),"kind":m[2],"header":rest[:split],"body":rest[split+2:],"text":text}
 return out
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--original-root",required=True);ap.add_argument("--output",required=True);a=ap.parse_args()
 root=Path(a.original_root);out=Path(a.output);out.mkdir(parents=True,exist_ok=True)
 mpath=root/"run/modules/02-ElevenSixFourteenAfterFirstFour";target=root/"packet/targets/ElevenSixFourteenAfterFirstFour"
 source=(root/"run/work/P196/Direct196Nongrowth/ElevenSixFourteenAfterFirstFour.lean").read_text()
 audit=(mpath/"ImportedAudit.lean").read_text()
 metadata_raw=(target/"ENDPOINTS.json").read_text();metadata=json.loads(metadata_raw)
 control_raw=(mpath/"evidence/control.json").read_text();control=json.loads(control_raw)
 log=(mpath/"evidence/compile.log").read_text()
 receipt_raw=(mpath/"evidence/compile.json").read_text();receipt=json.loads(receipt_raw)
 result_raw=(mpath/"result.json").read_text();result=json.loads(result_raw)
 reuse_raw=(mpath/"evidence/dependency-reuse.json").read_text()
 checks=[]
 def ck(name,value,evidence=None):
  checks.append({"name":name,"passed":bool(value),**({"evidence":evidence} if evidence is not None else {})})
  if not value:raise AssertionError(name)
 ck("Actual failed source exact pin",pin(source)==OLD_PIN)
 ck("Preserved full2 audit exact pin",pin(audit)==AUDIT_PIN)
 ck("Packet and actual source match",(target/"source.lean.txt").read_text()==source)
 ck("Packet and actual full audit match",(target/"ImportedAudit.lean.txt").read_text()==audit)
 ck("Observed compile failure is sole line401 no-goals diagnostic",re.findall(r":(\d+):(\d+): error: ([^\n]+)",log)==[("401","38","no goals to be solved")])
 ck("Compile receipt failure status",receipt["stage"]=="compile" and receipt["exit_code"]==1 and receipt["status"]=="FAIL")
 ck("Compile log bound exactly",receipt["log_sha256"]==pin(log)["sha256"])
 ck("Actual compiled source bound exactly",receipt["source_sha256"]==OLD_PIN["sha256"])
 ck("Actual original audit bound exactly",receipt["audit_source_sha256"]==AUDIT_PIN["sha256"])
 ck("Module result failed with no complete module record",result["status"]=="FAILED" and result["module"]==MODULE and result["completed_records"]==[])
 ck("Original native aggregate count retained",result["native_processes_total"]==7)
 ck("Original run identity retained",result["workflow_run"]=="52005758547" and result["workflow_attempt"]=="1" and result["source_commit"]=="9a5bda4786b43e8c1039bbf00fc08e0b31931afb")
 ck("No original target object exists",not (root/"run/work/P196/Direct196Nongrowth/ElevenSixFourteenAfterFirstFour.olean").exists())
 ck("No replay or audit original stage receipt",all(not (mpath/"evidence"/n).exists() for n in ["replay.json","audit.json"]))
 ck("Actual original source authority preserved",control["source_origin"]=={"ref":"03ab88a1a975dde1c055ed7f51e82d6ac28a81e0","path":"research/Direct196Nongrowth/ActualPairedClosure/source-repair-r3/repaired/ElevenSixFourteenAfterFirstFour.lean.txt"})
 ck("Original control source pin exact",control["source_bytes"]==OLD_PIN["bytes"] and control["source_sha256"]==OLD_PIN["sha256"] and control["source_git_blob"]==OLD_PIN["git_blob"])
 ck("Original control audit pin exact",control["audit_bytes"]==AUDIT_PIN["bytes"] and control["audit_sha256"]==AUDIT_PIN["sha256"] and control["audit_git_blob"]==AUDIT_PIN["git_blob"])
 ck("Only one matching observed proof span",source.count(BEFORE)==1)
 offset=source.index(BEFORE);repaired=source.replace(BEFORE,AFTER,1)
 ck("Only seven bytes removed",len(source.encode())-len(repaired.encode())==7)
 ck("Prefix and suffix outside observed proof span exact",repaired[:offset]==source[:offset] and repaired[offset+len(AFTER):]==source[offset+len(BEFORE):])
 ck("Exact inverse reconstructs full failed source",repaired[:offset]+BEFORE+repaired[offset+len(AFTER):]==source)
 old=declarations(source);new=declarations(repaired)
 ck("Complete declaration name/order inventory unchanged",list(old)==list(new))
 for name in old:
  ck("Complete declaration header unchanged "+name,old[name]["header"]==new[name]["header"])
  if name!="incoming_a_after_four":ck("Entire unaffected declaration unchanged "+name,old[name]["text"]==new[name]["text"])
 ck("Only observed private proof body changes",[n for n in old if old[n]["text"]!=new[n]["text"]]==["incoming_a_after_four"])
 publics=[n for n,d in old.items() if d["kind"]=="theorem" and not d["private"]]
 ck("Two public endpoint names exact",[MODULE+"."+n for n in publics]==metadata["endpoints"]==control["endpoints"] and len(publics)==2)
 ck("Every public proof byte unchanged",all(old[n]["text"]==new[n]["text"] for n in publics))
 ck("Source imports and limits unchanged",re.findall(r"^(?:import|set_option) .+$",source,re.M)==re.findall(r"^(?:import|set_option) .+$",repaired,re.M))
 ck("No new admissions or evaluation token",not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b",repaired))
 ck("Complete original type examples retained",all(t in audit for t in metadata["type_examples"]) and len(metadata["type_examples"])==2)
 ck("Full original axiom requests retained",re.findall(r"^#print axioms (.+)$",audit,re.M)==metadata["endpoints"])
 ck("Historical ENDPOINTS source pin remains explicitly older",metadata["source"]["git_blob"]=="a0d6c0c0d62ce4eeef2e77aa587e9a2911a4fe35" and metadata["source"]["bytes"]==24960)
 ck("Historical metadata body is actual controlled pin",pin(metadata_raw)==control["metadata_pin"])
 current=json.loads(metadata_raw);current["source"]=pin(repaired);current["status"]="SOURCE_REPAIR_ONLY_ORIGINAL_NO_GOALS_DIAGNOSTIC_NATIVE_PENDING"
 current["repair_binding"]={"schema":"p196-explicit-original-current-source-map-v1","historical_metadata":pin(metadata_raw),"historical_metadata_source":metadata["source"],"actual_failed_source":OLD_PIN,"actual_failed_source_origin":control["source_origin"],"current_source":pin(repaired),"current_source_owner_pending":True,"audits_and_all_types_unchanged":True}
 ck("Current metadata pins exact repaired source",current["source"]==pin(repaired))
 ck("Current full endpoint metadata retained",all(current[k]==metadata[k] for k in ["imports","endpoints","type_examples","audit_header","audit"]))
 repair={
  "schema":"p196-observed-proof-body-repair-v1","module":MODULE,"revision":"R4 from actual03ab R3 source",
  "old_source":OLD_PIN,"old_source_origin":control["source_origin"],"new_source":pin(repaired),"audit":AUDIT_PIN,
  "full_endpoints":2,"public_names":[MODULE+"."+n for n in publics],
  "edits":[{"character_offset":offset,"byte_offset":len(source[:offset].encode()),"before":BEFORE,"after":AFTER,"removed_bytes":7}],
  "observation":{"source_line":401,"source_column":38,"diagnostic":"no goals to be solved","compile_receipt":pin(receipt_raw),"raw_compile_log":pin(log),"module_result":pin(result_raw)},
  "reason":"Unfolding the local z=j+1 with dsimp already closes z-1=j. The subsequent omega tactic is redundant and is the exact observed error. Keep the successful dsimp proof and remove only that following tactic.",
  "source_policy":"All declaration headers, both public proofs, full2 audit and import/resource options remain byte-identical.",
  "execution":{"new_native":0,"old_native_reruns":0,"provider_original_requests":0,"ref_actions":0},
 }
 findings=[
  "The sole observed original diagnostic is line401:38 no goals to be solved, on the omega following dsimp[z].",
  "Exactly one seven-byte suffix '; omega' is removed from the private incoming_a_after_four proof. The dsimp proof is retained.",
  "Every declaration header and both public theorem bodies are byte-identical. No statement, premise, row, witness or selected-boundary change is made.",
  "The full9712-byte/two-endpoint imported audit remains identical to actual original and frozen packet copies.",
  "The complete original failed source, raw compile log, stage receipt, result, control, dependency-reuse record and historical ENDPOINTS are preserved.",
  "Historical ENDPOINTS still names its24960-byte source; it is retained literally, with an explicit historical-to-actual-failed-to-current source map. No old owner is relabeled as current.",
  "Original module compile11.69350739699999s exited1; no object/replay/audit exists for this module. Its error-generated sorryAx listing is failure evidence and is not an admission.",
  "The original aggregate native-process count7 and index2/original-index7 context are retained. Earlier successful prefix admission remains Root's separate responsibility.",
  "This is author data validation only. Independent source review and any new native execution remain pending; no source/provider/ref action beyond publication is implied."
 ]
 report={"schema":"p196-source-repair-author-check-v1","module":MODULE,"verdict":"PASS_SOURCE_DELTA","source":pin(repaired),"audit":AUDIT_PIN,"checks":checks,"check_count":len(checks),"findings":findings,"finding_count":len(findings),"independent_review":False,"new_native":0}
 files={
  "ElevenSixFourteenAfterFirstFour.r4.lean.txt":repaired,
  "ImportedAudit.lean.txt":audit,
  "CURRENT_ENDPOINTS.json":json.dumps(current,ensure_ascii=False,indent=2)+"\n",
  "REPAIR.json":json.dumps(repair,ensure_ascii=False,indent=2)+"\n",
  "AUTHOR_CHECK.json":json.dumps(report,ensure_ascii=False,indent=2)+"\n",
  "original/source.lean.txt":source,"original/ENDPOINTS.json":metadata_raw,
  "original/compile.log":log,"original/compile.json":receipt_raw,
  "original/result.json":result_raw,"original/control.json":control_raw,
  "original/dependency-reuse.json":reuse_raw,
  "prepare_repair.py":Path(__file__).read_text()
 }
 for name,text in files.items():
  pth=out/name;pth.parent.mkdir(parents=True,exist_ok=True);pth.write_text(text,encoding="utf-8")
 packet={"schema":"p196-complete-source-repair-packet-v1","module":MODULE,"full_endpoints":2,"source":pin(repaired),"audit":AUDIT_PIN,"original_source":OLD_PIN,"original_source_owner":control["source_origin"],"author_checks":len(checks),"author_findings":len(findings),"file_count":len(files),"independent_review_pending":True,"native_status":"NOT_RUN","files":{name:{"content":text,**pin(text)} for name,text in files.items()}}
 raw=json.dumps(packet,ensure_ascii=False,indent=2)+"\n";(out/"SOURCE_PACKET.json").write_text(raw,encoding="utf-8")
 print(json.dumps({"packet":pin(raw),"source":pin(repaired),"audit":AUDIT_PIN,"files":len(files),"checks":len(checks),"findings":len(findings)},ensure_ascii=False))
if __name__=="__main__":main()
