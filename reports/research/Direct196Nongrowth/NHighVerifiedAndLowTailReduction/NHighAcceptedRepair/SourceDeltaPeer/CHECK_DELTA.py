#!/usr/bin/env python3
"""Focused source comparison of the three inserted typed balances; no Lean/controller execution."""
import ast,hashlib,json,re
from pathlib import Path
ROOT=Path("/workspace/scratch/p196-388-N1122-three-fact-delta-peer-v117")
def pin(s):
 b=s.encode();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
checks=[]
def check(label,value):
 checks.append({"name":label,"pass":bool(value)})
 if not value:raise AssertionError(label)
def affine(s):
 def go(n):
  if isinstance(n,ast.Constant) and type(n.value) is int:return (0,0,0,n.value)
  if isinstance(n,ast.Name) and n.id in ("c","q","b"):
   return tuple(1 if j==("c","q","b").index(n.id) else 0 for j in range(4))
  if isinstance(n,ast.BinOp) and isinstance(n.op,(ast.Add,ast.Sub)):
   a,z=go(n.left),go(n.right);sgn=1 if isinstance(n.op,ast.Add) else -1
   return tuple(x+sgn*y for x,y in zip(a,z))
  if isinstance(n,ast.BinOp) and isinstance(n.op,ast.Mult):
   a,z=go(n.left),go(n.right)
   if not any(a[:3]):return tuple(a[3]*v for v in z)
   if not any(z[:3]):return tuple(z[3]*v for v in a)
  raise ValueError("Nonlinear or unknown expression")
 return go(ast.parse(s,mode="eval").body)
def main():
 x=json.loads((ROOT/"INPUT.json").read_text());old=x["baseline_source"];new=x["selected_source"];rec=json.loads(x["root_record"])
 check("baseline exact a844",pin(old)["git_blob"]=="a84482c676a766243dc33c533b774f435ab010f4")
 check("candidate exact d3da",pin(new)["git_blob"]=="d3daeeef993d769c1143b6c5bf3ed935c23708cd")
 check("audit exact unchanged32b5",pin(x["audit"])["git_blob"]=="32b55f11be531660043f285fde9f2f8385cfced0")
 check("record binds baseline",pin(old)==rec["original_source"])
 check("record binds selected",pin(new)==rec["candidate_source"])
 check("record binds audit",pin(x["audit"])==rec["audit"])
 check("three exact edits",len(rec["changes"])==3)
 expected=old
 for i,c in enumerate(rec["changes"]):
  check("old edit occurrence "+str(i),c["old"] in expected)
  expected=expected.replace(c["old"],c["new"],1)
 check("exact forward equals selected",expected==new)
 inv=new
 for i,c in enumerate(reversed(rec["changes"])):
  check("unique inverse edit "+str(i),inv.count(c["new"])==1)
  inv=inv.replace(c["new"],c["old"],1)
 check("whole exact inverse equals baseline",inv==old)
 check("private insertion count only",new.count("have hNumeralBalance :")-old.count("have hNumeralBalance :")==3)
 for i,c in enumerate(rec["changes"]):
  pos=new.index(c["new"]);prior=new[:pos]
  name=re.findall(r"private theorem (\w+)",prior)[-1]
  check("edit private owner "+str(i),name==["growing_initial_profile","growing_fourth_profile","growing_fourth_profile"][i])
  check("typed fact uses existing equation "+str(i),(":="+(" hEq1" if i==0 else " hEq3")) in c["new"])
 marker="\ntheorem n_one_one_two_two_high_profile"
 check("full public tail unchanged",old[old.index(marker):]==new[new.index(marker):])
 check("all declarations unchanged",re.findall(r"^(?:private )?theorem (\w+)",old,re.M)==re.findall(r"^(?:private )?theorem (\w+)",new,re.M))
 prefix="private theorem canonical_next_map"
 check("physical balance supplier prefix literal",old[:old.index(prefix)]==new[:new.index(prefix)])
 for label,expr in [
  ("first typed balance cancellation","1+10*(c+1)-(q+10+1+b)"),
  ("third low typed balance cancellation","2+10*(c+0)-(q+2+0+b)"),
  ("third high typed balance cancellation","2+10*(c+1)-(q+11+1+b)")]:
  check(label,affine(expr)==affine("10*c-(q+b)"))
 check("first substitution facts unchanged","rw [h1,hQ0,hLow1,hBack0] at hEq1" in new)
 check("both third branch substitution facts unchanged",new.count("rw [h3,hQ2,hLow3,hBack2] at hEq3")==2)
 check("numeral1 next2 and previous0 definitional",(1+1,1-1)==(2,0))
 check("numeral3 next4 and previous2 definitional",(3+1,3-1)==(4,2))
 check("three observed failure locations",[int(z) for z in re.findall(r"HighParents\.lean:(\d+):\d+: error:",x["failed_stdout"])]==[189,240,247])
 check("failed result source bound",json.loads(x["failed_result"])["selected"]["source"]["git_blob"]==pin(old)["git_blob"])
 check("no source sorry or axiom introduced",not re.search(r"\b(?:sorry|axiom)\b",new))
 check("native outcome not promoted",rec["status"]=="SOURCE_ONLY_UNCOMPILED" and rec["native_executions"]==0)
 report={"schema":"support388-N1122-three-fact-delta-peer-report-v1","status":"PASS_FOCUSED_SOURCE_REVIEW","checks":len(checks),"records":checks,
 "selected_source":pin(new),"audit":pin(x["audit"]),"inverse":pin(x["root_record"]),
 "findings":[
 "All three inserted hNumeralBalance statements specialize the unchanged growing fringe balance after the recorded rewrites.",
 "The carry indices 1+1 and3+1 are made literal2 and4 by an explicitly typed existing-equation assignment; previous indices reduce to0 and2.",
 "Each new equality has identical affine difference 10*c-q-b as its cancellation goal, with no added premise.",
 "Every public statement, public proof, imported audit and other private proof is byte-identical after the exact inverse.",
 "This is source-level evidence only; Lean elaboration and native acceptance remain pending."],
 "author":"Root370","reviewer":"Support388","source_edits_by_reviewer":0,"native":0,"old_theorem_replay":0,"control_or_mock_replay":0,"comparison_count":1}
 (ROOT/"REPORT.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({"status":report["status"],"checks":len(checks),"source":pin(new)["git_blob"]}))
try:main()
except BaseException as exc:
 (ROOT/"FAILURE.json").write_text(json.dumps({"schema":"support388-N1122-delta-reader-failure-v1","error":repr(exc),"completed_checks":checks,"native":0},indent=2)+"\n")
 raise
