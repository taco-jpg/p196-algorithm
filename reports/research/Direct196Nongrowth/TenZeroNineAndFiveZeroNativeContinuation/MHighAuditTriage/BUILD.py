#!/usr/bin/env python3
"""Static audit instrumentation constructor. This program never invokes Lean."""
import hashlib, json, pathlib, re, difflib
ROOT = pathlib.Path(__file__).resolve().parent
d = json.loads((ROOT / "INPUT.json").read_text())
def pin_bytes(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
checks=[]
def check(name, value):
    checks.append({"name":name,"pass":bool(value)})
    if not value:
        raise AssertionError(name)
source=d["selected"]["source"]; audit=d["selected"]["audit"]
check("selected-source-exact",pin_bytes(source.encode())["git_blob"]==d["selected"]["sourcePin"])
check("selected-audit-exact",pin_bytes(audit.encode())["git_blob"]==d["selected"]["auditPin"])
names=["m_two_two_four_four_high_profile","m_two_two_four_four_high_parents"]
args=["q N hq hN hWord","n t hn ht a m N M ha hm hM hWord"]
ex=list(re.finditer(r"(?m)^example ",audit))
check("two-full-examples",len(ex)==2)
ax=list(re.finditer(r"(?m)^#print axioms .+\n",audit))
check("two-full-axiom-queries",len(ax)==2)
def normalized(x): return " ".join(x.split())
for i,name in enumerate(names):
    s=source.index("theorem "+name+" ")
    e=source.index(" := by",s)
    head=source[s:e].replace("theorem "+name,"example",1)
    ae=audit.index(" :=",ex[i].start())
    check("literal-full-type-"+str([5,12][i]),normalized(head)==normalized(audit[ex[i].start():ae]))
    rhs=audit[ae+3:(ex[1].start() if i==0 else ax[0].start())]
    check("literal-application-"+str([5,12][i]),normalized(rhs)==name+" "+args[i])
    check("literal-axiom-query-"+str([5,12][i]),
          ax[i].group(0)=="#print axioms P196.Direct196Nongrowth.MTwoTwoFourFourHighParents."+name+"\n")
ids=["M00_IMPORTED_HEADER_DONE","M01_FULL5_DONE","M02_FULL12_DONE","M03_AXIOMS5_DONE","M04_AXIOMS12_DONE"]
def marker(tag):
    return ("\n-- BEGIN DIRECT386 AUDIT MARKER "+tag+"\n"
      "#eval do\n"
      "  let stamp \u2190 IO.monoMsNow\n"
      "  let h \u2190 IO.FS.Handle.mk \"AUDIT_PROGRESS.tsv\" IO.FS.Mode.append\n"
      "  h.putStrLn (\""+tag+"\\t\" ++ toString stamp)\n"
      "  h.flush\n"
      "-- END DIRECT386 AUDIT MARKER "+tag+"\n\n")
parts=[audit[:ex[0].start()],audit[ex[0].start():ex[1].start()],
       audit[ex[1].start():ax[0].start()],audit[ax[0].start():ax[1].start()],audit[ax[1].start():]]
marks=[marker(x) for x in ids]
marked="".join(x+y for x,y in zip(parts,marks))
restored=marked
for m in marks:
    check("marker-unique-"+ids[marks.index(m)],restored.count(m)==1)
    restored=restored.replace(m,"",1)
check("exact-byte-inverse-to-original-audit",restored.encode()==audit.encode())
check("no-new-import",re.findall(r"(?m)^import .+$",marked)==re.findall(r"(?m)^import .+$",audit))
check("no-new-axiom-or-admission",not re.search(r"(?m)^\s*(axiom|constant)\s|\b(sorry|admit)\b",marked))
check("original-source-not-written-or-edited",pin_bytes(source.encode())["git_blob"]==d["selected"]["sourcePin"])
old=d["nativeEvidence"]["currentResult"]
oldprior=d["nativeEvidence"]["priorAttempt"]
historical=oldprior["active"]+old["active_seconds"]
report={
 "schema":"direct386-mhigh-audit-static-triage-report-v1",
 "status":"STATIC_INSPECTION_COMPLETE_INSTRUMENTATION_PROPOSED_NOT_EXECUTED",
 "checks":checks,"checksPassed":len(checks),"failedChecks":0,
 "selectedSource":pin_bytes(source.encode()),"originalAudit":pin_bytes(audit.encode()),
 "proposedMarkedAudit":pin_bytes(marked.encode()),
 "sourceChanged":False,"fullExamplesAndAxiomQueriesBytePreservedByInverse":True,
 "nativeInvocations":0,"checkerInvocations":0,"nativeProbes":0,
 "historicalActiveSeconds":historical,
 "historicalCleanupSeconds":oldprior["cleanup"]+old["cleanup_seconds"],
 "findings":[
   "Both full audit examples have whitespace-normalized literal public types and direct theorem applications, with no tactic proof or inverse computation.",
   "The saved successful source compile already printed both standard axiom lists; imported audit execution remains incomplete.",
   "The saved imported audit exhausted its remaining cumulative allowance; its empty stdout/stderr cannot identify the active Lean command.",
   "Runtime collectAxioms traverses theorem types, values and their transitive constant dependencies with a fresh visited set for each query. This is a real work stage, but the saved evidence does not establish it as the bottleneck.",
   "Runtime #eval uses IO.FS.withIsolatedStreams; the buffer's flush is pure (). A stdout marker therefore does not ensure a durable external stage boundary.",
   "The proposal writes five flushed append-file markers, retains the complete original audit under an exact removal inverse, and leaves both compiled source and object unchanged.",
   "No elaboration-speed or root-cause claim is made. No mathematical proof rewrite is justified by the available stage evidence."
 ],
 "stageInterpretation":[
   {"lastMarker":None,"unfinished":"startup/import/header or first marker itself; do not attribute specifically to imports"},
   {"lastMarker":ids[0],"unfinished":"full5 example or following marker"},
   {"lastMarker":ids[1],"unfinished":"full12 example or following marker"},
   {"lastMarker":ids[2],"unfinished":"first axiom query or following marker"},
   {"lastMarker":ids[3],"unfinished":"second axiom query or following marker"},
   {"lastMarker":ids[4],"unfinished":"finalization/process exit if process has not ended"}
 ],
 "qualification":"The inserted marker commands themselves remain uncompiled. Native execution requires a fresh exact authorization and approved extension; this static constructor never invokes Lean."
}
controller={
 "schema":"direct386-mhigh-audit-only-controller-proposal-v1",
 "execution_enabled":False,"status":"REVIEW_ONLY_NO_EXTENSION_APPROVED",
 "scope":"one full imported audit only; no source compile or same-object checker replay",
 "priorResults":[d["nativeEvidence"]["priorAttempt"]["git"],d["nativeEvidence"]["currentResultPin"]],
 "priorActiveSeconds":historical,"priorCleanupSeconds":report["historicalCleanupSeconds"],
 "additionalActiveSeconds":None,"newLease":None,
 "requireBeforeLaunch":[
   "Root/365 exact authorization with finite additional audit budget and live exact claim",
   "stream-verify selected source 261ebc and object e737 against the existing completed compile/replay receipt",
   "stream-verify original audit and marked-audit/inverse pins",
   "fresh output directory; exclusive attempt record; absent AUDIT_PROGRESS.tsv",
   "freeze input/controller/source identities before launch"
 ],
 "singleProposedStage":{
   "argv":[old["runtime"]["compiler"]["path"],"-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false","ImportedAuditProgress.lean"],
   "cwd":"a fresh audit-only directory chosen by Root/365",
   "LEAN_SYSROOT":old["runtime"]["sysroot"],
   "LEAN_PATH":old["environment"]["LEAN_PATH"],
   "stdout":"audit.stdout","stderr":"audit.stderr","progress":"AUDIT_PROGRESS.tsv"
 },
 "completionGate":[
   "exit code zero within newly approved budget",
   "all five ordered unique progress markers present",
   "both literal #print axioms outputs present and allowed standard axioms only",
   "no Lean errors or sorryAx",
   "same source, target object and accepted dependency objects unchanged",
   "append actual elapsed and cleanup time to the existing historical charges"
 ],
 "forbiddenActions":["source/provider compile","same-object replay","inverse/rank/classifier execution","reuse an earlier budget as fresh allowance","infer cause from empty logs"],
 "existingTargetObject":old["outputs"]["olean"]
}
delta={"schema":"direct386-mhigh-audit-marker-insertion-v1",
 "original":pin_bytes(audit.encode()),"proposed":pin_bytes(marked.encode()),
 "operation":"insert five observation-only #eval commands between unchanged complete audit commands",
 "insertionBlocks":marks,"inverse":"Remove each exact insertion block once, in reverse order; result must hash to 90ddfcfef904b8fa8aea6ee15615b51c170dc5f3.",
 "sourcePin":d["selected"]["sourcePin"],"nativeExecuted":False}
outputs={
 "ImportedAudit.original.lean":audit,
 "ImportedAuditProgress.lean":marked,
 "AUDIT_MARKERS.diff":"".join(difflib.unified_diff(audit.splitlines(True),marked.splitlines(True),fromfile="ImportedAudit.original.lean",tofile="ImportedAuditProgress.lean")),
 "DELTA.json":json.dumps(delta,indent=2,ensure_ascii=False)+"\n",
 "STATIC_REPORT.json":json.dumps(report,indent=2,ensure_ascii=False)+"\n",
 "CONTROLLER_PROPOSAL.json":json.dumps(controller,indent=2,ensure_ascii=False)+"\n"
}
for name,body in outputs.items():
    with (ROOT/name).open("x",encoding="utf-8",newline="\n") as f: f.write(body)
manifest={"schema":"direct386-mhigh-audit-triage-local-manifest-v1",
 "files":[{"path":name,**pin_bytes((ROOT/name).read_bytes())} for name in ["INPUT.json","BUILD.py",*outputs]],
 "nativeInvocations":0,"sourceChanged":False}
with (ROOT/"MANIFEST.local.json").open("x",encoding="utf-8",newline="\n") as f:
    f.write(json.dumps(manifest,indent=2)+"\n")
print(json.dumps({"status":report["status"],"checks":len(checks),"historicalActiveSeconds":historical,"files":manifest["files"]}))
