#!/usr/bin/env python3
"""Independent, metadata-only review of the frozen Length4 proof repair and retry."""
from pathlib import Path
import ast, copy, difflib, hashlib, json, os, re, socket, subprocess, sys

def forbidden(*args, **kwargs):
    raise RuntimeError("Independent metadata review forbids process spawning and network access")
for name in ("Popen", "run", "call", "check_call", "check_output"):
    setattr(subprocess, name, forbidden)
for name in ("system", "popen", "fork", "forkpty", "posix_spawn", "posix_spawnp"):
    if hasattr(os, name): setattr(os, name, forbidden)
socket.socket = forbidden
socket.create_connection = forbidden

BASE = Path("/workspace/scratch/075963184f49/manager88_k1_length4_recovery_gate")
OLD = BASE / "packet"
REPAIR = BASE / "repair-v2"
NEW = BASE / "retry-v2/packet"
OUT = BASE / "retry-v2"
FAIL = BASE.parent / "manager88-k1-window-retention/length4_run_51688138269"
O = "eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa"
N = "4bb2d9bf614aa64927f0e7be98e56c9ddf9182d89902fe272acfc50794b232e8"
OLD_PARENT = "b7a57fd8ffb58cf1934c60f3f17b266e6a46d6dc"
PARENT = "ba6b9eaffefaf09db30f087f1bfc8e9321a3922d"
TREE = "ef05c27648516c91c0752f6987acaa0852877367"
OG = "28d4bddea6cc78533d2012661f808aa5d8f38b289e4115189369f501e56aa700"
NG = "8054b5ffbfcc9d8a14da2eb0638cc49b2a24eba1c24260b3c5ae54c374822c9d"
OM = "14b3ced78a530af7d0548193f18eb9e80baf11710c140704081d6e42a745c3b8"
NM = "94208545fb12f650d5188fb56a2f7b9a3d399b5e6458629458ed29791088c306"
OW = "bf97ff26fc0993be4e006d08f6ca4055331526e8760304c0309b58088f34a1ef"
NW = "55163e2026f99e2bb58ff60a47991d9f620e9dc1220da6bbc7a7b9e38f0ccd71"
AH = "3630d54c2187988141bc4d2cccf7394ae20ae2f288f854d7dd384ef0f85e88a2"
EH = "4e395c0a63cf7376210a2451d2cce16356c7e2edf3e5b752ebd7fe6a4d21de31"
checks = []
def ck(label, condition, detail=None):
    if not condition: raise AssertionError(label)
    item = {"check":label,"pass":True}
    if detail is not None: item["detail"] = detail
    checks.append(item)
def sha(data): return hashlib.sha256(data).hexdigest()
def binding(path):
    b=path.read_bytes()
    return {"path":str(path),"bytes":len(b),"sha256":sha(b)}
def pinned(path, want, size=None):
    b=path.read_bytes()
    ck("exact bytes: "+str(path.relative_to(BASE.parent)), sha(b)==want and (size is None or len(b)==size))
    return b
def jread(path): return json.loads(path.read_text())
def dump(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False)+"\n")
def replace_once(text, old, new):
    ck("unique exact replacement: "+old.splitlines()[0], text.count(old)==1)
    return text.replace(old,new,1)

original=pinned(OLD/"LengthTransport.lean.txt",O,11855)
ck("original equals actual failed producer",original==(FAIL/"extracted/sources/P196/K1WindowRetention/LengthTransport.lean.txt").read_bytes())
repaired=pinned(REPAIR/"source/LengthTransport.lean.txt",N,12101)
ck("retry active source equals frozen repair",repaired==(NEW/"LengthTransport.lean.txt").read_bytes())
pinned(REPAIR/"LengthTransport.proof-body.patch","90a653917b361717f55f3e529080147be3317b1dc9d4ab8b13f83b76aa94f8de",962)
pinned(REPAIR/"REPAIR_RECEIPT.json","766dbb1c1b063b46be3940f3bd7bed2b8bafb099513006cae1ea1c47bbd9c95c",9935)
pinned(FAIL/"INDEPENDENT_FAILURE_REVIEW.json","bfa28419e30f9a9d6f9ec2e11a76d5ede491385f886bb707a1486d0d2c81ba80",54155)
ot,nt=original.decode(),repaired.decode()
edits=[
("  have hs := halfShift_eq_of_parity hp hg\n",
 "  have hs := halfShift_eq_of_parity hp hg\n  have hnext : nextMask ⟨b, K, u, g, c, R⟩ S =\n      nextMask ⟨b, K, v, g, c, R⟩ S := by\n    funext j\n    simp only [nextMask, rawNextMask, possible,\n      leftSource, rightSource, maskUp, maskDown, ho, ht, hs]\n"),
("  simp only [oneStep, latticePass, nextMask, rawNextMask, possible,\n    leftSource, rightSource, maskUp, maskDown, ho, ht, hs]\n",
 "  simp only [oneStep, latticePass, nextMask, rawNextMask, possible,\n    leftSource, rightSource, maskUp, maskDown, ho, ht, hs]\n  rw [hnext]\n"),
("    simp only [initialRaw, hcell]\n","    simp only [initialRaw, hcell]\n    rfl\n"),
("  simp only [initialMask, ho, hw, hraw]\n","  simp only [initialMask, ho, hw, hraw]\n  rfl\n")
]
forward=ot
for a,b in edits: forward=replace_once(forward,a,b)
ck("exact independently specified four insertions recover repaired bytes",forward.encode()==repaired)
inverse=nt
for a,b in reversed(edits): inverse=replace_once(inverse,b,a)
ck("exact inverse recovers original failed source byte for byte",inverse.encode()==original and sha(inverse.encode())==O)
ck("only 246 bytes added",len(repaired)-len(original)==246)
patch="".join(difflib.unified_diff(ot.splitlines(True),nt.splitlines(True),fromfile="original-eaa69/LengthTransport.lean",tofile="repair-v2/LengthTransport.lean"))
ck("independently regenerated unified patch matches frozen patch",patch.encode()==(REPAIR/"LengthTransport.proof-body.patch").read_bytes())
iv=jread(REPAIR/"INVERSE_DELTA.json")
ck("author inverse metadata matches independently specified edits",iv["edits"]==[{"original":a,"replacement":b} for a,b in edits])
decl_re=re.compile(r"(?m)^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z0-9_]*)\b")
def declarations(s):
    ms=list(decl_re.finditer(s));d={}
    for i,m in enumerate(ms):
        end=ms[i+1].start() if i+1<len(ms) else len(s)
        split=s.index(":=",m.end(),end)
        d[m.group(3)]={"private":bool(m.group(1)),"kind":m.group(2),"header":s[m.start():split],"body":s[split:end]}
    return d
od,nd=declarations(ot),declarations(nt)
public=["constructor_offset_residue","same_clock_geometry","feasible_eq_of_length_residue","feasible_eq_constructor_representative"]
ck("exactly 15 declarations, 10 private helpers and four public theorems",list(od)==list(nd) and len(od)==15 and sum(v["private"] for v in od.values())==10 and [k for k,v in od.items() if v["kind"]=="theorem" and not v["private"]]==public)
changed=[]
for name,old in od.items():
    ck("complete declaration header unchanged: "+name,old["header"]==nd[name]["header"])
    if old["body"]!=nd[name]["body"]: changed.append(name)
ck("only the two private helper proof bodies differ",changed==["oneStep_eq_of_parity","same_clock_initialMask"])
for name in public+["programAtLength"]:
    ck("complete public proof or definition unchanged: "+name,od[name]==nd[name])
ck("imports, namespace, options and prologue unchanged",ot[:ot.index("def programAtLength")]==nt[:nt.index("def programAtLength")])
ck("no proof holes, axioms, unsafe or native_decide introduced",not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b",nt))
for name,hash_,size in [("LengthTransportImportedAudit.lean.txt",AH,2540),("ImportedAudit.lean.txt",EH,2845)]:
    b=pinned(OLD/name,hash_,size)
    ck("repair audit unchanged: "+name,(REPAIR/"source"/name).read_bytes()==b)
    ck("retry audit unchanged: "+name,(NEW/name).read_bytes()==b)
audit=(OLD/"LengthTransportImportedAudit.lean.txt").read_text()
ck("all four full expected examples remain",len(re.findall(r"(?m)^example\b",audit))==4)
ck("all four original axiom queries remain",re.findall(r"(?m)^#print axioms P196.K1WindowRetention.LengthTransport\.(\w+)$",audit)==public)
appended="\n"+"".join("#check @P196.K1WindowRetention.LengthTransport."+n+"\n" for n in public)
ck("executed audit still only appends the four original printed-type displays",(OLD/"ImportedAudit.lean.txt").read_text()==audit+appended and len(appended.encode())==305)
raw=pinned(FAIL/"extracted/logs/01-compile.log","cfdc34e3d2fccea14f8dc60f4af9d0e161c2ebf62f00edb15fe84da53b7235ab",8938).decode()
ck("actual diagnostic locations are the same three private-helper obligations",re.findall(r"LengthTransport\.lean:(\d+):\d+: error: unsolved goals",raw)==["152","207","195"])
source_checks=list(checks)
source_receipt={
 "schema":"p196-length4-independent-proof-delta-review-v2",
 "status":"PASS_STATIC_PROOF_DELTA_NATIVE_ACCEPTANCE_PENDING",
 "checks_passed":len(source_checks),"checks":source_checks,
 "original":binding(OLD/"LengthTransport.lean.txt"),"repaired":binding(REPAIR/"source/LengthTransport.lean.txt"),
 "patch":binding(REPAIR/"LengthTransport.proof-body.patch"),
 "unchanged_complete_headers":{n:d["header"] for n,d in od.items()},
 "unchanged_public_proof_bodies":public,"changed_private_proof_bodies":changed,
 "diagnostic_resolution":{
  "line152":"The new local function equality explicitly applies funext before the existing parity/shift simplifications. The following rw uses it on the successful nextMask return left in the actual diagnostic.",
  "line207":"After the unchanged initialRaw simplification, rfl unfolds the two programAtLength base projections to the same L.base.",
  "line195":"After the unchanged initialMask simplification, rfl unfolds the remaining base projections to the same L.base."
 },
 "inverse":{"bytes":len(inverse.encode()),"sha256":sha(inverse.encode()),"byte_equal":True},
 "new_assumptions":False,"new_definitions":False,"new_axioms":False,"new_public_statements":False,
 "native_processes":0,"remote_mutations":0,"compile_status":"NOT_RUN_FOR_REPAIRED_SOURCE",
 "original_failed_run":51688138269,"original_failed_run_remains_failed":True,
 "accepted_new_endpoints":0,"original_decimal_196_status":"UNDECIDED"
}
dump(REPAIR/"INDEPENDENT_PROOF_DELTA_REVIEW.json",source_receipt)

checks=[]
pinned(BASE/"INDEPENDENT_CONTROL_REVIEW.json","ee1c9b110c21740f2ad1a58a0f8931c104d1916d2a871a80a2d4a93cf7d8f86d",18742)
oldg=pinned(OLD/"gate.py",OG).decode();newg=pinned(NEW/"gate.py",NG).decode()
expected_g=replace_once(oldg,O,N)
expected_g=replace_once(expected_g,"c['publication_parent']=='"+OLD_PARENT+"'","c['publication_parent']=='"+PARENT+"'")
ck("controller exactly equals only two authorized pin substitutions",newg==expected_g)
ast.parse(newg);ck("retry controller has valid Python syntax without import or execution",True)
omb=pinned(OLD/"manifest.json",OM);nmb=pinned(NEW/"manifest.json",NM)
om,nm=json.loads(omb),json.loads(nmb)
oldw=pinned(BASE/"workflow.yml.txt",OW).decode();neww=pinned(OUT/"workflow.yml.txt",NW).decode()
ck("exactly two original manifest pins occur in original workflow",oldw.count(OM)==2)
ck("workflow differs only at the two manifest pins",oldw.replace(OM,NM)==neww)
ck("source, size, parent and parent tree are the fixed retry values",nm["target"]["sha256"]==N and nm["target"]["bytes"]==12101 and nm["publication_parent"]==PARENT and nm["publication_parent_tree"]==TREE)
ck("retry context has no new acceptance claim",nm["retry"]=={
 **{"number":2,"source_sha256":N,"original_source_sha256":O,"previous_failed_run":51688138269,"failure_event":5336,"proof_body_only":True,"public_headers_unchanged":True,"audits_unchanged":True,"original_expected_input_ledger_is_historical":True,"new_native_acceptance":False},
 "evidence_files":nm["retry"]["evidence_files"]})
expected_m=copy.deepcopy(om)
expected_m["publication_parent"]=PARENT;expected_m["publication_parent_tree"]=TREE
expected_m["target"]["sha256"]=N;expected_m["target"]["bytes"]=12101
expected_m["controls"]["gate.py"]=NG
for name in ("LengthTransport.lean.txt","README.md","RECOVERY_CONTEXT.json"):
    expected_m["input_files"][name]=sha((NEW/name).read_bytes())
expected_m["retry"]=nm["retry"]
ck("manifest has exactly the authorized pin, parent and retry-metadata delta",nm==expected_m)
ck("manifest canonical serialization unchanged",nmb==(json.dumps(expected_m,indent=2,sort_keys=True)+"\n").encode())
oldfiles={str(p.relative_to(OLD)):p for p in OLD.rglob("*") if p.is_file()}
newfiles={str(p.relative_to(NEW)):p for p in NEW.rglob("*") if p.is_file()}
ck("all original packet files remain present",set(oldfiles)<=set(newfiles))
diffs=[]
for name,p in oldfiles.items():
    if p.read_bytes()!=newfiles[name].read_bytes(): diffs.append(name)
expected_changed={"LengthTransport.lean.txt","gate.py","manifest.json","README.md","RECOVERY_CONTEXT.json"}
ck("only the five authorized existing packet files differ",set(diffs)==expected_changed)
evidence=nm["retry"]["evidence_files"]
ck("exactly 23 uniquely named evidence additions",len(evidence)==23 and len({e["path"] for e in evidence})==23)
ck("new packet files exactly match the evidence additions",set(newfiles)-set(oldfiles)=={e["path"] for e in evidence})
for e in evidence:
    p=NEW/e["path"]
    ck("new evidence exact hash and size: "+e["path"],sha(p.read_bytes())==e["sha256"] and p.stat().st_size==e["bytes"])
    if e["path"].startswith("preparation/repair-v2/"): origin=REPAIR/e["path"].removeprefix("preparation/repair-v2/")
    else: origin=FAIL/e["path"].removeprefix("preparation/failure-51688138269/")
    ck("new evidence equals actual originating file: "+e["path"],p.read_bytes()==origin.read_bytes())
for group in ("controls","input_files"):
    for name,want in nm[group].items():
        ck("active packet binding exact: "+name,sha((NEW/name).read_bytes())==want)
for key in ("policy","native_flags","native_stage_count","planned_native_stages","expected_dependency_bindings","archives","runtime","audit","endpoints","predecessor","held77_provenance","historical_qualification","whole_native_wall_seconds","dependency_compilations","dependency_replays","owner_assignment_event","verification_owner","verification_fence","canonical_integration","mathematical_acceptance","original_decimal_196_status","branch","packet_repository_path"):
    ck("unchanged accepted invariant: "+key,nm[key]==om[key])
oc=jread(OLD/"RECOVERY_CONTEXT.json");nc=jread(NEW/"RECOVERY_CONTEXT.json")
ck("context changes only four authorized fields",{k for k in set(oc)|set(nc) if oc.get(k)!=nc.get(k)}=={"publication_parent","publication_parent_tree","historical_source_binding_qualification","actual_failed_predecessor"})
ck("context actual predecessor and no acceptance are exact",nc["actual_failed_predecessor"]=={"source_commit":PARENT,"run_id":51688138269,"job_id":159779689120,"artifact_id":17810360874,"archive_sha256":"38f4cdf4a36b94c9f062a437fb963111f6a713ebfbbee078bb168251b71bfb1a","accepted_target_endpoints":0,"serotine_event":5336})
ck("context binds the same actual parent and tree",nc["publication_parent"]==PARENT and nc["publication_parent_tree"]==TREE)
ck("historical source-binding, held controls, audits and expected-input ledger remain byte exact",all(oldfiles[n].read_bytes()==newfiles[n].read_bytes() for n in oldfiles if n not in expected_changed))
rd=jread(OUT/"ROOT_PREPARED_DELTA.json")
ck("root delta ledger matches independently found changed files",{x["path"] for x in rd["changed_existing_packet_files"]}==expected_changed)
for d in rd["changed_existing_packet_files"]:
    ck("root change ledger exact: "+d["path"],sha(oldfiles[d["path"]].read_bytes())==d["original_sha256"] and sha(newfiles[d["path"]].read_bytes())==d["new_sha256"])
ck("root evidence ledger exactly matches manifest",rd["added_evidence_files"]==evidence)
ck("always-retained workflow still includes all new evidence","for source in packet.rglob('*'):" in neww and "target=out/'packet-source'/source.relative_to(packet)" in neww and neww.count("if: always()")==2)
script_binding=binding(Path(__file__).resolve())
control_receipt={
 "schema":"p196-length4-independent-retry-control-delta-review-v2",
 "status":"PASS_EXACT_CONTROL_DELTA_READY_FOR_ROOT_PUBLICATION",
 "checks_passed":len(checks),"checks":checks,
 "review_executable":script_binding,
 "source_delta_review":binding(REPAIR/"INDEPENDENT_PROOF_DELTA_REVIEW.json"),
 "reviewed_controller":binding(NEW/"gate.py"),"reviewed_manifest":binding(NEW/"manifest.json"),"reviewed_workflow":binding(OUT/"workflow.yml.txt"),
 "publication_parent":PARENT,"publication_parent_tree":TREE,
 "changed_existing_packet_files":sorted(diffs),"unchanged_existing_packet_files":len(oldfiles)-len(diffs),
 "added_evidence_files":evidence,
 "proof_policy":"The reviewed original controller logic is byte-identical after reversing only SOURCE_SHA and publication_parent constants. Workflow reversal changes only the two manifest pins. Seven accepted source/object pairs, full4 audits, runtime pins and all resource limits remain unchanged.",
 "evidence_retention":"All 23 repair/failure additions match their actual local originals and manifest retry pins. The unchanged always step retains the complete packet. These provenance files are not executable proof inputs.",
 "publication_map_status":"Root owns final publication-map assembly; this review fixes the complete packet closure and changed-file identities without remote publication.",
 "original_control_review_reused":{"checks":172,"sha256":"ee1c9b110c21740f2ad1a58a0f8931c104d1916d2a871a80a2d4a93cf7d8f86d","rerun":False},
 "native_processes":0,"gate_imports":0,"runtime_hydrations":0,"remote_mutations":0,
 "repaired_compile_status":"NOT_RUN","accepted_new_endpoints":0,
 "original_failed_run_remains_failed":True,"original_decimal_196_status":"UNDECIDED",
 "unresolved_control_defects":[]
}
dump(OUT/"INDEPENDENT_CONTROL_DELTA_REVIEW.json",control_receipt)
print(json.dumps({"source_review":binding(REPAIR/"INDEPENDENT_PROOF_DELTA_REVIEW.json"),"source_checks":len(source_checks),"control_review":binding(OUT/"INDEPENDENT_CONTROL_DELTA_REVIEW.json"),"control_checks":len(checks),"executable":script_binding},indent=2))

