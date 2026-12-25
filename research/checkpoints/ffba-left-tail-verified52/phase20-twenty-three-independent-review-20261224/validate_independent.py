from pathlib import Path
import hashlib,json,re
out=Path("/tmp/p196_phase20_twenty_three_static_review_4313_2c9f")
out.mkdir(parents=True,exist_ok=False)
base=Path("/tmp/p196_accepted364_recovery/library_increment/original_artifact/lean")
src=Path("/workspace/scratch/ffba608bf883/provenance/phase20_twenty_three_source_candidate")
corep=Path("/tmp/p196_accepted364_intake_preparation/frozen/accepted364_core.json")
sha=lambda b:hashlib.sha256(b).hexdigest()
def pin(p):
 b=p.read_bytes();return {"sha256":sha(b),"bytes":len(b)}
assert pin(corep)["sha256"]=="e852d5452b1002cb92bcddd8e928f8e00d9bc433452635dc7cbbf6965d474937"
core=json.loads(corep.read_text());by={r["module"]:r for r in core["pairs"]};assert len(by)==364
sources={
"RootEightPhaseTwentyPrefix.lean":("4313f5960d5000661c5dc3108dc42c7782e45b63d9ce7b92febf873cec973975",8791,[
"UniformCapLeftTailDynamics.PhaseTwentyPrefix.phase20_eight_prefix",
"UniformCapLeftTailDynamics.PhaseTwentyPrefix.phase21_sixteen_prefix",
"UniformCapLeftTailDynamics.PhaseTwentyPrefix.phase22_fourteen_prefix"]),
"RootEightPhaseTwentyPhysical.lean":("2c9ffc81010ccb1e1994c2ef2401147c286b32a95e8d64f34801948107e6f5da",6255,[
"UniformCapLeftTailDynamics.returning_phase20_twenty_three_prefix",
"UniformCapLeftTailDynamics.returning_phase12_two_twenty_three_trace"])}
source_rows=[]
for name,(h,n,eps) in sources.items():
 p=src/name;b=p.read_bytes();s=b.decode();assert sha(b)==h and len(b)==n
 assert "set_option autoImplicit false" in s and "set_option Elab.async false" in s
 assert not re.search(r"\b(sorry|admit|native_decide|unsafe|by_contra|conv_lhs)\b",s)
 assert not re.search(r"(?m)^\s*(axiom|opaque)\s",s)
 assert re.findall(r"(?m)^theorem\s+(\w+)",s)==[e.rsplit(".",1)[-1] for e in eps]
 assert re.findall(r"(?m)^#print axioms\s+(\S+)",s)==[e.rsplit(".",1)[-1] for e in eps]
 q=out/"sources"/name;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 source_rows.append({"module":"P196.UniformCapLeftTailDynamics."+name[:-5],"source_sha256":h,"source_utf8_bytes":n,"imports":re.findall(r"(?m)^import\s+(\S+)",s),"endpoints":eps})
accepted=[
"P196.UniformCapGluing.Core",
"P196.N152CarrySeparation.NeutralRunInverse",
"P196.N152CarrySeparation.SevenFrameLiteralBridge",
"P196.N76LiteralBridge.Adapter",
"P196.N76WidthFourExclusion.WidthFourFrames",
"P196.UniformCapAccounting.LeftPhase",
"P196.UniformCapAccounting.Charge"]
accepted_rows=[]
for mod in accepted:
 p=base/(mod.replace(".","/")+".lean");b=p.read_bytes()
 assert sha(b)==by[mod]["source_sha256"]
 imports=re.findall(r"(?m)^import\s+(\S+)",b.decode());assert imports==by[mod]["imports"]
 q=out/"accepted_source_snapshots"/(mod.replace(".","/")+".lean.txt");q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 accepted_rows.append({**by[mod],"source_utf8_bytes":len(b),"object_bytes_opened":False})
pending=[
("P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix",Path("/workspace/scratch/ffba608bf883/provenance/phase18_twenty_source_candidate/RootEightPhaseEighteenPrefix.lean"),"bfac822725b378cc0db4e014a2842bd1177fa3ced038c54c9d4ba4574c6f85e1"),
("P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPhysical",Path("/workspace/scratch/ffba608bf883/provenance/phase18_twenty_source_candidate/RootEightPhaseEighteenPhysical.lean"),"21d8a9bf115418bc90933835a5332883fc188a1e357b6d03e55bf8e73e87ed0b"),
("P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPhysical",Path("/workspace/scratch/ffba608bf883/provenance/phase14_phase16_preventive_normalization_063d_f4e0/RootEightPhaseSixteenPhysical.lean"),"f4e079853cd3013b0646cc0761e96f8ae3e1a7e3ce9113e04b19f363d5948c8e")]
pending_rows=[]
for mod,p,h in pending:
 b=p.read_bytes();assert sha(b)==h and mod not in by
 q=out/"pending_source_snapshots"/p.name;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 pending_rows.append({"module":mod,**pin(p),"imports":re.findall(r"(?m)^import\s+(\S+)",b.decode()),"acceptance":"PENDING"})
frames=(base/"P196/N76WidthFourExclusion/WidthFourFrames.lean").read_text()
lines=[x.strip().rstrip(",") for x in frames.split("def frames : List Frame := [",1)[1].splitlines() if x.strip().startswith("{ lowIn :=")]
assert len(lines)==76
expected={
20:{"lowIn":"0","highLeft0":"[0]","highLeft1":"[1]","highRight0":"[]","targetLeft":"[]","targetRight":"[5]","prefix0":"true","prefix1":"true"},
21:{"lowIn":"0","highLeft0":"[]","highLeft1":"[]","highRight0":"[5]","targetLeft":"[]","targetRight":"[10]","prefix0":"true","prefix1":"false"},
22:{"lowIn":"0","highLeft0":"[4]","highLeft1":"[5]","highRight0":"[]","targetLeft":"[10]","targetRight":"[]","prefix0":"true","prefix1":"true"}}
frame_rows=[]
for t,fields in expected.items():
 got=dict(re.findall(r"(\w+) := (\[[^\]]*\]|true|false|\d+)",lines[t]))
 assert all(got[k]==v for k,v in fields.items())
 frame_rows.append({"phase":t,"exact_accepted_literal_row":lines[t],"fields":got})
raw=(src/"RootEightPhaseTwentyPrefix.lean").read_text()
physical=(src/"RootEightPhaseTwentyPhysical.lean").read_text()
assert "open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge" in physical
assert "phase20Prefix U=A++[16]" in raw
assert "phase22Prefix D=10::Z" in raw
assert "exitCarry A 0=1 ∧ exitCarry A.reverse 1=0" in raw
assert "rcases h18 with ⟨_,_,_,_,_,hrow20,_,_,_⟩" in physical
p18=pending[1][1].read_text()
assert "Q 20=N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0" in p18
assert "def ReturningLeftCap (r : Nat) (Q : Nat → List Nat) : Prop :=" in (base/"P196/UniformCapAccounting/LeftPhase.lean").read_text()
charge=(base/"P196/UniformCapAccounting/Charge.lean").read_text()
for text in ["[2,4,8,16,14,10].getD ((t+r)%6) 2","if 9 < uniformValue t r then 1 else 0","uniformValue t r - 9*uniformCarry t r"]:
 assert text in charge
bindings={"accepted_core":pin(corep),"source_bindings":source_rows,"accepted_support_bindings":accepted_rows,"pending_dependency_bindings":pending_rows,"exact_literal_frames":frame_rows}
(out/"dependency_bindings.json").write_text(json.dumps(bindings,indent=2,sort_keys=True)+"\n")
validation={"schema":"p196-phase20-twenty-three-static-data-validation/v1","status":"PASS_DATA_ONLY","source_module_count":2,"declared_endpoint_count":5,"accepted_source_bindings":7,"pending_definition_sources":3,"literal_frame_rows_checked":[20,21,22],"hash_import_header_endpoint_option_checks":True,"namespace_import_available":True,"forbidden_source_markers_absent":True,"numeric_or_cap_queries":0,"compiler_checker_intake_network_calls":0,"object_bytes_opened":0,"dependency_bindings":pin(out/"dependency_bindings.json")}
(out/"validation.json").write_text(json.dumps(validation,indent=2,sort_keys=True)+"\n")
print(json.dumps({"directory":str(out),"validation":pin(out/"validation.json"),"bindings":pin(out/"dependency_bindings.json")},sort_keys=True))

