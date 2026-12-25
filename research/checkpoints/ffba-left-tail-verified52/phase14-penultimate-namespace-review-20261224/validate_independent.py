from pathlib import Path
import hashlib,json,re,shutil
src=Path("/workspace/scratch/ffba608bf883/provenance/phase14_penultimate_namespace_successor_54ca4cc5")
out=Path("/tmp/p196_phase14_penultimate_namespace_delta_review_54ca4cc5")
out.mkdir(parents=True,exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
def pin(p):
 b=p.read_bytes(); return {"sha256":sha(b),"bytes":len(b)}
before=(src/"history/RootEightPhaseFourteenPenultimatePhysical.before.lean.txt").read_bytes()
after=(src/"RootEightPhaseFourteenPenultimatePhysical.lean").read_bytes()
old=b"open N76UniformCapGluing N76LiteralBridge\n"
new=b"open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge\n"
assert before.count(old)==1 and after.count(new)==1
assert before.replace(old,new)==after and after.replace(new,old)==before
expected={
"history/RootEightPhaseFourteenPenultimatePhysical.before.lean.txt":"21677f4c79d972e6fd288e07d0585cedd18151a77fd873edad6095e4c2328732",
"RootEightPhaseFourteenPenultimatePhysical.lean":"54ca4cc5cadb2ce3fc95a734f656e1f303b0974f0bcf7e8cef8043fe59ae1225",
"RootEightPhaseFourteenPenultimate.lean":"abc1385d32a3899f566daeb0b37d1103507b0d9f9b6977be96dc5cf7af094a7c",
"history/original_review.json":"0f4ae24a4a81353bf92fd1ecffac6d7d9e9dae70c7e21c7bf0f5289161b3e489",
"history/namespace_erratum.json":"78c0391a1823861de7dcfd086862cbf898345e35d2b4628c81b3b933c6a2f592",
"repair.json":"bba48d7ab48fa50f5b8ac1f143b60e3cb7c98f604a1cfe7b1bbb88b588521198"}
pins={}
for p in sorted(src.rglob("*")):
 if p.is_file():
  rel=p.relative_to(src).as_posix()
  pins[rel]=pin(p)
  if rel in expected: assert pins[rel]["sha256"]==expected[rel]
  dest=out/"snapshots"/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(p.read_bytes())
assert len(pins)==11
left=Path("/tmp/p196_accepted364_recovery/library_increment/original_artifact/lean/P196/UniformCapAccounting/LeftPhase.lean")
assert pin(left)["sha256"]=="bada3fbcd3843777ff553a1d55811a03d7a5c8b77cb2f0d92050d717e2b5ec7c"
assert "namespace N76UniformCapAccounting" in left.read_text() and "def ReturningLeftCap " in left.read_text()
(out/"snapshots/accepted_LeftPhase.lean.txt").write_bytes(left.read_bytes())
for prefix in ("import ","set_option ","theorem ","#print axioms "):
 assert [x for x in before.decode().splitlines() if x.startswith(prefix)]==[x for x in after.decode().splitlines() if x.startswith(prefix)]
assert len(re.findall(r"^theorem ",after.decode(),re.M))==2
validation={"status":"PASS_DATA_ONLY_EXACT_SINGLE_OPEN_LINE_DELTA","frozen_input_files":11,"exact_forward_and_inverse_reconstruction":True,"raw_unchanged":True,"public_headers_imports_options_and_all_other_bytes_unchanged":True,"input_pins":pins,"accepted_namespace_definition":pin(left),"proof_compiler_checker_query_intake_network_calls":0}
(out/"validation.json").write_text(json.dumps(validation,indent=2,sort_keys=True)+"\n")
review={
"schema":"p196-phase14-penultimate-namespace-delta-independent-review/v1",
"status":"PASS_STATIC_SOURCE_API_DELTA_ALL_PROOF_GATES_PENDING",
"reviewer":"/root/environment_recovery","source_commit":"191fe1432a9a3df80dafe627f23efc46b95d3877",
"source_tree":"bba115903017daf965d1672657934a5c16c3873c",
"source_prefix":"research/checkpoints/ffba-left-tail-verified52/phase14-penultimate-namespace-successor-20261224",
"remote_binding_basis":"Author supplied immutable eleven-file readbacks; this delta review independently checks the exact local frozen bytes. No new Git readback is claimed.",
"scope":{"modules":2,"audited_endpoints":3,"changed_source_modules":1,"changed_sites":1,"selected_completion25":False},
"source_pins":{"raw":pins["RootEightPhaseFourteenPenultimate.lean"],"physical_before":pins["history/RootEightPhaseFourteenPenultimatePhysical.before.lean.txt"],"physical_after":pins["RootEightPhaseFourteenPenultimatePhysical.lean"]},
"change":"The physical module explicitly opens N76UniformCapAccounting. Exact inverse replacement reconstructs the original 21677 source byte-for-byte.",
"api_check":"ReturningLeftCap is declared in namespace N76UniformCapAccounting in the hash-bound accepted LeftPhase source. Imported modules' local open commands do not provide this unqualified name. The added explicit open supplies the required namespace without changing any statement, import, option, proof body, endpoint or raw source.",
"adopted_mathematical_review":{"sha256":pins["history/original_review.json"]["sha256"],"scope":"The original mathematical, actual-port, full-word and tuple-binding checks are retained. Its original API PASS is not silently retained; the separate namespace erratum is applied."},
"erratum":{"sha256":pins["history/namespace_erratum.json"]["sha256"],"resolution":"The requested exact successor matches the independently predicted 54ca4cc5 hash and 2864-byte length. The specific missing-open blocker is resolved at source/API level."},
"remaining_limits":["Static source review only; no Lean elaboration, compilation, official replay, imported audit, mathematical query or full intake was executed.","No own source compiler failure is asserted. Original predecessor, prior review and erratum remain separate preserved evidence.","All pending dependency and target proof gates remain pending; no new theorem acceptance is claimed."],
"native_data_validation":pin(out/"validation.json"),"findings":[]}
(out/"review.json").write_text(json.dumps(review,indent=2,sort_keys=True)+"\n")
print(json.dumps({"directory":str(out),"review":pin(out/"review.json"),"validation":pin(out/"validation.json"),"snapshot_files":12},sort_keys=True))

