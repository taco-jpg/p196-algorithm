from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
parent = (root.parent.parent / "cap36/f14_seven_opening_candidate/RootEightOpeningThirteenTwelveFourteenSevenFront.lean").read_text()
late = (root.parent / "RootEightThirteenTwelveFourteenLateReverse.lean").read_text()
assert hashlib.sha256(parent.encode()).hexdigest() == "62316a43c395b5916e5b9092b54de9d07dde6318858b748b80f69482f8908348"
assert hashlib.sha256(late.encode()).hexdigest() == "323da311e3845f7a2e71d3df0b8ccac5f8f84f4cc367c2b53ff1322cd67c876e"
def fields_of(s):
    a=s.rindex("  exact ⟨")
    return [x.strip() for x in s[a+len("  exact ⟨"):s.index("⟩",a)].split(",")]
def fmt(xs):
    return ",\n    ".join(",".join(xs[i:i+12]) for i in range(0,len(xs),12))
fields,late_fields=fields_of(parent),fields_of(late)
assert len(fields)==len(set(fields))==157
assert len(late_fields)==len(set(late_fields))==71
old="returning_phase10_twelve_one_fourteen_seven_opening"
new="returning_phase10_twelve_one_fourteen_next_head"
a=parent.index("theorem "+old)
b=parent.index(" := by",a)
header=parent[a:b].replace(old,new)
header+=" ∧\n          (F7.headD 0=14 → F7.tail≠[] ∧ F7.tail.headD 0=9 ∧\n            exitCarry F7.tail.tail.reverse 0=0)"
helper=r'''
private theorem same_physical_fourteen_next_head
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B12 : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B12)
    (F7 : List Nat) (hrow7 : Q 7=8::13::12::F7)
    (h14 : F7.headD 0=14) (hlower : 7≤F7.tail.headD 0) :
    F7.tail.headD 0=9 ∧ exitCarry F7.tail.tail.reverse 0=0 := by
  obtain ⟨'''+fmt(late_fields)+r'''⟩ :=
    returning_phase10_twelve_one_fourteen_late_reverse
      Q h R z hz hrow10 V B12 htrace
  have hid : F=F7 := by
    have he := congrArg (fun W : List Nat => W.tail.tail.tail)
      (h7word.symm.trans hrow7)
    simpa only [hUword,List.tail_cons] using he
  have hF14 : F.headD 0=14 := by simpa only [hid] using h14
  have hboundary : exitCarry F.tail.reverse 0=0 ∧ exitCarry E.tail.reverse 0=0 := by
    have hrows := hlinked
    simp only [ThirteenTwelveFourthHeads.SevenLinkedFronts] at hrows
    omega
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hl1] using hEfull
  have hFlo : 7≤F.tail.headD 0 := by simpa only [hid] using hlower
  have hnew := ThirteenTwelveFourteenNextHead.fourteen_next_head
    F E hF14 hboundary.1 hboundary.2 hEfull1 hFlo
  simpa only [hid] using hnew

/-- Retain the complete common opening and refine its F14 arm. -/
'''
proof=" := by\n  obtain ⟨"+fmt(fields)+r'''⟩ :=
    returning_phase10_twelve_one_fourteen_seven_opening
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  have hfourteen_next : F7.headD 0=14 → F7.tail≠[] ∧ F7.tail.headD 0=9 ∧
      exitCarry F7.tail.tail.reverse 0=0 := by
    intro h14
    have hlow := ThirteenTwelveFourteenNextHead.phase6_fourteen_tail_lower
      K F7 n hK hn hnext h14
    have hlate := same_physical_fourteen_next_head
      Q h R z hz hrow10 V B12 htrace F7 hrow7 h14 hlow.2
    exact ⟨hlow.1,hlate.1,hlate.2⟩
  exact ⟨'''+fmt(fields+["hfourteen_next"])+r'''⟩

#print axioms ThirteenTwelveFourteenNextHead.phase6_fourteen_tail_lower
#print axioms ThirteenTwelveFourteenNextHead.fourteen_next_head
#print axioms returning_phase10_twelve_one_fourteen_next_head
end UniformCapLeftTailDynamics
'''
source=(root/"raw_source.lean.txt").read_text()+helper+header+proof
assert source.count("#print axioms ")==3
assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",source)
target=root/"RootEightThirteenTwelveFourteenNextHead.lean"
assert not target.exists()
target.write_text(source)
assert target.read_text()==source
report={"schema":"p196-source-authoring/v1","status":"SOURCE_ONLY_NATIVE_PENDING",
 "source":{"bytes":len(source.encode()),"sha256":hashlib.sha256(source.encode()).hexdigest()},
 "old_constructor_entries":157,"new_constructor_entries":158,"late_projection_entries":71,
 "whole_parent_header_prefix_retained":True,"endpoint_audits":3,"lean_calls":0,
 "accepted_proof_replays":0,"numeric_enumeration_calls":0,"outside_frozen_completion37":True}
(root/"author_validation.json").write_text(json.dumps(report,indent=2)+"\n")
(root/"same_witness_constructor.json").write_text(json.dumps({"old":fields,"returned":fields+["hfourteen_next"],"late":late_fields},indent=2)+"\n")
print(json.dumps(report))
