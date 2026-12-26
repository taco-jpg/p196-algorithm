#!/usr/bin/env python3
"""Independent actual paired-U source review. Python data work only."""
import argparse
import hashlib
import importlib.util
import json
import pathlib
import re

ORIGINAL_PIN = {"bytes": 1533069, "sha256": "8c646a8f9921e0e3b99cc71de25763980ddbb82cc1e127340d647b129f1d6803", "git_blob": "3c13ca39d354bc69dfbcdfc747b8fc3c0a32ad00"}
FINAL_PIN = {"bytes": 1549665, "sha256": "4a16af7066265328d04fabcdae9e7f29e28521ddbcef1597af373af9438f2ee5", "git_blob": "1608173199c2c48a46204b6586b177c0ee1c50aa"}
SOURCE_PIN = {"bytes": 59663, "sha256": "8420583607a43e80053ca0d1d46ec2c97fafdf5a98bb94fd4d76ab8bf2a587e1", "git_blob": "4d388a998b8647aaab89d31983aed9c012848c40"}
PARENT_SOURCE_PIN = {"bytes": 51857, "sha256": "8b268c31baef648c03e2d1a2a2790e041260f6e1d41033fd57d8f422a1a6166e", "git_blob": "4817c39d5fcbd7d33e967b07ed88924c79fe2db4"}
PARENT_AUDIT_PIN = {"bytes": 273749, "sha256": "27237a46c6f3d062cb01b587008100986c33ceeae67cd109576d2000b937dba4", "git_blob": "29e621e6691825f967d197bc6f5c4cbe627aaefb"}
PARSER_PIN = {"bytes": 32915, "sha256": "027a0199801b6b21a95d585c1853270a0cc938631dd71950fbd7dd265b36f5a3", "git_blob": "0947f67593574c1b60596e0ade2a2e56e8268e3b"}
PARENT_REVIEW_PIN = {"bytes": 42818, "sha256": "78abc8f2c026dbb5e52941dc1ccb16e57fb6f1f858c09225543f6617ac366593", "git_blob": "26b30ce6c2e74e8437a72ce425f7c76354dd14ad"}
GENERIC_REVIEW_PIN = {"bytes": 44080, "sha256": "96b46d005a828ec0c13a11a70c4f0554722c2422437e884132ab2d234b38f85b", "git_blob": "b14423bf8640f1cdb340a8721f2eb190334818c9"}
HELPER_SOURCE_PIN = {"bytes": 999152, "sha256": "6c7feae9f6e65aef305f85efd8614ee87033c03ac61860cb741a8ae099ce0be9", "git_blob": "4c267ab83d466da1d8e8d890ebee6ecc18b8925d"}
FOUNDATION_PIN = {"bytes": 218799, "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57", "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"}
PHASE_OWNER_PIN = {"bytes": 19640, "sha256": "3199492315e9c7607ee363f93c317b1496f2032de268626b582be737430a9c69", "git_blob": "854798e9ebd1fe69dafdeb944a4d12c5ae60ade5"}
MODULE = "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedFirstExit"
THEOREM = "actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_paired_first_exit"
ENDPOINT = MODULE + "." + THEOREM
SOURCE_NAME = "ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedFirstExit.lean.txt"
GENERIC_NAMESPACE = "ElevenFiveFourMirroredPairedFirstExit"
NEEDED_OPEN = "open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun\n"


def pin(value):
    raw = value.encode("utf-8") if isinstance(value, str) else value
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(), "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def public_parts(source, theorem=None):
    matches = list(re.finditer(r"(?m)^theorem ([A-Za-z_][A-Za-z_0-9]*)\n", source))
    if len(matches) != 1:
        raise ValueError("Expected one actual public theorem")
    match = matches[0]
    if theorem and match.group(1) != theorem:
        raise ValueError("Unexpected actual endpoint")
    start = match.end()
    stop = source.index(" := by\n", start)
    header = source[start:stop]
    depth = 0
    split = None
    for i, char in enumerate(header):
        depth += (char == "(") - (char == ")")
        if char == ":" and depth == 0:
            split = i
            break
    if split is None or header[split:split+2] != ":\n":
        raise ValueError("Missing exact type separator")
    arguments = header[:split].rstrip()
    goal = header[split+2:]
    proof_start = stop + len(" := by\n")
    proof_end = source.index("\n#print axioms ", proof_start)
    return {"name": match.group(1), "arguments": arguments, "goal": goal, "proof": source[proof_start:proof_end], "header": header}


def audit_parts(audit):
    start = audit.index("example\n") + len("example\n")
    stop = audit.index(" := by\n", start)
    header = audit[start:stop]
    depth = 0
    split = None
    for i, char in enumerate(header):
        depth += (char == "(") - (char == ")")
        if char == ":" and depth == 0:
            split = i
            break
    if split is None or header[split:split+2] != ":\n":
        raise ValueError("Missing audit type separator")
    return {"arguments": header[:split].rstrip(), "goal": header[split+2:], "header": audit[:start-len("example\n")]}


def wrapped_conjunction(goal):
    s = goal.strip()
    if not s.startswith("("):
        raise ValueError("Expected wrapped retained parent")
    depth = 0
    end = None
    for i, char in enumerate(s):
        depth += (char == "(") - (char == ")")
        if depth == 0:
            end = i
            break
    tail = s[end+1:].strip()
    if not tail.startswith("∧ (") or not tail.endswith(")"):
        raise ValueError("Expected exact two-conjunct shape")
    return s[1:end].strip(), tail[len("∧ ("):-1].strip()


def render(c):
    old = c["original_new_consequence"]
    new = c["new_consequence"]
    old_expanded = c["original_expanded_new_consequence"]
    new_expanded = c["expanded_new_consequence"]
    added = c["original_added_conclusion"].replace(old, "(" + old + ") ∧\n            (" + new + ")")
    expanded_added = c["original_expanded_added_conclusion"].replace(old_expanded, "(" + old_expanded + ") ∧\n            (" + new_expanded + ")")
    goal = "    (\n" + c["retained_parent_goal"] + "\n    ) ∧ (\n" + added + "\n    )"
    expanded_goal = "    (\n" + c["retained_expanded_parent_goal"] + "\n    ) ∧ (\n" + expanded_added + "\n    )"
    example = "example\n" + c["original_public_arguments"] + " :\n" + expanded_goal + " := by\n  exact " + c["endpoint"] + " t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n"
    source = c["header"] + c["copied_helpers"] + "theorem " + c["theorem"] + "\n" + c["original_public_arguments"] + " :\n" + goal + " := by\n" + c["proof"] + "\n#print axioms " + c["theorem"] + "\n\nend " + c["module"] + "\n"
    audit = c["audit_header"] + example + "\n#print axioms " + c["endpoint"] + "\n"
    return {"source": source, "audit": audit, "goal": goal, "expanded_goal": expanded_goal, "added": added, "expanded_added": expanded_added, "example": example}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("input_dir")
    ap.add_argument("final_packet")
    ap.add_argument("output")
    args = ap.parse_args()
    root = pathlib.Path(args.input_dir)
    checks = []
    def check(name, value, details=None):
        row = {"name": name, "passed": bool(value)}
        if details is not None:
            row["details"] = details
        checks.append(row)
        if not value:
            raise AssertionError(json.dumps(row, ensure_ascii=False))
    authority_specs = {"SOURCE_PACKET.json": ORIGINAL_PIN, "parent_review.json": PARENT_REVIEW_PIN, "generic_review.json": GENERIC_REVIEW_PIN, "generic_checker.py": PARSER_PIN, "helper_source.lean.txt": HELPER_SOURCE_PIN, "Foundation.lean.txt": FOUNDATION_PIN, "UniformNineRun.lean.txt": PHASE_OWNER_PIN}
    authority_bytes = {}
    for name, expected in authority_specs.items():
        raw = (root/name).read_bytes()
        authority_bytes[name] = raw
        for key, value in expected.items():
            check("authority " + key + ": " + name, pin(raw)[key] == value)
    # Only this separately reviewed DATA parser is imported. No source packet
    # program, Lean module, native engine, runtime or generated driver is run.
    spec = importlib.util.spec_from_file_location("reviewed_type_parser", root/"generic_checker.py")
    g = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(g)
    original = json.loads(authority_bytes["SOURCE_PACKET.json"])
    final_raw = pathlib.Path(args.final_packet).read_bytes()
    final_packet = json.loads(final_raw)
    final_pin = pin(final_raw)
    for key, value in FINAL_PIN.items():
        check("exact corrected packet " + key, final_pin[key] == value)
    check("corrected source-only status", final_packet["status"] == "SOURCE_ONLY_UNCOMPILED_AUDIT_SCOPE_R1")
    check("complete original packet identity retained", final_packet["original_packet"] == ORIGINAL_PIN)
    files = {name: value["content"] for name, value in final_packet["files"].items()}
    original_files = {name: value["content"] for name, value in original["files"].items()}
    changed_names = [name for name in original_files if name in files and original_files[name] != files[name]]
    added_names = [name for name in files if name not in original_files]
    check("complete corrected25 file inventory", len(files) == 25)
    check("no original path deleted", all(name in files for name in original_files))
    check("only seven derived audit metadata paths change", changed_names == ["ImportedAudit.lean.txt", "CONSTRUCTION.json", "ENDPOINTS.json", "PROVENANCE.json", "verify_source.mjs", "AUTHOR_CHECKS.json", "REPRODUCTION.md"])
    check("only delta and original author history added", added_names == ["AUDIT_SCOPE_DELTA.json", "history/ORIGINAL_AUTHOR_CHECKS.json"])
    for name in original_files:
        if name not in changed_names:
            check("exact unchanged original file " + name, files[name] == original_files[name])
    check("original author check history exact", files["history/ORIGINAL_AUTHOR_CHECKS.json"] == original_files["AUTHOR_CHECKS.json"])
    for name, descriptor in final_packet["files"].items():
        for key, value in pin(descriptor["content"]).items():
            check("final file " + key + ": " + name, descriptor[key] == value)
    source, audit = files[SOURCE_NAME], files["ImportedAudit.lean.txt"]
    check("current exact module", final_packet["module"] == MODULE)
    check("source byte-for-byte original", source == original_files[SOURCE_NAME])
    check("source exact independently fixed pin", pin(source) == SOURCE_PIN)
    check("full1 and unchanged13 argument scope", final_packet["full_endpoints"] == 1 and final_packet["argument_counts"] == [13])
    c, m, prov = [json.loads(files[name]) for name in ("CONSTRUCTION.json", "ENDPOINTS.json", "PROVENANCE.json")]
    oldc = json.loads(original_files["CONSTRUCTION.json"])
    built = render(c)
    check("independent complete source reconstruction", built["source"] == source)
    check("independent complete audit reconstruction", built["audit"] == audit)
    for label, meta in (("construction", c), ("metadata", m)):
        check(label + " exact source authority", meta["source"] == pin(source))
        check(label + " exact audit authority", meta["audit"] == pin(audit))
    check("exact single qualified endpoint", m["endpoints"] == [ENDPOINT] and c["endpoint"] == ENDPOINT)
    check("metadata exact original13 binders", m["argument_counts"] == [13])
    check("metadata full1 literal example", m["type_examples"] == [built["example"]])
    check("metadata exact audit environment", m["audit_header"] == c["audit_header"])
    native_render = m["audit_header"] + "\n".join(m["type_examples"]) + "\n" + "\n".join("#print axioms " + name for name in m["endpoints"]) + "\n"
    trimmed_render = m["audit_header"] + "\n\n".join(t.rstrip() for t in m["type_examples"]) + "\n\n" + "\n".join("#print axioms " + name for name in m["endpoints"]) + "\n"
    check("native full audit renderer", native_render == audit)
    check("trimmed full audit renderer", trimmed_render == audit)
    current = public_parts(source, THEOREM)
    prior = public_parts(files["context/OriginalInlet.lean.txt"])
    prior_audit = audit_parts(files["context/OriginalInlet.ImportedAudit.lean.txt"])
    current_audit = audit_parts(audit)
    check("parent source exact pin", pin(files["context/OriginalInlet.lean.txt"]) == PARENT_SOURCE_PIN)
    check("parent full audit exact pin", pin(files["context/OriginalInlet.ImportedAudit.lean.txt"]) == PARENT_AUDIT_PIN)
    check("current public arguments exact parent bytes", current["arguments"] == prior["arguments"] == c["original_public_arguments"])
    check("current audit public arguments exact parent bytes", current_audit["arguments"] == prior_audit["arguments"] == prior["arguments"])
    binders, _ = g.split_header(current["header"])
    check("actual13 binder names/order", [n for n, _ in binders] == "t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal".split())
    for name, ty in binders:
        check("unchanged actual binder " + name, dict(g.split_header(prior["header"])[0])[name] == ty)
    check("entire source parent is literal first conjunct", wrapped_conjunction(current["goal"])[0] == prior["goal"].strip())
    check("entire expanded parent is literal first audit conjunct", wrapped_conjunction(current_audit["goal"])[0] == prior_audit["goal"].strip())
    check("recorded whole parent equals actual source bytes", c["retained_parent_goal"] == prior["goal"])
    check("recorded whole expanded parent equals actual audit bytes", c["retained_expanded_parent_goal"] == prior_audit["goal"])
    check("recorded original added conclusion equals parent second conjunct", wrapped_conjunction(prior["goal"])[1] == c["original_added_conclusion"].strip())
    check("recorded original expanded addition equals parent audit second conjunct", wrapped_conjunction(prior_audit["goal"])[1] == c["original_expanded_added_conclusion"].strip())
    for key in ["original_public_arguments", "retained_parent_goal", "retained_expanded_parent_goal", "original_added_conclusion", "original_expanded_added_conclusion", "original_new_consequence", "original_expanded_new_consequence", "new_consequence", "expanded_new_consequence", "proof", "header", "copied_helpers"]:
        check("unchanged non-audit-header construction " + key, c[key] == oldc[key])
    for prefix, old_key, new_key, actual_added in [("source", "original_new_consequence", "new_consequence", built["added"]), ("audit", "original_expanded_new_consequence", "expanded_new_consequence", built["expanded_added"])]:
        original_added = c["original_added_conclusion" if prefix == "source" else "original_expanded_added_conclusion"]
        replacement = "(" + c[old_key] + ") ∧\n            (" + c[new_key] + ")"
        check(prefix + " unique intended old consequence", original_added.count(c[old_key]) == 1)
        check(prefix + " unique exact new conjunction", actual_added.count(replacement) == 1)
        check(prefix + " exact inverse retains all old content", actual_added.replace(replacement, c[old_key]) == original_added)
    check("whole current public proof exact standalone copy", current["proof"] == files["PUBLIC_PROOF.lean.txt"] == c["proof"])
    check("new consequence standalone exact", files["NEW_CONSEQUENCE.lean.txt"] == c["new_consequence"] + "\n")
    check("expanded consequence standalone exact", files["EXPANDED_NEW_CONSEQUENCE.lean.txt"] == c["expanded_new_consequence"] + "\n")
    generic_review = json.loads(authority_bytes["generic_review.json"])
    parent_review = json.loads(authority_bytes["parent_review.json"])
    check("generic actual independent225+22 authority", generic_review["checks"] == 225 and generic_review["findings_count"] == 22 and generic_review["status"].startswith("PASS_"))
    check("parent actual independent216+21 authority", parent_review["check_count"] == 216 and parent_review["finding_count"] == 21 and parent_review["status"].startswith("PASS_"))
    check("parent review source pin", parent_review["source"] == PARENT_SOURCE_PIN)
    check("parent review audit pin", parent_review["audit"] == PARENT_AUDIT_PIN)
    check("generic exact reviewed source", pin(files["context/PairedFirstExit.lean.txt"]) == generic_review["source"])
    check("generic exact reviewed audit", pin(files["context/PairedFirstExit.ImportedAudit.lean.txt"]) == generic_review["audit"])
    gd = g.declarations(files["context/PairedFirstExit.lean.txt"])
    defs = {}
    for name, value in gd.items():
        if value["kind"] == "def":
            params, _ = g.split_header(value["header"])
            definition = ([n for n, _ in params], g.parse_expr(value["body"]))
            defs[name] = definition
            defs[GENERIC_NAMESPACE + "." + name] = definition
            defs["P196.Direct196Nongrowth." + GENERIC_NAMESPACE + "." + name] = definition
    unexpanded = g.normalize(g.parse_expr(c["new_consequence"]), defs)
    expanded = g.normalize(g.parse_expr(c["expanded_new_consequence"]), defs)
    check("independent semantic expansion of entire new consequence", g.alpha(unexpanded) == g.alpha(expanded))
    check("seven generic definitions all independently parsed", len(defs) == 21)
    check("literal new type contains no own predicate abbreviations", not re.search(r"\bMirrored(?:SelectedExit|PairedStop|PairRecord|PairProfile|PairFrame|NinePoint|ThirdRow)\b", c["expanded_new_consequence"]))
    check("source entire retained scope opens", re.findall(r"(?m)^open .+$", source) == re.findall(r"(?m)^open .+$", files["context/OriginalInlet.lean.txt"]))
    original_audit = original_files["ImportedAudit.lean.txt"]
    delta = json.loads(files["AUDIT_SCOPE_DELTA.json"])
    oldm = json.loads(original_files["ENDPOINTS.json"])
    oldprov = json.loads(original_files["PROVENANCE.json"])
    parent_opens = re.findall(r"(?m)^open .+\n", files["context/OriginalInlet.ImportedAudit.lean.txt"])
    expected_block = "".join(parent_opens[1:])
    check("scope block exactly five inherited parent opens", delta["added_block"] == expected_block and len(parent_opens) == 6)
    check("scope block exactly336 UTF8 bytes", pin(expected_block)["bytes"] == 336 == delta["added_bytes"])
    check("scope block appears once in corrected audit", audit.count(expected_block) == 1)
    check("complete audit exact inverse after one scope insertion", audit.replace(expected_block, "", 1) == original_audit)
    check("delta original audit pin", delta["old_audit"] == pin(original_audit))
    check("delta current audit pin", delta["new_audit"] == pin(audit))
    check("delta unchanged source pin", delta["source_unchanged"] == SOURCE_PIN)
    check("all construction fields except audit environment and pin unchanged", {k:v for k,v in c.items() if k not in {"audit_header","audit"}} == {k:v for k,v in oldc.items() if k not in {"audit_header","audit"}})
    check("all endpoint metadata except audit environment and pin unchanged", {k:v for k,v in m.items() if k not in {"audit_header","audit"}} == {k:v for k,v in oldm.items() if k not in {"audit_header","audit"}})
    check("all original provenance unchanged", {k:v for k,v in prov.items() if k != "audit_scope_r1"} == oldprov)
    check("provenance exact audit scope delta pin", prov["audit_scope_r1"]["delta"] == pin(files["AUDIT_SCOPE_DELTA.json"]))
    check("scope repair makes no native failure claim", prov["audit_scope_r1"]["native_failure_claim"] is False and delta["native_executions"] == 0)
    check("literal complete example unchanged by scope repair", m["type_examples"] == oldm["type_examples"])
    check("current full audit inherits exact parent environment", current_audit["header"].replace(MODULE, prov["parent"]["module"], 1) == prior_audit["header"])
    check("original audit-scope blocker preserved", NEEDED_OPEN not in original_audit and len(re.findall(r"(?<![A-Za-z0-9_.])alternatingPhase\b", original_audit)) == 205)
    check("corrected audit resolves exact inherited phase name", NEEDED_OPEN in current_audit["header"])
    check("full literal audit type unchanged by scope repair", audit_parts(original_audit)["goal"] == current_audit["goal"])
    check("public audit arguments unchanged by scope repair", audit_parts(original_audit)["arguments"] == current_audit["arguments"])
    check("all bare phase references preserved", len(re.findall(r"(?<![A-Za-z0-9_.])alternatingPhase\b", audit)) == 205)
    foundation = authority_bytes["Foundation.lean.txt"].decode()
    check("Foundation does not supply the missing phase name", "alternatingPhase" not in foundation)
    phase_owner = authority_bytes["UniformNineRun.lean.txt"].decode()
    check("phase name declared inside exact UniformNineRun namespace", "namespace P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun\n" in phase_owner and "def alternatingPhase (k : Nat) : Nat → Nat\n  | 0 => k\n  | n+1 => 9 - alternatingPhase k n" in phase_owner)
    helper_source = authority_bytes["helper_source.lean.txt"].decode()
    current_decls = g.declarations(source)
    names = ["reflected_carry", "nongrowth_equation", "initial_successor_low_two"]
    check("exact three private helpers plus one public theorem", list(current_decls) == names + [THEOREM])
    helper_parts = []
    for name in names:
        raw_helper = files["copied/" + name + ".lean.txt"]
        authority = prov["private_prefix_helpers"]["helpers"][name]
        check(name + " complete declared copy", current_decls[name]["raw"].strip() == raw_helper.strip())
        check(name + " exact helper content authority", raw_helper == authority["content"])
        check(name + " exact helper hash authority", pin(raw_helper) == authority["pin"])
        check(name + " exact original source slice", helper_source[authority["start"]:authority["end"]].rstrip() + "\n\n" == raw_helper)
        check(name + " private status", current_decls[name]["private"] and current_decls[name]["kind"] == "theorem")
        helper_parts.append(raw_helper.rstrip())
    check("whole helper block exactly three copies", "\n\n".join(helper_parts) + "\n\n" == c["copied_helpers"])
    check("copied helper source full pin", prov["private_prefix_helpers"]["source"] == HELPER_SOURCE_PIN)
    h = files["copied/initial_successor_low_two.lean.txt"]
    helper_checks = {
        "original room only6<=L": "(hL : 6≤L)" in h and "have hi : 1<L := by omega" in h,
        "actual U1 carry from U0=1": "change (u 0+0)/10=0\n    rw [hFirst]" in h,
        "actual U2 carry from U1=7": "change (u 1+carry u 1)/10=0\n    rw [hSecond,hLowOne]" in h,
        "actual reflected inner carry bounded": "carry_bounded u L hu.2.2.1 (L-2) (Nat.sub_le _ _)" in h,
        "reflected carry uses same U width": "reflected_carry u L 1 hu hi" in h,
        "actual reflected quotient vanishes": "have hDiv : (7+carry u (L-2))/10=0 := by omega" in h,
        "actual nongrowth equation at column1": "nongrowth_equation u L 1 hu hi hU0" in h,
        "actual T1 equation retains inner carry": "2*u 1+carry u 1+carry u (L-2) at hColumn" in h,
        "T admissibility from unchanged actual next width": "have hWidth : nextWidth u L=L := by simp [nextWidth,hU0]" in h and "NormalizationBridge.admissible_next u L hu" in h,
        "actual T1 carry bounded": "carry_bounded T L hT.2.2.1 1 (Nat.le_of_lt hi)" in h,
        "actual T2 derived from forward quotient": "change (T 1+carry T 1)/10=1\n  omega" in h,
    }
    for name, value in helper_checks.items():
        check(name, value)
    for name in ["carry_bounded", "next_column_no_overflow", "canonical_admissible", "admissible_next"]:
        check("Foundation actual API " + name, bool(re.search(r"\b(?:theorem|def) " + name + r"\b", foundation)))
    proof = c["proof"]
    outer = "hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile,hAfter,hNo,hNext,hSecondGap,hNoSecond".split(",")
    inner = "hEightSeed,hPhaseFour,hFA,hfg,hag,heg,hfa,hae,heu,hFrame,n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned,hReturnedWidth,hFourFollowing,hMirrored,hInlet".split(",")
    compact = re.sub(r"\s+", "", proof)
    check("whole parent direct first return", "refine⟨hparent,?_⟩" in compact)
    check("same outer witnesses received once", "obtain⟨" + ",".join(outer+["hRun"]) + "⟩:=" in compact)
    check("all outer fields returned with same x/r", "refine⟨" + ",".join(outer+["?_"]) + "⟩" in compact)
    check("same original n and whole run received once", "obtain⟨" + ",".join(inner) + "⟩:=" in compact)
    check("whole original run and inlet returned before new result", "refine⟨" + ",".join(inner+["?_"]) + "⟩" in compact)
    check("new count is pairs, not replacement n", "∃ pairs," in c["new_consequence"] and "∃ n," not in c["new_consequence"])
    selected_fields = ["k≤selected", "selected<L", "Q selected=10 ∨ Q selected=11 ∨ Q selected=14", "Q (selected-1)=9", "carry Q selected=0", "carry Q (L-(selected-1))=1", "carry S selected=1", "carry S (L+1-selected)=0", "carry Z selected=1", "carry Z (L+1-selected)=0", "∀ p, k≤p → p<selected → Q p=9"]
    for field in selected_fields:
        check("unchanged selected field: " + field, field in c["original_new_consequence"] and field in c["new_consequence"] and field in proof)
    proof_checks = {
        "same original13 argument parent call": "t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal" in proof,
        "same current actual row": "let u := columnSum d L" in proof,
        "current canonical admissibility": "NormalizationBridge.canonical_admissible (orbit 196 t) d L hd" in proof,
        "original prefix retained without strengthening": "[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp" in proof,
        "first two prefix equalities projected": "List.cons.inj hOriginalPrefix" in proof and "List.cons.inj hFirstPrefix.2" in proof,
        "T-low2 derived without new public binder": "initial_successor_low_two u L huAdm hL hcU hFirstPrefix.1 hSecondPrefix.1" in proof,
        "same actual E row canonical admissibility": "NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he" in proof,
        "same U5 guard": "intro hFive" in proof and "u (((x+2)+n)+1)=5 →" in c["new_consequence"],
        "same Q4 and Q9 guards": "Q j=4 → Q m=9 →" in c["new_consequence"] and "intro hQFour hQNine selected hSelectedExit" in proof,
        "selected is supplied universally": "∀ selected," in c["new_consequence"] and "obtain ⟨selected" not in proof,
        "actual strict selected inequality from original inlet": "hSelectedStrict selected hSelectedExit" in proof,
        "retained20 inlet fields projected": "_hAPrevious,_hAPreviousBound⟩ := hPointCopy" in proof,
        "actual E8 and back0 explicitly normalized": "change columnSum e E k=8 at hEValue" in proof and "change carry (columnSum e E) (E-k)=0 at hEBack" in proof,
        "actual E low0 explicitly normalized": "change carry (columnSum e E) (k+1)=0 at hELowNext" in proof,
        "matched E8/17 value derived from actual E8/back0": "rw [hEBack]\n    exact hEValue" in proof,
        "matched E low/back derived from same zero equalities": "hELowNext.trans hEBack.symm" in proof,
        "all actual six UTR entry cuts used in correct order": "⟨hEFrame,hELowFrame,hUL,hUB,hTL,hTB,hRL,hRB⟩" in proof,
        "whole selected certificate is definitional input": "MirroredSelectedExit u L k selected :=\n    hSelectedExit" in proof,
        "original prefix starts at same k": "(Nat.le_succ k)" in proof,
        "pair frontier bounded by selected from strict original inlet": "(Nat.succ_le_of_lt hStrict)" in proof,
        "generic call exactly once": proof.count(".mirrored_paired_first_non_nine") == 1,
        "no scalar automation in actual public proof": not re.search(r"\b(?:omega|decide|interval_cases)\b", proof),
        "no new U9 assumption": "u (k+1)=9" not in c["new_consequence"] and "u k=9 →" not in c["new_consequence"],
        "no selected witness replacement": not re.search(r"(?:choose|Classical\.choose|obtain ⟨selected)", proof),
    }
    for clock in ["change carry u L=0 at hcU", "change carry T L=0 at hcT", "change carry R L=0 at hcR"]:
        proof_checks["exact actual clock normalization " + clock] = clock in proof
    for name, value in proof_checks.items():
        check(name, value)
    generic_terms = ["columnSum e E", "u", "E", "L", "k", "k", "selected", "heAdm", "huAdm", "hLE", "heg", "heu", "hcU", "hcT", "hcR", "hTTwo", "hPairFrame", "Nat.le_succ k", "Nat.succ_le_of_lt hStrict", "hSelectedGeneric"]
    check("exact20 independently expected generic arguments", [x["term"] for x in prov["generic_call"]] == generic_terms)
    check("actual generic invocation byte pattern", "(columnSum e E) u E L k k selected heAdm huAdm hLE heg heu\n    hcU hcT hcR hTTwo hPairFrame (Nat.le_succ k) (Nat.succ_le_of_lt hStrict)\n    hSelectedGeneric" in proof)
    check("generic public20 authority", len(g.split_header(gd["mirrored_paired_first_non_nine"]["header"])[0]) == 20)
    for arg in prov["generic_call"]:
        check("generic argument " + str(arg["argument"]) + " explicit derivation", bool(arg["derivation"]))
    check("exact two source imports", re.findall(r"(?m)^import (\S+)$", source) == c["imports"] == m["imports"])
    check("single public source query", re.findall(r"(?m)^#print axioms (\S+)$", source) == [THEOREM])
    check("single qualified full audit query", re.findall(r"(?m)^#print axioms (\S+)$", audit) == [ENDPOINT])
    check("exact one full audit example", audit.count("\nexample\n") == 1)
    for kind, text in [("source", source), ("audit", audit)]:
        clean = g.without_comments(text)
        for word in ["sorry", "admit", "native_decide", "run_cmd", "run_elab", "run_meta", "addDecl", "addAndCompile", "implemented_by", "unsafe", "modifyEnv", "setEnv", "initialize", "builtin_initialize", "elab_rules", "extern", "by_contra"]:
            check(kind + " guard " + word, not re.search(r"\b" + word + r"\b", clean))
        check(kind + " no custom axiom declaration", not re.search(r"(?m)^\s*axiom\s", clean))
        check(kind + " no evaluation command", "#eval" not in clean)
        check(kind + " balanced parentheses", clean.count("(") == clean.count(")"))
        for option in ["autoImplicit false", "Elab.async false", "maxRecDepth 100000", "maxHeartbeats 4000000"]:
            check(kind + " strict option " + option, text.count("set_option " + option) == 1)
    check("frozen source-only actions", all(prov["execution"][name] == 0 for name in ["native_runs", "provider_original_reads", "ref_mutations", "main_writes"]))
    findings = [
        {"id":"independence","finding":"Direct authored this new actual attachment. Verification Route independently reviewed the new proof/API, complete retained-parent bytes, private helper derivation and expanded audit. The prior generic225+22 and Support parent216+21 reports remain separate authorities."},
        {"id":"scope","finding":"The original13 public arguments are unchanged, including the actual current canonical row, six-column prefix, six clock conditions and palindrome hypothesis. No successor room, first-U9 or additional orbit premise is introduced."},
        {"id":"whole-parent","finding":"The entire original097ee theorem is returned directly as the first conjunct. Its complete source goal and full expanded audit goal are retained literally."},
        {"id":"same-witnesses","finding":"The new branch receives and returns the same x,r and original n. Every original outer field and every inner run/inlet field is retained. The fresh existential is named pairs and does not replace n."},
        {"id":"same-selected","finding":"The conclusion is universal in the originally supplied selected Q exit. All11 certificate fields are unchanged, including previous9, six actual exit cuts and the full prior-nine prefix. No new exit witness is chosen."},
        {"id":"prefix","finding":"Two List.cons.inj projections from the original exact prefix supply U0=1 and U1=7. These are existing assumptions, not a new profile or an inferred complete word."},
        {"id":"low-carries","finding":"The helper obtains actual carryU1=0 and carryU2=0 by the forward recurrence. At column1, the actual reflected inner carry is bounded by1, so carryU(L-1)=0."},
        {"id":"T-column","finding":"The same nongrowth equation gives T1=14+carryU(L-2). U nongrowth preserves widthL and supplies actual T admissibility; carryT1<=1 then gives carryT2=1 by the forward quotient. All bounds refer to actual row carries."},
        {"id":"helper-custody","finding":"All three private helpers are copied exactly from the independently fetched source4c267ab8 after documented separator whitespace normalization. Their mathematics and Foundation APIs were checked here; no native acceptance is inferred from that source-only owner."},
        {"id":"actual-frame","finding":"The retained20-field inlet point gives E_k=8, E-back_k=0 and E-low_(k+1)=0, plus outgoing U/T/R low010/back101. These derive the full matched E8/17 frame at the same actual k."},
        {"id":"scope-aliases","finding":"The public proof explicitly normalizes actual U/T/R clocks and the three E equalities. The source retains the exact parent open namespaces, so existing profile and phase names retain their original scope."},
        {"id":"room","finding":"The original inlet proves k<selected for the supplied Q certificate. Nat.succ_le_of_lt supplies k+1<=selected, while Nat.le_succ preserves the original prefix startk. The generic theorem derives all further room internally."},
        {"id":"canonical-context","finding":"Current U admissibility is obtained from the original canonical d row. E admissibility uses the same retained e row at t-1. WidthL=E+1, E growth and actual coefficient agreement are passed unchanged."},
        {"id":"generic-call","finding":"Exactly one20-argument generic call uses actual(columnSum e E),u,E,L,startk,frontierk and the unchanged selected witness. All premises are supplied by the retained parent or the derived initial T carry."},
        {"id":"retained-results","finding":"The generic result preserves the whole selected certificate and supplies indexed complete prior pair records, every earlier full nine point, the first U-non9 stop and both strict-Q9/same-selected10/11/14 alternatives."},
        {"id":"audit-expansion","finding":"The entire new consequence was independently parsed and expanded from the seven reviewed generic definitions. Its literal expanded result is equal under local-let reduction and bound-variable renaming. The much larger original audit is reused only after exact byte comparison with its separately reviewed parent."},
        {"id":"scope-blocker","finding":"The original3c13 audit omitted the UniformNineRun open while retaining205 bare alternatingPhase references. This is a static scope blocker, not an observed compiler failure. The successor restores the needed inherited scope without changing source, public types or proof bodies."},
        {"id":"inverse","finding":"Removing only the new attached conjunction recovers the exact original nested source and expanded-audit additions. The original inlet result remains intact inside the strengthened branch."},
        {"id":"limits","finding":"Strict source/audit options remain autoImplicit=false, Elab.async=false, maxRecDepth100000 and maxHeartbeats4000000. No holes, custom axioms or native decision shortcuts occur."},
        {"id":"nonclaims","finding":"No global realization, A-base descent, unconditional orbit persistence, actual196 resolution or new native acceptance is asserted. This is the earliest actual inlet attachment, not a stronger downstream context substituted for it."},
        {"id":"pending-suppliers","finding":"The generic bridge and remaining Physical4 suppliers still require their own genuine native admission. This source review does not create accepted objects or authorize a successor run."},
        {"id":"execution","finding":"Only Python data/hash parsing and deterministic source/API checks were executed. No Lean/compiler/checker, object replay, provider-original acquisition, branch/ref mutation or main write occurred."},
    ]
    report = {"schema":"p196-independent-actual-paired-u-first-exit-source-review-v1", "status":"PASS_COMPLETE_ACTUAL_ATTACHMENT_FULL1_SAME_X_R_N_SELECTED_SOURCE_ONLY", "reviewer":"/root/verification_route", "source_author":"/root/direct196_frontier", "delegation":{"parent":"/root","task":"Independent earliest actual inlet attachment review after generic225+22"}, "packet":final_pin, "original_packet":ORIGINAL_PIN, "module":MODULE, "source":pin(source), "audit":pin(audit), "full_endpoints":1, "endpoints":[ENDPOINT], "argument_counts":[13], "checks":len(checks), "results":checks, "findings_count":len(findings), "findings":findings, "complete_public_arguments":current["arguments"], "complete_literal_audit_example":built["example"], "public_proof":pin(proof), "new_consequence":pin(c["new_consequence"]), "expanded_new_consequence":pin(c["expanded_new_consequence"]), "parent_source_review":PARENT_REVIEW_PIN, "generic_source_review":GENERIC_REVIEW_PIN, "independent_parser":PARSER_PIN, "copied_helper_owner":HELPER_SOURCE_PIN, "authority_inputs":authority_specs, "files":{name:pin(text) for name,text in files.items()}, "execution":{"python_data_checks":True,"payload_code_executed":False,"native_runs":0,"provider_original_reads":0,"ref_mutations":0,"main_writes":0}, "native_acceptance":False, "source_correction_required":False, "original_audit_scope_blocker_resolved":True, "executed_program":pin(pathlib.Path(__file__).read_bytes())}
    pathlib.Path(args.output).write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"status":report["status"],"checks":len(checks),"findings":len(findings),"report":pin(pathlib.Path(args.output).read_bytes())},ensure_ascii=False))


if __name__ == "__main__":
    main()
