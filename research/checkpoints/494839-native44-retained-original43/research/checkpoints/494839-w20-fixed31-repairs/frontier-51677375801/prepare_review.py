#!/usr/bin/env python3
"""Source-only preservation checks for actual failed31 proof repairs. No Lean."""
import difflib
import hashlib
import json
from pathlib import Path
import re
import shutil

ROOT = Path(__file__).resolve().parent
RAW = Path("/tmp/p196_fixed31_failed9_51677375801/raw")
NAMES = ["Terminal48B14BackFinite", "Terminal48C14BackFinite", "Terminal43NineCut"]
EXPECTED = {
 "Terminal48B14BackFinite": ("090254359f40534509bf050773be69ec58181cbd", "6a59c1896d98f58c0159f39031c208ae45fd3c54", 14),
 "Terminal48C14BackFinite": ("b2d4a2e315e994924abb10eac60eff30468cb1f5", "5ecb99120cc14513ffa521bafae99da228aef898", 13),
 "Terminal43NineCut": ("d515b2d8bb83b0ef1c2003efb73bca0cebd0e98f", "f77899b34f878e7103148b865c6a3842460a3708", 1),
}

def pin(data):
 return {"git_blob": hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
         "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}

def contracts(text):
 out = {}
 for match in re.finditer(r"^theorem ([A-Za-z0-9_]+)", text, re.M):
  stop = text.index(":= by", match.start())
  out[match.group(1)] = text[match.start():stop]
 return out

def outside_public_proof_bodies(text):
 lines = text.splitlines(keepends=True)
 result, i = [], 0
 while i < len(lines):
  if not lines[i].startswith("theorem "):
   result.append(lines[i]); i += 1; continue
  while ":= by" not in lines[i]:
   result.append(lines[i]); i += 1
  result.append(lines[i]); i += 1
  while i < len(lines) and (not lines[i].strip() or lines[i][0].isspace()):
   i += 1
  result.append("<PUBLIC_PROOF_BODY>\n")
 return "".join(result)

rows, differences = {}, []
(ROOT/"evidence").mkdir(exist_ok=True)
for name in NAMES:
 old = (ROOT/"original"/(name+".lean.txt")).read_bytes()
 new = (ROOT/"candidate"/(name+".lean.txt")).read_bytes()
 old_s, new_s = old.decode(), new.decode()
 old_pin, new_pin = pin(old), pin(new)
 assert old_pin["git_blob"] == EXPECTED[name][0]
 assert new_pin["git_blob"] == EXPECTED[name][1]
 assert contracts(old_s) == contracts(new_s)
 assert outside_public_proof_bodies(old_s) == outside_public_proof_bodies(new_s)
 assert not re.search(r"\b(?:sorry|admit|native_decide)\b", new_s)
 assert not re.search(r"^\s*axiom\s", new_s, re.M)
 errors, raw_pins = [], {}
 for suffix in [".stdout.jsonl", ".stderr.log"]:
  source = RAW/(name+suffix)
  data = source.read_bytes()
  shutil.copyfile(source, ROOT/"evidence"/source.name)
  raw_pins[source.name] = pin(data)
  if suffix == ".stdout.jsonl":
   for line in data.decode().splitlines():
    try:
     item = json.loads(line)
    except json.JSONDecodeError:
     continue
    if item.get("severity") == "error":
     errors.append({"line": item["pos"]["line"], "column": item["pos"]["column"],
                    "message": item["data"]})
 assert len(errors) == EXPECTED[name][2]
 assert not (RAW/(name+".stderr.log")).read_bytes()
 differences.extend(difflib.unified_diff(old_s.splitlines(True), new_s.splitlines(True),
  fromfile="original/"+name+".lean.txt", tofile="candidate/"+name+".lean.txt"))
 rows[name] = {"old": old_pin, "candidate": new_pin,
  "public_statement_count": len(contracts(old_s)),
  "public_statements_byte_equal": True,
  "all_source_outside_public_proof_bodies_byte_equal": True,
  "diagnostic_errors": errors, "raw_diagnostics": raw_pins}
(ROOT/"DIFF.patch").write_text("".join(differences))
receipt = {"schema":"p196-actual-failed31-proof-repair-source-check-v1",
 "status":"PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED",
 "original_canonical_run":51673925052, "diagnostic_run":51677375801,
 "diagnostic_job":159744143644, "diagnostic_artifact":17804439247,
 "modules": rows, "diff": pin((ROOT/"DIFF.patch").read_bytes()),
 "actions":{"source_checks":True,"compiler":False,"replay":False,"census":False,
            "solver":False,"cache_install":False,"ledger_write":False,"ref_mutation":False}}
(ROOT/"SOURCE_CHECK.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
print(json.dumps({"status":receipt["status"], "receipt":pin((ROOT/"SOURCE_CHECK.json").read_bytes()),
 "diff":receipt["diff"], "modules":list(rows)},indent=2))
