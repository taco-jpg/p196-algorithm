"""Render the reviewed research workflow; this never launches it."""
import hashlib
import json
from pathlib import Path
import sys

if len(sys.argv) != 4:
    raise SystemExit("usage: render_workflow.py INPUTS.json workflow.yml.template.txt OUTPUT.yml")
inputs, template, output = map(Path, sys.argv[1:])
raw = inputs.read_bytes()
cfg = json.loads(raw)
if cfg["schema"] != "p196-w20-split-downstream-gate-v2":
    raise SystemExit("unexpected gate input schema")
text = template.read_text()
if text.count("__INPUTS_SHA256__") != 1:
    raise SystemExit("workflow must contain exactly one input digest placeholder")
rendered = text.replace("__INPUTS_SHA256__", hashlib.sha256(raw).hexdigest())
output.parent.mkdir(parents=True, exist_ok=True)
output.write_text(rendered)
print(json.dumps({"ready": cfg["ready"], "output": str(output),
                  "sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
                  "launched": False}, sort_keys=True))
