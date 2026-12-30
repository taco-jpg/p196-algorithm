"""Preserve the original verifier named by the December checkpoint."""
from hashlib import sha1, sha256
from pathlib import Path
import subprocess

original = subprocess.check_output(["git", "show", "085c86967571ba6478494e78f03100df3157c750:tools/audit_preservation.py"])
assert len(original) == 5533
assert sha256(original).hexdigest() == "93f7256e2bbbea09271bf9154836438dce3a6a7ace3b7718ec089b5f080971db"
assert sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest() == "fc2a41fb27c131aa281f14ef620837d1839575b4"
retained = Path("docs/audit/history/tooling/24312e30/audit_preservation.py.original")
if retained.exists():
    assert retained.read_bytes() == original
else:
    retained.write_bytes(original)

verifier = Path("tools/audit_checkpoints.py")
source = verifier.read_text()
binding = '         "tools/research_catalog.py", "tools/source_coverage.py"}),'
selected = '         "tools/research_catalog.py", "tools/source_coverage.py", "tools/audit_preservation.py"}),'
if selected not in source:
    assert source.count(binding) == 1, "The historical tooling binding has changed"
    verifier.write_text(source.replace(binding, selected))
