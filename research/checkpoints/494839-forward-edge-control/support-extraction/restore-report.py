from pathlib import Path
import base64, gzip, hashlib
p = Path(__file__).resolve().parent
data = gzip.decompress(base64.b64decode((p / "support-report.json.gz.b64").read_text()))
assert len(data) == 182085
assert hashlib.sha256(data).hexdigest() == "c38cac11ad77e6750e18c10b17173afff268877203b3de579b9b7686756fc3c9"
(p / "support-report.json").write_bytes(data)
print("Restored exact support-report.json")
