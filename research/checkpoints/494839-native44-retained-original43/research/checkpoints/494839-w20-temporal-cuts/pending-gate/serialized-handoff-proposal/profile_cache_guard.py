import hashlib, json, os
from pathlib import Path

key = "w20-window-profile-e3daa7fa3883510d57441a65b93c2f9e4057f73a-51552516458-1"
assert os.environ.get("PROFILE_CACHE_HIT") == "true", "exact accepted cache was not restored; no build permitted"
assert os.environ.get("RESTORED_PROFILE_CACHE_KEY") == key, "restored cache key differs; no build permitted"
receipt = json.loads(Path("reports/research/W20PrefixWindow45/verification-fresh-e3daa7fa.json").read_text())
binding_path = Path(os.environ["RUNNER_TEMP"], "w20-temporal-cuts-cache-binding.json")
binding = json.loads(binding_path.read_text())
ledger = json.loads(Path("lean/.lake/kernel-replay-ok.json").read_text())
toolchain = Path("lean/lean-toolchain").read_text().strip()
accepted = receipt["phases"]["kernel_replay"]["accepted_module_keys"]
verified = {}
for module in binding["profile_modules"]:
    base = Path("lean/.lake/build/lib/lean").joinpath(*module.split("."))
    h = hashlib.sha256(toolchain.encode())
    with Path(str(base) + ".olean").open("rb") as src:
        for block in iter(lambda: src.read(1 << 20), b""):
            h.update(block)
    trace = Path(str(base) + ".trace")
    if trace.exists():
        h.update(trace.read_bytes())
    actual = h.hexdigest()
    assert actual == accepted[module] == ledger.get(module), "cached accepted object/trace/ledger mismatch: " + module
    verified[module] = actual
binding.update(status="accepted-profile-source-and-cache-validated",
               restored_cache_key=key, accepted_module_keys=verified)
binding_path.write_text(json.dumps(binding, indent=2) + "\n")
print("Exact accepted cache and all 11 profile object/trace/ledger identities matched; canonical verification may proceed.")
