import ast,hashlib,json,os,pathlib
root=pathlib.Path(os.environ["GITHUB_WORKSPACE"])
packet=root/os.environ["P196_PACKET"]
raw=(packet/"gate_manifest.json").read_bytes()
assert hashlib.sha256(raw).hexdigest()==os.environ["P196_EXPECTED_MANIFEST_SHA256"]
manifest=json.loads(raw)
for row in manifest["files"]:
    rel=pathlib.PurePosixPath(row["path"])
    assert not rel.is_absolute() and all(x not in ("",".","..") for x in row["path"].split("/"))
    path=root/rel
    assert path.is_file() and not path.is_symlink()
    data=path.read_bytes()
    assert len(data)==row["bytes"] and hashlib.sha256(data).hexdigest()==row["sha256"],row["path"]
for name in ("run_gate.py","persist.py"):
    ast.parse((packet/name).read_text(),filename=name)
