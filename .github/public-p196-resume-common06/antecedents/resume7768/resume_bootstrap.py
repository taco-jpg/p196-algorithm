#!/usr/bin/env python3
"""Load exact existing clean/shared verification controls; no acquisition at import."""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys
PACKAGE=Path(__file__).resolve().parent
ANTECEDENTS=PACKAGE/"antecedents"
CLEAN=ANTECEDENTS/"public-p196-clean7768"
RUNTIME=PACKAGE/"runtime"
BOOTSTRAP_PIN={"bytes":3141,"sha256":"ede0f3e5d344f1e27611235fcdf36cda3a888b933843c76635dbf9e793168721","git_blob":"852e5014bcff4f8496aed3ed5ff92fbaba4084c3"}
CORE_PIN={"bytes":30738,"sha256":"6354a766f3ccf3d127f1d7a653ccc1a427104ee50c6e8d95e6b7a6957c003c6b","git_blob":"eef12f6e044cfec0d4e547ca33c65df39ccb1cf4"}
CURRENT_MANIFEST_PIN={"bytes":2100,"sha256":"a46c1bd14597ab321568aab3a503be6d14009fbfbe729ba49e95687af06c0fc3","git_blob":"a9adb369c44d45eb46165bc298bc1c0dacea47d7"}
CURRENT_DRIVER_PIN={"bytes":47316,"sha256":"af69e41f10c9561a16a31fee681654ccb8ac2028bc167c7f7cd83a71c91088db","git_blob":"1a9183642f6e5127ecac533022ee74c69a823735"}
CURRENT_RUNTIME_DESCRIPTOR={"schema":"p196.resume7768.current-branch-only-runtime.v1","original_branch":"organization/synthetic-migration-fixtures-01","current_branch":"organization/physical-reorganization-checkpoint-35","before":{"bytes":47310,"sha256":"d6023576116a126357a9ca4e19447d7a283cdd30eff02467071c630a07dbf332","git_blob":"c82f286996a8c3159afed21c41abbcae73b66c83"},"after":{"bytes":47316,"sha256":"af69e41f10c9561a16a31fee681654ccb8ac2028bc167c7f7cd83a71c91088db","git_blob":"1a9183642f6e5127ecac533022ee74c69a823735"},"original_manifest":{"bytes":2100,"sha256":"5e5c8bbe85c092682241e62605d0967b08377793baf04d8c53d47f0ad4fdc136","git_blob":"83a0acdefbcad1650b70458b5884286e5c60769a"},"current_manifest":{"bytes":2100,"sha256":"a46c1bd14597ab321568aab3a503be6d14009fbfbe729ba49e95687af06c0fc3","git_blob":"a9adb369c44d45eb46165bc298bc1c0dacea47d7"},"source_pair":{"bytes":101077,"sha256":"80b1071be300d46c60b2146680ef79237d9e314523538d4201892b48aa63ea23","git_blob":"5d1429ca89b74f12b7a9b8054a93de6e00892cea"}}
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def load(path,expected,namespace):
    path=Path(path)
    if path.is_symlink() or not path.is_file() or path.stat().st_size>16777216:
        raise ValueError("Whole ordinary bounded resumed control")
    raw=path.read_bytes()
    if pin(raw)!=expected:raise ValueError("Exact whole resumed control: "+path.name)
    key=namespace+"_"+expected["git_blob"];old=sys.modules.get(key)
    if old is not None:
        if getattr(old,"__file__",None)!=str(path.resolve()) or getattr(old,"_resume_identity",None)!=expected or path.read_bytes()!=raw:
            raise ValueError("No substituted verified current module")
        return old
    spec=importlib.util.spec_from_file_location(key,path.resolve());value=importlib.util.module_from_spec(spec)
    sys.modules[key]=value
    try:
        spec.loader.exec_module(value)
        if path.read_bytes()!=raw:raise ValueError("Source changed during authenticated import")
        value._resume_identity=expected
    except BaseException:
        if sys.modules.get(key) is value:sys.modules.pop(key,None)
        raise
    return value
if ANTECEDENTS.is_symlink() or ANTECEDENTS.resolve().parent!=PACKAGE or CLEAN.is_symlink() or CLEAN.resolve().parent!=ANTECEDENTS:
    raise ValueError("Exact nested literal antecedent packages")
B=load(CLEAN/"clean_bootstrap.py",BOOTSTRAP_PIN,"resume_literal_clean_bootstrap")
K=load(CLEAN/"clean_core.py",CORE_PIN,"resume_literal_clean_core")
def current_shared_manifest():
    if RUNTIME.is_symlink() or RUNTIME.resolve().parent!=PACKAGE:raise ValueError("Exact current branch Runtime package")
    raw=B.raw_file(RUNTIME/"control_manifest.json")
    if pin(raw)!=CURRENT_MANIFEST_PIN:raise ValueError("Whole current branch-only manifest")
    value=json.loads(raw)
    if value.get("schema")!="p196.public-full.control-files.v1" or set(value.get("files",{}))!=set(B.SHARED_MANIFEST["files"]):
        raise ValueError("Complete literal shared control domain")
    for name,identity in value["files"].items():
        if Path(name).name!=name or pin(B.raw_file(RUNTIME/name))!=identity:raise ValueError("Exact current Runtime dependency")
        expected=CURRENT_DRIVER_PIN if name=="public_full_verify.py" else B.SHARED_MANIFEST["files"][name]
        if identity!=expected:raise ValueError("Only current provider branch may differ")
    return value
CURRENT_SHARED_MANIFEST=current_shared_manifest()
D=load(RUNTIME/"public_full_verify.py",CURRENT_DRIVER_PIN,"resume_current_branch_driver")
C,P,S,V=D.C,D.P,D.S,D.V
def local_module(name,expected):
    if Path(name).name!=name:raise ValueError("Exact resumed role name")
    return load(PACKAGE/name,expected,"resume_current")
