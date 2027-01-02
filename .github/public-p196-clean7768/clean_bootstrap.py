#!/usr/bin/env python3
"""Load the literal public compiler/verifier without any historical restore chain."""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys

PACKAGE = Path(__file__).resolve().parent
SHARED = PACKAGE.parent / "public-p196-shared"
MANIFEST_PIN = {"bytes":2100,"sha256":"5e5c8bbe85c092682241e62605d0967b08377793baf04d8c53d47f0ad4fdc136","git_blob":"83a0acdefbcad1650b70458b5884286e5c60769a"}
DRIVER_PIN = {"bytes":47310,"sha256":"d6023576116a126357a9ca4e19447d7a283cdd30eff02467071c630a07dbf332","git_blob":"c82f286996a8c3159afed21c41abbcae73b66c83"}

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def raw_file(path, cap=16777216):
    path=Path(path)
    if path.is_symlink() or not path.is_file() or path.stat().st_size>cap:
        raise ValueError("Ordinary complete bounded control source")
    raw=path.read_bytes()
    if len(raw)>cap:raise ValueError("Whole control source cap")
    return raw

def load(path, expected, namespace):
    path=Path(path).resolve();raw=raw_file(path)
    if pin(raw)!=expected:raise ValueError("Whole immutable import: "+path.name)
    key=namespace+"_"+expected["git_blob"]
    old=sys.modules.get(key)
    if old is not None:
        if getattr(old,"__file__",None)!=str(path) or getattr(old,"_clean_identity",None)!=expected:
            raise ValueError("No substituted verified module cache entry")
        if raw_file(path)!=raw:raise ValueError("Cached source changed")
        return old
    spec=importlib.util.spec_from_file_location(key,path)
    value=importlib.util.module_from_spec(spec);sys.modules[key]=value
    try:
        spec.loader.exec_module(value)
        if raw_file(path)!=raw:raise ValueError("Source changed during authenticated import")
        value._clean_identity=expected
    except BaseException:
        if sys.modules.get(key) is value:sys.modules.pop(key,None)
        raise
    return value

def shared_manifest():
    if SHARED.is_symlink() or SHARED.resolve().parent!=PACKAGE.parent:
        raise ValueError("Exact public shared sibling package")
    raw=raw_file(SHARED/"control_manifest.json")
    if pin(raw)!=MANIFEST_PIN:raise ValueError("Literal whole public control manifest")
    manifest=json.loads(raw)
    if manifest.get("schema")!="p196.public-full.control-files.v1":
        raise ValueError("Literal public control schema")
    for name,identity in manifest["files"].items():
        if Path(name).name!=name or pin(raw_file(SHARED/name))!=identity:
            raise ValueError("Whole public dependency: "+name)
    if manifest["files"].get("public_full_verify.py")!=DRIVER_PIN:
        raise ValueError("Literal full public verifier")
    return manifest

SHARED_MANIFEST=shared_manifest()
D=load(SHARED/"public_full_verify.py",DRIVER_PIN,"p196_clean_public_driver")
C,P,S,V=D.C,D.P,D.S,D.V

def local_module(name, expected):
    if Path(name).name!=name:raise ValueError("Exact current local role")
    return load(PACKAGE/name,expected,"p196_clean_current")
