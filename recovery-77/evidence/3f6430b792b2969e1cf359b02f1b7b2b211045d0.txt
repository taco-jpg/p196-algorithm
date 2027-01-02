#!/usr/bin/env python3
"""Authenticate and load the literal Native11 implementation once per process."""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys

PACKAGE=Path(__file__).resolve().parent
PREVIOUS=PACKAGE.parent/"public-p196-existence-continuation"
MANIFEST_PIN={"bytes":2109,"sha256":"b9ae5ff32bd1b7ca7b2e9b095edcdebf8295079f0a6bd88a30ad5e34880853ea","git_blob":"af694fd438da77a915b63f8b34b5d917df049be4"}
NATIVE_PIN={"bytes":32453,"sha256":"776bdf7755d728cca6225b6d5457b83daf2e8f5b6adeeded31e9e8ec1647414b","git_blob":"9c514009c9e4cc24c0f7cd0a60dbfae2f2978e6a"}
DELIVERY_PIN={"bytes":4473,"sha256":"c723379c19844b81957d473e3dcceac772a43bc1fec1f9afdf12ad2392796bd3","git_blob":"9dfecd90e513e7ebc4f9cfcd0b34b961a05cd2f5"}

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def raw_file(path,cap=16777216):
    path=Path(path)
    if path.is_symlink() or not path.is_file() or path.stat().st_size>cap:
        raise ValueError("Ordinary complete bounded control source")
    raw=path.read_bytes()
    if len(raw)>cap:raise ValueError("Whole control source cap")
    return raw

def previous_manifest():
    if PREVIOUS.is_symlink() or PREVIOUS.resolve().parent!=PACKAGE.parent:
        raise ValueError("Exact Native11 sibling package")
    raw=raw_file(PREVIOUS/"controls.json")
    if pin(raw)!=MANIFEST_PIN:raise ValueError("Literal whole Native11 controls")
    manifest=json.loads(raw)
    expected={"existence_bootstrap.py","existence_core.py","existence_transport.py","existence_native.py",
              "existence_delivery.py","test_existence.py","configuration.json","source-repairs.json",
              "run8-providers.json","case_helpers.py"}
    if manifest.get("schema")!="p196.public-native.completed-run8-controls.v1" or set(manifest.get("files",{}))!=expected:
        raise ValueError("Exact ten antecedent Native11 roles")
    for name,identity in manifest["files"].items():
        if pin(raw_file(PREVIOUS/name))!=identity:raise ValueError("Whole antecedent Native11 body: "+name)
    if manifest["files"]["existence_native.py"]!=NATIVE_PIN or manifest["files"]["existence_delivery.py"]!=DELIVERY_PIN:
        raise ValueError("Exact old current driver and delivery interfaces")
    return manifest

def authenticated_module(path,expected,namespace):
    path=Path(path)
    raw=raw_file(path)
    if pin(raw)!=expected:raise ValueError("Whole immutable import: "+path.name)
    key=namespace+"_"+expected["git_blob"]
    old=sys.modules.get(key)
    if old is not None:
        if getattr(old,"__file__",None)!=str(path) or getattr(old,"_coherent_verified_identity",None)!=expected:
            raise ValueError("No substituted verified module cache entry")
        if raw_file(path)!=raw:raise ValueError("Cached source changed during check")
        return old
    spec=importlib.util.spec_from_file_location(key,path)
    value=importlib.util.module_from_spec(spec)
    sys.modules[key]=value
    try:
        spec.loader.exec_module(value)
        if raw_file(path)!=raw:raise ValueError("Source changed during authenticated import")
        value._coherent_verified_identity=expected
    except BaseException:
        if sys.modules.get(key) is value:sys.modules.pop(key,None)
        raise
    return value

PREVIOUS_MANIFEST=previous_manifest()
N=authenticated_module(PREVIOUS/"existence_native.py",NATIVE_PIN,"p196_coherent_native11")
C,P,S,V,D,R,X=N.C,N.P,N.S,N.V,N.D,N.R,N.X
B=N.B

def local_module(name,expected):
    if Path(name).name!=name:raise ValueError("Exact current local role")
    return authenticated_module(PACKAGE/name,expected,"p196_coherent_current")

