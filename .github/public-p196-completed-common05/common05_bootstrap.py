#!/usr/bin/env python3
"""Load the exact native6 implementation without invoking any old entrypoint."""
from pathlib import Path
import hashlib
import importlib.util
import json

PACKAGE = Path(__file__).resolve().parent
PREVIOUS = PACKAGE.parent / "public-p196-nexttrim-continuation"
MANIFEST_PIN = {"bytes":1903,"sha256":"8a19cd7bab42c3528b7e31cee0f2b7dcf74f06bad44187076f0199c3967ecf62","git_blob":"133950c35f6e6629579d6bce186d0f046433201e"}
ROOT_PIN = {"bytes":5766,"sha256":"95d7855837441d48c6ab381b7059d1645719522d37548a025a21fa51b8d857e1","git_blob":"9a70fa1316640e122a3a133808b6d60934f5e2b0"}
NATIVE_PIN = {"bytes":29080,"git_blob":"1d35487e2a3ebedfedf7d2f6e4089079db44a058","sha256":"2f0c77bd2ec68f3cfd322242bd9406d4f04b512455e69b6b8a3bd1eb4a86a913"}
NAMES = {"configuration.json","nexttrim_bootstrap.py","nexttrim_core.py","nexttrim_delivery.py","nexttrim_native.py","nexttrim_transport.py","run4-providers.json","source-repairs.json","test_nexttrim.py"}

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def raw(path, cap=16777216):
    path=Path(path)
    if path.is_symlink() or not path.is_file() or path.stat().st_size>cap:
        raise ValueError("Exact ordinary bounded previous control")
    body=path.read_bytes()
    if len(body)>cap:raise ValueError("Whole previous control bound")
    return body

def previous_manifest():
    if PREVIOUS.is_symlink() or PREVIOUS.resolve().parent != PACKAGE.parent:
        raise ValueError("Exact immutable sibling native6 package")
    body=raw(PREVIOUS/"controls.json")
    if identity(body)!=MANIFEST_PIN:raise ValueError("Exact native6 complete control manifest")
    value=json.loads(body)
    if value.get("schema")!="p196.public-native.completed-run4-controls.v1" or set(value.get("files",{}))!=NAMES:
        raise ValueError("Exact nine previous control roles")
    for name,pin in value["files"].items():
        if identity(raw(PREVIOUS/name))!=pin:raise ValueError("Complete previous control: "+name)
    if identity(raw(PREVIOUS/"Root-INPUT.json"))!=ROOT_PIN:raise ValueError("Genuine completed native6 Root input")
    return value

PREVIOUS_MANIFEST = previous_manifest()
if PREVIOUS_MANIFEST["files"]["nexttrim_native.py"]!=NATIVE_PIN:
    raise ValueError("Exact antecedent native implementation")
_spec=importlib.util.spec_from_file_location("common05_previous_native",PREVIOUS/"nexttrim_native.py")
N=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(N)
C,P,S,V,D=N.C,N.P,N.S,N.V,N.D
R6,X6=N.R,N.X
A=N.A
R2,X2=N.R2,N.X2

def previous_data():
    previous_manifest()
    configuration=N.B.regular_json(PREVIOUS/"configuration.json")[1]
    held=R6.data(configuration)
    root=N.B.regular_json(PREVIOUS/"Root-INPUT.json")[1]
    N.root_authority(root,configuration,PREVIOUS_MANIFEST["files"]["configuration.json"],MANIFEST_PIN)
    return configuration,held,root

def regular_json(path,cap=16777216):
    return N.B.regular_json(path,cap)

def local_module(name,expected):
    path=PACKAGE/name;C.match(path,expected,1048576)
    spec=importlib.util.spec_from_file_location("completed_"+name[:-3],path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value
