#!/usr/bin/env python3
"""Load the exact native4 implementation without invoking any old entrypoint."""
from pathlib import Path
import hashlib
import importlib.util
import json

PACKAGE = Path(__file__).resolve().parent
PREVIOUS = PACKAGE.parent / "public-p196-completed-common04"
MANIFEST_PIN = {"bytes":1904,"sha256":"2d2eb4fd3c822ac98b522cef8836b1036da2f5c5ff59475ba243e475e749e9e3","git_blob":"025444c24cda264f17f84f6924a864dabfcdac14"}
ROOT_PIN = {"bytes":5407,"sha256":"64fd617af3b8cbfd016af75dab76d0942e6ad51289314a80b138814c5428066c","git_blob":"21661b33b7bf9b0b217de612a4f63d6df0498c8a"}
NATIVE_PIN = {"bytes":28199,"git_blob":"ea1915d5b219e36575275d0c5a8be4668d512e80","sha256":"f918b520be8cec73c07a61b72eaaa5123140455b224f88a045eda8072c1d8ed7"}
NAMES = {"common04_bootstrap.py","common04_core.py","common04_delivery.py","common04_native.py","common04_transport.py","configuration.json","run3-providers.json","source-repairs.json","test_common04.py"}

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
        raise ValueError("Exact immutable sibling native4 package")
    body=raw(PREVIOUS/"controls.json")
    if identity(body)!=MANIFEST_PIN:raise ValueError("Exact native4 complete control manifest")
    value=json.loads(body)
    if value.get("schema")!="p196.public-native.completed-run3-controls.v1" or set(value.get("files",{}))!=NAMES:
        raise ValueError("Exact nine previous control roles")
    for name,pin in value["files"].items():
        if identity(raw(PREVIOUS/name))!=pin:raise ValueError("Complete previous control: "+name)
    if identity(raw(PREVIOUS/"Root-INPUT.json"))!=ROOT_PIN:raise ValueError("Genuine completed native4 Root input")
    return value

PREVIOUS_MANIFEST = previous_manifest()
if PREVIOUS_MANIFEST["files"]["common04_native.py"]!=NATIVE_PIN:
    raise ValueError("Exact antecedent native implementation")
_spec=importlib.util.spec_from_file_location("common04_previous_native",PREVIOUS/"common04_native.py")
N=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(N)
C,P,S,V,D=N.C,N.P,N.S,N.V,N.D
R4,X4=N.R,N.X
R3,X3=N.B.R3,N.B.X3
A=N.A
R2,X2=N.R2,N.X2

def previous_data():
    previous_manifest()
    configuration=N.B.regular_json(PREVIOUS/"configuration.json")[1]
    held=R4.data(configuration)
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
