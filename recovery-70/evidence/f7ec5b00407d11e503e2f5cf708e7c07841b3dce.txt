#!/usr/bin/env python3
"""Load the exact native7 implementation without invoking any old entrypoint."""
from pathlib import Path
import hashlib
import importlib.util
import json

PACKAGE = Path(__file__).resolve().parent
PREVIOUS = PACKAGE.parent / "public-p196-completed-common05"
MANIFEST_PIN = {"bytes":1903,"sha256":"3790f976cd6ebbb94ee8d4d1eed2f1844a85ef5a0488b9a68b81ee2a7d67c1c4","git_blob":"a29b92d70caa8e28072fc18206fdf85526d006e0"}
ROOT_PIN = {"bytes":7078,"sha256":"da2d46843a3032d0bb76a97cf3da070069438f7e40714f3e983193ca6c963145","git_blob":"01b3ede3c596860f002255afba0830fabc1a3fae"}
NATIVE_PIN = {"bytes":28203,"sha256":"4be59e6349a080c95230f7c939c45b4bf184858aa16a98ee824fbd865d776e32","git_blob":"b2e37bd0a41d52e438a789acbde1f9ea9980421f"}
NAMES = {"common05_bootstrap.py","common05_core.py","common05_delivery.py","common05_native.py","common05_transport.py","configuration.json","run6-providers.json","source-repairs.json","test_common05.py"}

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
        raise ValueError("Exact immutable sibling native7 package")
    body=raw(PREVIOUS/"controls.json")
    if identity(body)!=MANIFEST_PIN:raise ValueError("Exact native7 complete control manifest")
    value=json.loads(body)
    if value.get("schema")!="p196.public-native.completed-run6-controls.v1" or set(value.get("files",{}))!=NAMES:
        raise ValueError("Exact nine previous control roles")
    for name,pin in value["files"].items():
        if identity(raw(PREVIOUS/name))!=pin:raise ValueError("Complete previous control: "+name)
    if identity(raw(PREVIOUS/"Root-INPUT.json"))!=ROOT_PIN:raise ValueError("Genuine completed native7 Root input")
    return value

PREVIOUS_MANIFEST = previous_manifest()
if PREVIOUS_MANIFEST["files"]["common05_native.py"]!=NATIVE_PIN:
    raise ValueError("Exact antecedent native implementation")
_spec=importlib.util.spec_from_file_location("euler_orders_previous_native",PREVIOUS/"common05_native.py")
N=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(N)
C,P,S,V,D=N.C,N.P,N.S,N.V,N.D
R7,X7=N.R,N.X
A=N.A
R2,X2=N.R2,N.X2

def previous_data():
    previous_manifest()
    configuration=N.B.regular_json(PREVIOUS/"configuration.json")[1]
    held=R7.data(configuration)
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
