#!/usr/bin/env python3
"""Load the exact native3 implementation without invoking any old entrypoint."""
from pathlib import Path
import hashlib
import importlib.util
import json

PACKAGE = Path(__file__).resolve().parent
PREVIOUS = PACKAGE.parent / "public-p196-completed-prefix"
MANIFEST_PIN = {"bytes":1910,"sha256":"133d12d3fb7248605a4627b5576bdef48de856ed836b84aa73e7da692c7b5c54","git_blob":"9b69bfe644b73bd230e8b9e6c8bb42667dd4ed3c"}
ROOT_PIN = {"bytes":5220,"sha256":"1317caf2540357f18f5ec503069eeabda7b24da82468dc540af830a601f085b1","git_blob":"56656c7bf42f96a4b692ee4c7ea5431652ad5d57"}
NATIVE_PIN = {"bytes":28203,"sha256":"5e8948de01d7811f1316dc67f3e0d7e5f2ffa6e853ef1e46da93cea0328542cf","git_blob":"a14c9c20e0992e61db11abb875708c7a701953b4"}
NAMES = {"completed_bootstrap.py","completed_core.py","completed_delivery.py","completed_native.py","completed_transport.py","configuration.json","run2-providers.json","source-repairs.json","test_completed.py"}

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
        raise ValueError("Exact immutable sibling native3 package")
    body=raw(PREVIOUS/"controls.json")
    if identity(body)!=MANIFEST_PIN:raise ValueError("Exact native3 complete control manifest")
    value=json.loads(body)
    if value.get("schema")!="p196.public-native.completed-run2-controls.v1" or set(value.get("files",{}))!=NAMES:
        raise ValueError("Exact nine previous control roles")
    for name,pin in value["files"].items():
        if identity(raw(PREVIOUS/name))!=pin:raise ValueError("Complete previous control: "+name)
    if identity(raw(PREVIOUS/"Root-INPUT.json"))!=ROOT_PIN:raise ValueError("Genuine completed native3 Root input")
    return value

PREVIOUS_MANIFEST = previous_manifest()
if PREVIOUS_MANIFEST["files"]["completed_native.py"]!=NATIVE_PIN:
    raise ValueError("Exact antecedent native implementation")
_spec=importlib.util.spec_from_file_location("common04_previous_native",PREVIOUS/"completed_native.py")
N=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(N)
C,P,S,V,D=N.C,N.P,N.S,N.V,N.D
R3,X3=N.R,N.X
A=N.N
R2,X2=N.B.R2,N.B.X2

def previous_data():
    previous_manifest()
    configuration=N.B.regular_json(PREVIOUS/"configuration.json")[1]
    held=R3.data(configuration)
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
