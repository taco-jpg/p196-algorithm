#!/usr/bin/env python3
"""Load the exact native8 implementation without invoking any old entrypoint."""
from pathlib import Path
import hashlib
import importlib.util
import json

PACKAGE = Path(__file__).resolve().parent
PREVIOUS = PACKAGE.parent / "public-p196-euler-orders-continuation"
MANIFEST_PIN={"bytes":1928,"sha256":"2755b24a14276125c5a0f7335b78a76eddd58fe1353885e2a19d85a8b91f7383","git_blob":"169d13db3a80466f8dd1be94bc5e05ed5b70a820"}
ROOT_PIN={"bytes":6102,"sha256":"66c41e0d7d810377c5a0f83c4c902c51930fdc322216f768afee474265a1df80","git_blob":"e0587da83bcb7c04db175e43b952b39c3854889c"}
NATIVE_PIN={"bytes":28143,"sha256":"882f092955fb401bc039d239cc4652fa6939265d21293dacf573e99ff45439fd","git_blob":"05be9974c1e6f2140f9cd37a815accd9dbf883a2"}
NAMES = {"configuration.json","euler_orders_bootstrap.py","euler_orders_core.py","euler_orders_delivery.py","euler_orders_native.py","euler_orders_transport.py","run7-providers.json","source-repairs.json","test_euler_orders.py"}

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
        raise ValueError("Exact immutable sibling native8 package")
    body=raw(PREVIOUS/"controls.json")
    if identity(body)!=MANIFEST_PIN:raise ValueError("Exact native8 complete control manifest")
    value=json.loads(body)
    if value.get("schema")!="p196.public-native.completed-run7-controls.v1" or set(value.get("files",{}))!=NAMES:
        raise ValueError("Exact nine previous control roles")
    for name,pin in value["files"].items():
        if identity(raw(PREVIOUS/name))!=pin:raise ValueError("Complete previous control: "+name)
    if identity(raw(PREVIOUS/"Root-INPUT.json"))!=ROOT_PIN:raise ValueError("Genuine completed native8 Root input")
    return value

PREVIOUS_MANIFEST = previous_manifest()
if PREVIOUS_MANIFEST["files"]["euler_orders_native.py"]!=NATIVE_PIN:
    raise ValueError("Exact antecedent native implementation")
_spec=importlib.util.spec_from_file_location("existence_previous_native",PREVIOUS/"euler_orders_native.py")
N=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(N)
C,P,S,V,D=N.C,N.P,N.S,N.V,N.D
R8,X8=N.R,N.X
A=N.A
R2,X2=N.R2,N.X2

def previous_data():
    previous_manifest()
    configuration=N.B.regular_json(PREVIOUS/"configuration.json")[1]
    held=R8.data(configuration)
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
