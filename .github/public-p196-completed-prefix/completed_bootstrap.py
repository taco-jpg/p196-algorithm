#!/usr/bin/env python3
"""Load the exact completed run2 implementation without invoking any old entrypoint."""
from pathlib import Path
import hashlib
import importlib.util
import json

PACKAGE = Path(__file__).resolve().parent
PREVIOUS = PACKAGE.parent / "public-p196-continued"
MANIFEST_PIN = {"bytes":3334,"sha256":"889e0375cfb3d02ab18184d399c6789df55dcbc9ceb899f713f1f8713289b271","git_blob":"71bbfcf7761629c6309c33d30a3b2342dd093267"}
ROOT_PIN = {"bytes":5098,"sha256":"dd82f1fbe1c6dffba949d16745b409f86eb75409e4ee1c38102e7d8e404eab61","git_blob":"5bc88ecc5933ed9d3034aa4d6c0bdbe91bcd3806"}
NATIVE_PIN = {"bytes":32032,"sha256":"7173ec4b77482b2466c5bbdea4768a5c76f2177f68e0a8dc83ec4ba89ee80efe","git_blob":"0a5b317017ae669e1e6ac0950b551c7eaf1d969a"}
NAMES = {"resume_bootstrap.py","resume_core.py","resume_transport.py","resume_native.py","resume_delivery.py","test_domain.py",
         "configuration.json","original-inputs.json","original-graph.json","original-plan.json","Cores-pair.json","original-providers.json",
         "independent-source.json","independent-registry.json","original-registry.json","antecedent-controls.json"}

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
        raise ValueError("Exact immutable sibling run2 package")
    body=raw(PREVIOUS/"controls.json")
    if identity(body)!=MANIFEST_PIN:raise ValueError("Exact run2 complete control manifest")
    value=json.loads(body)
    if value.get("schema")!="p196.public-native.continuation-controls.v1" or set(value.get("files",{}))!=NAMES:
        raise ValueError("Exact sixteen previous control roles")
    for name,pin in value["files"].items():
        if identity(raw(PREVIOUS/name))!=pin:raise ValueError("Complete previous control: "+name)
    if identity(raw(PREVIOUS/"Root-INPUT.json"))!=ROOT_PIN:raise ValueError("Genuine completed run2 Root input")
    return value

PREVIOUS_MANIFEST = previous_manifest()
if PREVIOUS_MANIFEST["files"]["resume_native.py"]!=NATIVE_PIN:
    raise ValueError("Exact antecedent native implementation")
_spec=importlib.util.spec_from_file_location("completed_previous_native",PREVIOUS/"resume_native.py")
N=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(N)
C,P,S,V,D=N.C,N.P,N.S,N.V,N.D
R2,X2=N.R,N.X

def previous_data():
    previous_manifest()
    configuration=N.B.regular_json(PREVIOUS/"configuration.json")[1]
    held=R2.data(configuration)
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
