#!/usr/bin/env python3
"""Literal predecessor controls; separately scoped continuation interfaces."""
from pathlib import Path
import hashlib
import importlib.util
import json

PACKAGE = Path(__file__).resolve().parent
OLD = PACKAGE.parent / "public-p196-shared"
OLD_PINS = {
  "public_input.json": {
    "bytes": 28567,
    "sha256": "84d4e8c37a5ea7bd8765239c8ce77ecbb368e29a6bd68610d9fe94c7c36652bd",
    "git_blob": "65380fb3945c0c1636e691a72756a31f6b5b6a5d"
  },
  "public_full_verify.py": {
    "bytes": 47310,
    "sha256": "d6023576116a126357a9ca4e19447d7a283cdd30eff02467071c630a07dbf332",
    "git_blob": "c82f286996a8c3159afed21c41abbcae73b66c83"
  },
  "control_manifest.json": {
    "bytes": 2100,
    "sha256": "5e5c8bbe85c092682241e62605d0967b08377793baf04d8c53d47f0ad4fdc136",
    "git_blob": "83a0acdefbcad1650b70458b5884286e5c60769a"
  },
  "public_common.py": {
    "bytes": 19386,
    "sha256": "bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67",
    "git_blob": "4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"
  },
  "public_products.py": {
    "bytes": 12038,
    "sha256": "72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a",
    "git_blob": "207950cdae8129a5ef8e5e6d2ca7dca24f953a1e"
  },
  "public_report.py": {
    "bytes": 6718,
    "sha256": "5807557e384cf7783830a2be629f6591e0720617cf8b3cc8efb1503060e10a96",
    "git_blob": "45b0a1654722ff8edaa3aa7e568f8402997fceaf"
  },
  "public_native_call.py": {
    "bytes": 8752,
    "sha256": "1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579",
    "git_blob": "c76f7d9f8a2179b2f32b7c829447b1892487c65a"
  },
  "public_schedule.py": {
    "bytes": 19988,
    "sha256": "68935d4317446116e077b6f34363079ed33e60f2ba604eb99c9377249aee48f6",
    "git_blob": "6a19215153583de096230e270489ca82c6d2795b"
  },
  "public_shared_delivery.py": {
    "bytes": 3155,
    "sha256": "35bce0cf8a6f728eb0824b12f2ba84663f12eff63178c86d74c59a092d6957ca",
    "git_blob": "a0b91f6d79659a54f6452b18f8e9b3f528143cd7"
  },
  "test_public_full.py": {
    "bytes": 13566,
    "sha256": "f7a7ce1481a0b0a9c19d99eb936af246696b4d3a0f48fb2ac2e96387c9efc306",
    "git_blob": "fdb5b902e3651a1b1eb87575b1710eebd64424d4"
  },
  "test_public_schedule.py": {
    "bytes": 22879,
    "sha256": "3156a6d3657011d991d979456248097e9a5fc993d2f99a8fcead8c56056ac394",
    "git_blob": "7cae6f23e4ee8d5513b1a174d9c09a6c24497efd"
  }
}

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def old_module(name):
    path=OLD/name
    raw=path.read_bytes()
    if identity(raw)!=OLD_PINS[name]:
        raise ValueError("Whole literal predecessor control: "+name)
    spec=importlib.util.spec_from_file_location("resume_old_"+name[:-3],path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

D=old_module("public_full_verify.py")
C,P,S,V=D.C,D.P,D.S,D.V

def regular_json(path,cap=16777216):
    path=Path(path);C.regular(path)
    C.need(path.stat().st_size<=cap,"Complete bounded ordinary JSON")
    raw=path.read_bytes()
    value=C.strict(raw)
    return raw,value

def local_module(name,expected):
    path=PACKAGE/name;C.match(path,expected,1048576)
    spec=importlib.util.spec_from_file_location("resume_"+name[:-3],path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

def unchanged_old_controls():
    return {name:C.file_pin(OLD/name,1048576) for name in OLD_PINS}==OLD_PINS
