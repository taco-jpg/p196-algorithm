#!/usr/bin/env python3
"""Reviewed exact existing-ref pre-push check. No network or Git execution."""
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

REMOTE="https://github.com/taco-jpg/p196-algorithm.git"
REF="refs/heads/research/direct196-terminal-three-5c8c"
HEX40=re.compile(r"[0-9a-f]{40}")

def require(ok,code):
    if not ok:
        raise ValueError(code)

def validate_update(binding,args,raw):
    require(set(binding)=={"schema","parent","candidate","ref","url",
                          "exact_updates","force"},"BINDING_KEYS")
    require(binding["schema"]=="p196.exact15.pre-push-binding.v1"
            and binding["ref"]==REF and binding["url"]==REMOTE
            and binding["exact_updates"]==1 and binding["force"] is False,
            "BINDING_SCOPE")
    old,new=binding["parent"],binding["candidate"]
    require(isinstance(old,str) and isinstance(new,str)
            and HEX40.fullmatch(old) and HEX40.fullmatch(new)
            and old!="0"*40 and new!="0"*40 and old!=new,"BINDING_IDENTITIES")
    require(args==[REMOTE,REMOTE],"REMOTE_ARGUMENTS")
    require(isinstance(raw,bytes) and len(raw)<=2048
            and raw.endswith(b"\n"),"STDIN_BOUND")
    lines=raw.decode("ascii","strict").splitlines()
    require(len(lines)==1,"EXACT_ONE_UPDATE")
    fields=lines[0].split(" ")
    require(fields==[new,new,REF,old],"EXACT_OLD_NEW_REF")
    return {"expected_old":old,"expected_new":new,"ref":REF,
            "remote":REMOTE,"updates":1,"force":False,
            "stdin_bytes":len(raw),"stdin_sha256":hashlib.sha256(raw).hexdigest()}

def main():
    root=Path(__file__).resolve().parent
    receipt={"schema":"p196.exact15.actual-pre-push.v1",
             "status":"ENTERED_NOT_APPROVED","network_actions":0,
             "native_actions":0,"ref_mutations_by_hook":0}
    code=1
    try:
        require(root.is_dir() and not root.is_symlink()
                and stat.S_IMODE(root.stat().st_mode)==0o700,"HOOK_DIRECTORY")
        path=root/"binding.json"
        info=path.lstat()
        require(stat.S_ISREG(info.st_mode)
                and stat.S_IMODE(info.st_mode)==0o600
                and 0<info.st_size<=32768,"BINDING_FILE")
        raw=path.read_bytes()
        def pairs(items):
            value={}
            for key,item in items:
                require(key not in value,"DUPLICATE_KEY")
                value[key]=item
            return value
        binding=json.loads(raw.decode("utf-8"),object_pairs_hook=pairs)
        update=sys.stdin.buffer.read(2049)
        receipt.update(validate_update(binding,sys.argv[1:],update))
        receipt["binding_sha256"]=hashlib.sha256(raw).hexdigest()
        receipt["status"]="PASS_EXACT_EXPECTED_OLD_NEW_EXISTING_REF"
        code=0
    except BaseException as error:
        receipt["status"]="REJECTED_NO_APPROVAL"
        receipt["failure_type"]=type(error).__name__
    raw=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode()
    fd=os.open(root/"receipt.json",os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    if code:
        print("Reviewed exact pre-push binding rejected.",file=sys.stderr)
    return code

if __name__=="__main__":
    sys.exit(main())
