"""Content-bound root-relative historical manager630 archive custody manifest."""
import hashlib
import json
from pathlib import PurePosixPath
import re

PATH="research/checkpoints/manager630-comment-8171250484/MANIFEST.json"
PIN=("b8fc8b8bcdf53bfed6563a5e0f80711dd593de26",
     "cded9beed939425b36bf20a2375f0f1389cde901cb18777f3a71474d3b1838b3", 14567)


def identity(raw):
    return (hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            hashlib.sha256(raw).hexdigest(),len(raw))


def inspect(name,value,rows,*,check,root):
    if name!=PATH:
        return None
    schema="exact historical root-relative archive and partial-source packet"
    try:
        p=root/PATH
        if not p.is_file() or p.is_symlink() or identity(p.read_bytes())!=PIN or json.loads(p.read_bytes())!=value:
            raise ValueError("exact manager630 frozen manifest differs")
        files=value["files"]
        if (value["status"]!="EXACT_ARCHIVE_CUSTODY_AND_EXPLICITLY_PARTIAL_SOURCE_CHECKPOINT"
                or value["native_calls"]!=0 or value["accepted_provider_calls"]!=0
                or value["original_70705_terminal_status"]!="INTERRUPTED_UNKNOWN"
                or value["full_repository_gates_performed"] is not False
                or value["p196_status"]!="UNRESOLVED"
                or len(files)!=value["files_excluding_this_manifest"]
                or len(files)!=47
                or sum(x["bytes"] for x in files)!=value["bytes_excluding_this_manifest"]
                or sum(x["bytes"] for x in files)!=302681
                or len({x["path"] for x in files})!=47):
            raise ValueError("manager630 historical scope or coverage differs")
        for x in files:
            target=x["path"]
            if (not isinstance(target,str) or not target.startswith("research/checkpoints/")
                    or PurePosixPath(target).is_absolute() or ".." in PurePosixPath(target).parts
                    or PurePosixPath(target).as_posix()!=target
                    or not re.fullmatch(r"[0-9a-f]{40}",x["git_blob"])
                    or not re.fullmatch(r"[0-9a-f]{64}",x["sha256"])
                    or type(x["bytes"]) is not int or x["bytes"]<0):
                raise ValueError("invalid root-relative custody row")
            # Existing transported-file mode resolves against repository root.
            check(name,target,x["sha256"],x["bytes"],role="transported-file",expected_git_blob=x["git_blob"])
            rows[-1]["role"]="historical-manager630-root-relative-custody"
        return {"path":name,"schema":schema,"status":"inspected",
                "file_count":47,"total_bytes":302681,
                "note":"All exact retained archive paths checked from repository root; original interrupted and partial proofs stay historical, no new acceptance."}
    except (ValueError,KeyError,TypeError,OSError) as error:
        return {"path":name,"schema":schema,"status":"needs-schema-review","errors":[str(error)]}
