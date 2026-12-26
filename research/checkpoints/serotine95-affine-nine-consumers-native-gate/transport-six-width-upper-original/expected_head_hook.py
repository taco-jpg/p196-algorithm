#!/usr/bin/env python3
"""Exact single-ref guard for the reviewed nonforce archival push."""
import json, os, re, sys
REF = "refs/heads/research/serotine95-six-width-upper-original-archive-20261224"

def check_update(raw, old, new, ref=REF):
    if ref != REF or not all(re.fullmatch(r"[0-9a-f]{40}",x or "") for x in (old,new)):
        raise ValueError("BAD_PUBLICATION_IDENTITY")
    if old == new or old == "0"*40 or new == "0"*40:
        raise ValueError("INVALID_EXPECTED_HEAD")
    lines = raw.splitlines()
    if len(lines) != 1:
        raise ValueError("EXPECTED_ONE_UPDATE")
    fields = lines[0].split()
    if len(fields)!=4 or fields[0]=="(delete)" or tuple(fields[1:])!=(new,ref,old):
        raise ValueError("EXPECTED_HEAD_MISMATCH")
    return {"status":"EXACT_EXPECTED_HEAD","old":old,"new":new,"ref":ref}

def main():
    try:
        value = check_update(sys.stdin.read(4096),os.environ.get("R95_EXPECTED_HEAD"),
            os.environ.get("R95_CARRIER_SHA"),os.environ.get("R95_EXPECTED_REF"))
        with open(os.environ["R95_HOOK_RECEIPT"],"x",encoding="utf-8") as stream:
            json.dump(value,stream,sort_keys=True)
            stream.write("\n")
    except Exception:
        print("R95_ARCHIVE_EXPECTED_HEAD_CHECK_FAILED",file=sys.stderr)
        return 1
    return 0

if __name__=="__main__":
    sys.exit(main())
