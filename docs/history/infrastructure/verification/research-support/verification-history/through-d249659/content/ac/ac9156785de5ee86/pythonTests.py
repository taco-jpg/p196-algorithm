#!/usr/bin/env python3
"""Pure receipt-schema regressions. No adapter main, native process or network invocation."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import traceback

class ReceiptTestFailure(RuntimeError):
    pass

def need(ok,message):
    if not ok:
        raise ReceiptTestFailure(message)

def unique(raw):
    def hook(items):
        out={}
        for key,value in items:
            need(key not in out,"Duplicate JSON key")
            out[key]=value
        return out
    return json.loads(raw,object_pairs_hook=hook)

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--patch",required=True)
    parser.add_argument("--receipts",required=True)
    parser.add_argument("--original646",required=True)
    parser.add_argument("--successor646",required=True)
    parser.add_argument("--original-scalar",required=True)
    parser.add_argument("--successor-scalar",required=True)
    parser.add_argument("--report",required=True)
    args=parser.parse_args()
    checks=[]
    def check(name,ok):
        checks.append({"name":name,"ok":bool(ok)})
    report={"schema":"P196_PURE_RECEIPT_REPAIR_REGRESSION_V1","status":"STARTED",
            "native_processes":0,"provider_entries":0,"network_actions":0,
            "checks":checks}
    try:
        patch_raw=Path(args.patch).read_bytes()
        receipt_raw=Path(args.receipts).read_bytes()
        patch=unique(patch_raw)
        bundle=unique(receipt_raw)
        check("exact original-receipts bundle",pin(receipt_raw)==patch["actual_receipts"])
        paths={"frozen646":(args.original646,args.successor646),
               "scalar":(args.original_scalar,args.successor_scalar)}
        helpers={}
        for edit in patch["edits"]:
            label=edit["label"]
            before_raw=Path(paths[label][0]).read_bytes()
            after_raw=Path(paths[label][1]).read_bytes()
            before=before_raw.decode("utf-8")
            after=after_raw.decode("utf-8")
            check(label+" original pin",pin(before_raw)==edit["before"])
            check(label+" successor pin",pin(after_raw)==edit["after"])
            check(label+" forward exact two-location patch",
                  before.replace(patch["old_block"],patch["new_block"],1).replace(
                      patch["insertion_anchor"],patch["helper"]+patch["insertion_anchor"],1)==after)
            check(label+" exact inverse",
                  after.replace(patch["helper"],"",1).replace(
                      patch["new_block"],patch["old_block"],1)==before)
            compile(before,paths[label][0],"exec")
            compile(after,paths[label][1],"exec")
            check(label+" full original and successor Python compile",True)
            tree=ast.parse(after,filename=paths[label][1])
            functions=[node for node in tree.body if isinstance(node,ast.FunctionDef)
                       and node.name=="consumed_receipt_source"]
            need(len(functions)==1,"Missing or repeated receipt helper")
            isolated=ast.Module(body=functions,type_ignores=[])
            namespace={"need":need,"re":re}
            exec(compile(isolated,paths[label][1]+":isolated-receipt-helper","exec"),namespace)
            helpers[label]=namespace["consumed_receipt_source"]
        check("44 exact originals",bundle["count"]==44 and len(bundle["rows"])==44)
        check("Guard1 through Guard9 represented",
              sorted({row["guard"] for row in bundle["rows"]})==list(range(1,10)))
        for row in bundle["rows"]:
            tag="Guard"+str(row["guard"])+":"+row["pin"]["git_blob"]
            raw=row["raw"].encode("utf-8")
            record=unique(raw)
            check(tag+" original raw pin",pin(raw)==row["pin"])
            try:
                record["source"]
            except KeyError as error:
                check(tag+" original read fails at source",error.args==("source",))
            else:
                check(tag+" original read fails at source",False)
            check(tag+" original consumed",record["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY")
            check(tag+" original no reentry",
                  record.get("reentry_allowed",record.get("automatic_reentry_allowed")) is False)
            check(tag+" original module",record["target"]["module"]==row["module"])
            for label,helper in helpers.items():
                check(tag+" "+label+" exact source",helper(record,row["source"])==row["source"])
        for fixture in patch["fixtures"]:
            for label,helper in helpers.items():
                accepted=False
                value=None
                try:
                    value=helper(fixture["record"],fixture["expected"])
                    accepted=True
                except ReceiptTestFailure:
                    pass
                check(label+" fixture:"+fixture["id"],
                      accepted==fixture["accept"] and
                      (not accepted or value==fixture["expected"]))
        report["status"]="PASS" if all(item["ok"] for item in checks) else "FAIL"
    except BaseException as error:
        report["status"]="ERROR"
        report["error"]=str(error)
        report["traceback"]=traceback.format_exc()
    report["check_count"]=len(checks)
    report["failure_count"]=sum(not item["ok"] for item in checks)
    with Path(args.report).open("x",encoding="utf-8") as stream:
        json.dump(report,stream,indent=2,sort_keys=True)
        stream.write("\n")
    print(json.dumps({"status":report["status"],"checks":report["check_count"],
                      "failures":report["failure_count"]},sort_keys=True))
    return 0 if report["status"]=="PASS" else 1

if __name__=="__main__":
    raise SystemExit(main())
