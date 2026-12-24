#!/usr/bin/env python3
"""Read only the saved6c6 temporal-control tables, masks and support records.
No normalizer, propagation engine, graph census, solver or cursor is executed.
"""
from pathlib import Path
import argparse,hashlib,json

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def values(mask):
    return [v for v in range(19) if mask & (1 << v)]

def run(base,out):
    names=["results/relations.json","results/receipt.json"]
    for label in ("root","cursor"):
        names += ["inputs/"+label+"-baseline.json",
                  "results/"+label+"/after-domains.json",
                  "results/"+label+"/round-0-edge-records.json",
                  "results/"+label+"/round-1-edge-records.json"]
    pins=[{"path":name,"sha256":digest(base/name)} for name in names]
    get=lambda name:json.loads((base/name).read_text())
    relations=get("results/relations.json")
    old_receipt=get("results/receipt.json")
    assert old_receipt["status"]=="COMPLETED_RETAINED_FORWARD_EDGE_CONTROL"
    cases=[]
    for label in ("root","cursor"):
        before=get("inputs/"+label+"-baseline.json")
        after=get("results/"+label+"/after-domains.json")
        initial=get("results/"+label+"/round-0-edge-records.json")
        final=get("results/"+label+"/round-1-edge-records.json")
        edges=[]
        for relation,record0,record1 in zip(relations,initial,final):
            assert relation["t"]==record0["t"]==record1["t"]
            ids=relation["ids"];table=relation["table"];k=relation["sourceArity"]
            input_masks=[before[i] for i in ids]
            final_masks=[after[i] for i in ids]
            assert input_masks==record0["inputMasks"]
            assert final_masks==record1["inputMasks"]==record1["outputMasks"]
            active0=[j for j,tup in enumerate(table)
                     if all(before[v] & (1 << x) for v,x in zip(ids,tup))]
            active1=[j for j,tup in enumerate(table)
                     if all(after[v] & (1 << x) for v,x in zip(ids,tup))]
            assert active0==record0["active"]
            assert active1==record1["active"]
            assert set(active1)<=set(active0)
            def decode(j):
                tup=table[j]
                return {"tableIndex":j,"originalSavedIndex":relation["savedIndices"][j],
                        "source":tup[:k],"inward":tup[k],"target":tup[k+1:],
                        "tuple":tup}
            def rejected_by(j,masks):
                return [{"tuplePosition":a,"id":v,"name":relation["names"][a],"value":x}
                        for a,(v,x) in enumerate(zip(ids,table[j]))
                        if not (masks[v] & (1 << x))]
            lost=[]
            for j in sorted(set(active0)-set(active1)):
                lost.append({**decode(j),"newRejectingFields":rejected_by(j,after)})
            direct=[]
            for a,(old,new) in enumerate(zip(record0["inputMasks"],record0["outputMasks"])):
                for x in values(old & ~new):
                    witnesses=[{**decode(j),"alreadyRejectedBy":rejected_by(j,before)}
                               for j,tup in enumerate(table) if tup[a]==x]
                    assert witnesses
                    assert all(w["alreadyRejectedBy"] for w in witnesses)
                    direct.append({"tuplePosition":a,"id":ids[a],"name":relation["names"][a],
                                   "removedValue":x,"savedTuplesContainingValue":witnesses})
            edges.append({"t":relation["t"],"next":relation["next"],
                          "phase":relation["phase"],"offset":relation["offset"],
                          "ids":ids,"names":relation["names"],"carryId":relation["carryId"],
                          "sourceArity":k,"targetArity":relation["targetArity"],
                          "savedTupleCount":len(table),
                          "beforeActiveCount":len(active0),"afterActiveCount":len(active1),
                          "beforeActiveIndices":active0,"afterActiveIndices":active1,
                          "alreadyInactiveBefore":[j for j in range(len(table)) if j not in set(active0)],
                          "newlyLostTupleCount":len(lost),"newlyLostTuples":lost,
                          "directUnsupportedValues":direct})
        assert len(edges)==24
        cases.append({"name":label,
                      "baseline":next(c["input"] for c in old_receipt["cases"] if c["name"]==label),
                      "final":next(c["final"] for c in old_receipt["cases"] if c["name"]==label),
                      "totals":{"saved":sum(e["savedTupleCount"] for e in edges),
                                "beforeActive":sum(e["beforeActiveCount"] for e in edges),
                                "afterActive":sum(e["afterActiveCount"] for e in edges),
                                "newlyLost":sum(e["newlyLostTupleCount"] for e in edges),
                                "directUnsupportedValues":sum(len(e["directUnsupportedValues"]) for e in edges)},
                      "edges":edges})
    agreement=cases[0]["edges"]==cases[1]["edges"]
    assert agreement
    for item in pins:assert digest(base/item["path"])==item["sha256"]
    receipt={"status":"COMPLETED_SAVED_RECORD_EXTRACTION",
             "sourceControlCommit":"6c6b931eeda04d97c9195586ec882d576fb1cd01",
             "sourceControlReceiptSha256":"2089c324cfd8fc4fcce71a7ff0149f7ffefa12a102ac247511a312c849b06644",
             "question":"https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8028065296",
             "scope":"Exact06d4 frozen root/cursor after forward unary closure plus full240 inner/inner-only-physical closure; not the old354 masks or live native input.",
             "operations":{"savedRecordRead":True,"existingMaskComparison":True,
                           "normalizerExecution":False,"propagationRerun":False,
                           "newCensus":False,"solver":False,"cursorMutation":False},
             "inputPins":pins,"sourceSha256":digest(Path(__file__)),
             "rootCursorEdgeDataIdentical":agreement,"cases":cases}
    out.mkdir(parents=True,exist_ok=True)
    (out/"support-report.json").write_text(json.dumps(receipt,indent=2)+"\n")
    summary={"receiptSha256":digest(out/"support-report.json"),
             "totals":cases[0]["totals"],
             "phaseCounts":[{key:e[key] for key in ("t","savedTupleCount","beforeActiveCount",
                             "afterActiveCount","newlyLostTupleCount")}
                            for e in cases[0]["edges"]],
             "representativeLosses":[{"t":e["t"],"tuples":e["newlyLostTuples"]}
                                     for e in cases[0]["edges"] if e["offset"]==0 and e["newlyLostTuples"]],
             "representativeDirect":[{"t":e["t"],"values":e["directUnsupportedValues"]}
                                     for e in cases[0]["edges"] if e["offset"]==0 and e["directUnsupportedValues"]]}
    (out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary))
    return receipt

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("saved_control",type=Path)
    parser.add_argument("--out",type=Path,default=Path(__file__).resolve().parent)
    args=parser.parse_args()
    run(args.saved_control,args.out)
