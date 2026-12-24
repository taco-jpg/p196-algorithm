#!/usr/bin/env python3
"""Assigned width-seven probes, with an exact resumable DFS checkpoint.

Only [11,11,0,0,0,0,a], a in {0,11}, is queried.  The predecessor relation
is loaded unchanged from the existing saved FastPred port.  No old root is
recomputed.  A row limit is a limit on NEW rows in this invocation per root;
UNKNOWN_ROW_CAP preserves the unfinished stack and every computed row.
"""
import argparse
import ast
import hashlib
import json
from pathlib import Path

ROOTS = [(11,11,0,0,0,0,0), (11,11,0,0,0,0,11)]

def load_inverse(path):
    source = path.read_text()
    parsed = ast.parse(source, filename=str(path))
    names = {"no_pred", "overflow_tail", "pred"}
    nodes = [n for n in parsed.body
             if isinstance(n, (ast.Import, ast.ImportFrom))
             or isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name in names]
    env = {}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(path), "exec"), env)
    return env["pred"], hashlib.sha256(source.encode()).hexdigest()

def write_json(path, value):
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n")
    temp.replace(path)

def run_probe(root, previous, inverse, row_cap, checkpoint):
    rows = {} if previous is None else {
        tuple(r["word"]): {"predecessors": tuple(map(tuple, r["predecessors"])),
                           "rank": r["rank"]}
        for r in previous["rows"]}
    stack = [] if previous is None else [
        [tuple(f["word"]), f["next_predecessor_index"]]
        for f in previous["dfs_stack"]]
    gray = {w:i for i,(w,_) in enumerate(stack)}
    black = {w for w,r in rows.items() if r["rank"] is not None}
    new_rows = 0

    def snapshot(status, cycle=None, exception=None):
        result = dict(root=root, status=status, rank=rows.get(root,{}).get("rank"),
            cycle=cycle, entry_stack=[w for w,_ in stack],
            dfs_stack=[dict(word=w,next_predecessor_index=j) for w,j in stack],
            capped=status=="UNKNOWN_ROW_CAP", new_rows_this_invocation=new_rows,
            rows=[dict(word=w,predecessors=r["predecessors"],rank=r["rank"])
                  for w,r in rows.items()])
        if exception is not None:
            result["exception"] = exception
        checkpoint(result)
        return result

    if previous is not None and previous["status"] in ("COMPUTED_ACYCLIC","COMPUTED_CYCLE"):
        return previous
    try:
        if not rows:
            rows[root] = dict(predecessors=inverse(root), rank=None)
            stack.append([root,0])
            gray[root] = 0
            new_rows += 1
        elif not stack:
            raise ValueError("unfinished checkpoint has no DFS cursor")
        while stack:
            w,j = stack[-1]
            qs = rows[w]["predecessors"]
            if j == len(qs):
                rows[w]["rank"] = max((rows[q]["rank"]+1 for q in qs),default=0)
                black.add(w)
                del gray[w]
                stack.pop()
                continue
            q = qs[j]
            if q in gray:
                return snapshot("COMPUTED_CYCLE", [v for v,_ in stack[gray[q]:]]+[q])
            if q in black:
                stack[-1][1] += 1
                continue
            if new_rows >= row_cap:
                return snapshot("UNKNOWN_ROW_CAP")
            if q in rows:
                raise ValueError("saved row is neither active nor finished")
            rows[q] = dict(predecessors=inverse(q),rank=None)
            new_rows += 1
            stack[-1][1] += 1
            gray[q] = len(stack)
            stack.append([q,0])
            if new_rows % 500 == 0:
                snapshot("RUNNING_UNVERIFIED")
        return snapshot("COMPUTED_ACYCLIC")
    except Exception as exc:
        return snapshot("UNKNOWN_EXCEPTION", exception=type(exc).__name__+": "+str(exc))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inverse-source",type=Path,required=True)
    parser.add_argument("--output",type=Path,
        default=Path(__file__).with_name("prefix110000_seventh_probe.json"))
    parser.add_argument("--new-row-cap",type=int,default=10000)
    parser.add_argument("--resume",action="store_true")
    args = parser.parse_args()
    if args.new_row_cap < 1:
        parser.error("--new-row-cap must be positive")
    inverse,source_hash = load_inverse(args.inverse_source)
    if args.resume:
        parent_bytes = args.output.read_bytes()
        result = json.loads(parent_bytes)
        if result["inverse_source_sha256"] != source_hash:
            parser.error("inverse source hash differs from checkpoint")
        if [tuple(r) for r in result["assigned_roots"]] != ROOTS:
            parser.error("checkpoint is for different roots")
        result.setdefault("resume_history",[]).append(dict(
            parent_checkpoint_sha256=hashlib.sha256(parent_bytes).hexdigest(),
            parent_traversal_source_sha256=result.get("traversal_source_sha256"),
            prior_roots=[dict(root=p["root"],status=p["status"],
                saved_rows=len(p["rows"]),dfs_stack=p["dfs_stack"])
                for p in result["probes"]],
            additional_row_cap_per_root=args.new_row_cap))
    else:
        if args.output.exists():
            parser.error("output exists; use --resume to avoid recomputation")
        result = dict(status="RUNNING_UNVERIFIED", schema_version=1,
            source_relation="existing Agent124.FastPred.pred2 probe, unchanged inverse",
            inverse_source_sha256=source_hash, assigned_roots=ROOTS, probes=[])
    result["traversal_source_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result["new_row_cap_per_root_this_invocation"] = args.new_row_cap
    write_json(args.output,result)
    for index,root in enumerate(ROOTS):
        previous = result["probes"][index] if index<len(result["probes"]) else None
        def checkpoint(value):
            if index == len(result["probes"]):
                result["probes"].append(value)
            else:
                result["probes"][index] = value
            write_json(args.output,result)
        value = run_probe(root,previous,inverse,args.new_row_cap,checkpoint)
        checkpoint(value)
        print(json.dumps(dict(root=root,status=value["status"],rank=value["rank"],
            rows=len(value["rows"]),new_rows=value.get("new_rows_this_invocation"),
            stack_length=len(value["entry_stack"]),
            cycle_length=None if not value["cycle"] else len(value["cycle"])-1)),flush=True)
    result["status"] = "UNVERIFIED_TARGET_SPECIFIC_COMPUTATION"
    write_json(args.output,result)

if __name__ == "__main__":
    main()
