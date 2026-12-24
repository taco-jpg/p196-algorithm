"""Inactive projection-first cost comparison; consumes saved support, never recomputes it.
No payload, graph, propagation, solver, compiler, or constructor mutation.
"""
from pathlib import Path
import argparse, hashlib, importlib.util, json, time
P=Path(__file__).resolve().parent
SOURCE_PIN="335d10773b3708d9f1a5c52f83d3cc6979fa5c1923cc1961c4f77bfa72d74d7d"
RESULT_PIN="adfb2cd0148511f39c417b91c125c9475dc66fade4f69c55ce4c31e4d1c41663"
def sha(b):return hashlib.sha256(b).hexdigest()
def need(c,m):
 if not c:raise ValueError(m)
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument("--inputs",required=True)
 args=ap.parse_args();started=time.monotonic()
 source=(P/"assess_tuple_costs.py").read_bytes()
 need(sha(source)==SOURCE_PIN,"Changed base assessment source")
 prior_bytes=(P/"tuple-cost-support.json").read_bytes()
 need(sha(prior_bytes)==RESULT_PIN,"Changed saved support assessment")
 spec=importlib.util.spec_from_file_location("saved_tuple_assessment",P/"assess_tuple_costs.py")
 base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base)
 fixed=base.pinned(P,base.PINS);raw=base.pinned(Path(args.inputs),base.OLD_PINS)
 prior=json.loads(prior_bytes)
 graph=json.loads(fixed["fourth-graph.json"]);ranks=json.loads(fixed["rank-data.json"])
 snapshots=json.loads(fixed["frozen-inner-snapshots.json"])
 model=json.loads(raw["cdcl-model.json"]);mapping=json.loads(raw["sat-mapping.json"])
 blocker=base.one_function(raw["reference_cdcl_encoding.py"],"blocker_clause")
 norm=base.one_function(raw["emit_fourth_pair_supplement.py"],"norm")
 groups=[g for g in prior["local_support"] if "root" in g["snapshots"]]
 roots=[s for s in snapshots["snapshots"] if s["name"]=="root"]
 need(len(groups)==len(roots)==1,"Ambiguous saved root")
 rows=groups[0]["rows"];masks=roots[0]["masks"]
 need(len(rows)==len(masks)==len(model["X"])==240,"Changed actual-row scope")
 allowed=[r["fifth_support"] for r in rows]
 need(all(r["row"]==t for t,r in enumerate(rows)),"Wrong saved row order")
 ids=[model["X"][t][j] for t in range(240) for j in (18,19,20,21)]
 need(len(set(ids))==960,"Aliased actual inner variables")
 for t in range(240):
  need(len(allowed[t])==4 and allowed[t]==allowed[t%12],"Support is not clock uniform")
  need(masks[t]==[model["dom"][v] for v in model["X"][t][18:22]],"Frozen root/model mismatch")
  need(all(0<s and s&~m==0 for s,m in zip(allowed[t],masks[t])),"Invalid root support")
 fam,tables,counts=base.families(graph,ranks)
 for p,codes in enumerate(tables[2]):
  need(rows[p]["final_fifth_four_tuples"]==len(codes),"Not all final states survive root")
  for c in codes:
   need(all(allowed[p][j]>>v&1 for j,v in enumerate(base.digits(c,4))),
        "A surviving full code violates a projection")
 unary={}
 for j in range(4):
  removed=[[v for v in range(19) if not (allowed[p][j]>>v&1)] for p in range(12)]
  unary["column_"+str(18+j)]=base.estimate(removed,[18+j],model,mapping,blocker,norm)
 narrowed=dict(model);narrowed["dom"]=list(model["dom"])
 for t in range(240):
  for j,v in enumerate(model["X"][t][18:22]):narrowed["dom"][v]=allowed[t][j]
 residual={}
 for name in ("factored_pairs","factored_triples","factored_four_tuples"):
  codes,columns=fam[name]
  residual[name]=base.estimate(codes,columns,narrowed,mapping,blocker,norm)
 def total(parts):
  return {k:sum(p[k] for p in parts) for k in ("emitted_clauses","domain_skipped",
   "tautology_skipped","empty_clauses","literal_occurrences","body_bytes")}
 unary_total=total(unary.values());residual_total=total(residual.values())
 combined=total([*unary.values(),*residual.values()])
 need(unary_total["emitted_clauses"]==1240,"Changed root coefficient exclusion count")
 need(unary_total["empty_clauses"]==residual_total["empty_clauses"]==0,"Unexpected empty clause")
 need(all(x["max_variable"]<=306606 and x["new_variables"]==0
          for x in [*unary.values(),*residual.values()]),"Variable allocation changed")
 # The residual skip is valid only because every narrowed-away equality is
 # explicitly forbidden by one of the unary coefficient-exclusion clauses.
 for t in range(240):
  for j in range(4):
   removed=masks[t][j]&~allowed[t][j]
   phase_removed={v for v in range(19) if not (allowed[t%12][j]>>v&1)}
   need(all(v in phase_removed for v in range(19) if removed>>v&1),
        "Narrowed domain not covered by explicit unary exclusions")
 result={
  "classification":"INACTIVE PROJECTION-FIRST COST COMPARISON",
  "source_sha256":sha(Path(__file__).read_bytes()),
  "base_source_sha256":SOURCE_PIN,"saved_support_sha256":RESULT_PIN,
  "inputs":base.PINS,"original_inputs":base.OLD_PINS,
  "source_checkpoint":"d9510a58a271853aadc9e30cda09de7e00df08a2",
  "columns":[18,19,20,21],"actual_rows":240,"clock_modulus":12,
  "code_order":"w + 19*y + 361*z + 6859*x",
  "support_masks_by_phase":allowed[:12],
  "unary_costs":unary,"unary_total":unary_total,
  "residual_costs":residual,"residual_total":residual_total,"combined_total":combined,
  "direct_total":prior["direct_total"],"factored_total":prior["factored_total"],
  "saved_vs_direct":{k:prior["direct_total"][k]-combined[k]
                   for k in ("emitted_clauses","literal_occurrences","body_bytes")},
  "saved_vs_factored":{k:prior["factored_total"][k]-combined[k]
                     for k in ("emitted_clauses","literal_occurrences","body_bytes")},
  "new_variables":0,"payload_emitted":False,"running_constructor_modified":False,
  "calls":{"support_recomputation":0,"graph_generation":0,"edge_enumeration":0,
           "global_propagation":0,"solver":0,"lean_compiler":0},
  "elapsed_seconds":time.monotonic()-started,
  "formal_status":"Cost preparation only. Formal finite acceptance and exact export binding are separate prerequisites.",
  "limitations":[
   "Unary means one original coefficient equality is forbidden; this is not necessarily a one-literal SAT unit.",
   "Residual domain omissions require including all explicit unary coefficient exclusions.",
   "Only original root domains justify original-domain skips; no saved frame is used to narrow a global formula.",
   "The same original bit vectors and IDs are used after logical domain narrowing.",
   "Saved support masks are reused; no support relation, graph, or physical transition is recomputed.",
   "Clause bodies are counted and discarded; no CNF supplement is generated or activated.",
   "Costs and tuple-local support do not establish CNF propagation strength or solver speed.",
   "No cap existence, refutation, or P196 verdict is claimed."]}
 out=P/"projection-first-costs.json"
 need(not out.exists(),"Refuse to overwrite a prior comparison")
 out.write_text(json.dumps(result,separators=(",",":"))+"\n")
 summary={k:result[k] for k in ("classification","unary_total","residual_total","combined_total",
  "saved_vs_direct","saved_vs_factored","elapsed_seconds")}
 summary.update(result_sha256=sha(out.read_bytes()),result_bytes=out.stat().st_size)
 print(json.dumps(summary))
if __name__=="__main__":main()
