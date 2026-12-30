"""Compare the complete extraction to saved references. No search or transition evaluation."""
from review_common import *
R = Review("extraction-lineage")
m = exact_manifest(R); ex = m["extraction"]
raw = R.json(AUTHOR/"NEGATIVE_CLOSURE.json",ex["raw"])
levels = R.json(AUTHOR/"NEGATIVE_LEVELS.json",ex["levels"])
original = R.json(ORIGINAL/"RESULT_DATA.json",raw["inputs"]["result"])
lineage = R.json(AUTHOR/"STATE_LINEAGE.json",raw["inputs"]["lineage"])
edges = R.json(AUTHOR/"RECORDED_EDGES.json",raw["inputs"]["edges"])
old_comparison = R.json(AUTHOR/"DATA_REVIEW.json",raw["inputs"]["comparison"])
peer = R.json(AUTHOR/"DATA_PEER_REPORT.json",m["original_data_peer"])
boundary = R.json(AUTHOR/"EXTRACTION_BOUNDARY.json",ex["boundary"])
receipt = R.json(AUTHOR/"EXTRACTION_RECEIPT.json",ex["receipt"])
started = R.json(AUTHOR/"EXTRACTION_STARTED.json",receipt["started"])
extractor = R.read(AUTHOR/"extract_negative_closure.py",ex["source"])
gen_boundary = R.json(AUTHOR/"GENERATION_BOUNDARY.json",m["generation"]["boundary"])
generator = R.read(AUTHOR/"generate_terminal_late_sources.js",m["generation"]["source"])
R.eq("original complete", [original["complete"],original["stopped"]],[True,None])
R.eq("prior peer closed",peer["status"],"CLOSED_PASS_SAVED_DATA_ONLY")
R.eq("prior comparison exact status/count",[old_comparison["status"],old_comparison["check_count"]],["PASS",108022])
R.eq("prior original result",peer["original_result"],raw["inputs"]["result"])
R.eq("original root counts",[len(original["roots"]),original["counts"]["unknown_roots"]],[219,0])
R.eq("raw status",raw["status"],"SAVED_NEGATIVE_CLOSURE_FINITE_NOT_INVOKED")
R.eq("original input pins",raw["inputs"],started["inputs"])
R.eq("boundary input pins",boundary["inputs"],raw["inputs"])
for who,obj in [("boundary",boundary),("receipt",receipt),("marker",started)]:
 R.eq("exact source in "+who,obj["source"],ex["source"])
for who,obj in [("receipt",receipt),("marker",started)]:
 R.eq("exact boundary in "+who,obj["boundary"],ex["boundary"])
R.eq("exact original extraction result",receipt["result"],ex["raw"])
R.eq("original extraction completed",receipt["status"],"COMPLETE")
R.eq("source preserves exclusive marker",'(OUT/"EXTRACTION_STARTED.json").open("xb")' in extractor)
R.eq("source uses original reference lookup",'target=by_key[(sid[0]+1,*e[5])]' in extractor)
R.eq("extractor does not invoke primitives",re.search(r"\b(?:partialRaw|partialEdgeB|norm|future|feasible)\s*\(",extractor) is None)
R.eq("generator does not invoke primitives",re.search(r"\b(?:partialRaw|partialEdgeB|norm|future|feasible)\s*\(",generator) is None)
R.eq("generation raw binding",gen_boundary["exact_extraction"],ex["raw"])
R.eq("generation levels binding",gen_boundary["levels_projection"],ex["levels"])
R.eq("generation source binding",gen_boundary["generator"],m["generation"]["source"])
R.eq("generation complete physical predicate",gen_boundary["full_successor_predicate"],
 "PrefixTreeMembership.treeStepClaim with partialEdgeB and unconditional headGuard")
R.eq("state columns",lineage["columns"],["phase","source_record","base_index","x","y","z","live","chosen_eta","full_prefix"])
R.eq("edge columns",edges["columns"],["phase","source_record","eta","base_carry","base_target_index","target_key","full_target","physical_ok","head_ok"])
states={(r[0],r[1]):r for r in lineage["records"]}
by_key={(r[0],*r[2:6]):(r[0],r[1]) for r in lineage["records"]}
edge_by={(e[0],e[1],e[2]):(j,e) for j,e in enumerate(edges["records"])}
R.eq("all unique saved states",[len(states),len(by_key),len(lineage["records"])],[8227,8227,8227])
R.eq("all unique saved alternatives",[len(edge_by),len(edges["records"])],[16441,16441])
for level in original["levels"]:
 s=level["phase"]; rs=sorted((r for r in lineage["records"] if r[0]==s),key=lambda r:r[1])
 R.eq("complete original memo indices "+str(s),[r[1] for r in rs],list(range(len(rs))))
 R.eq("complete original key/live/carry values "+str(s),[r[2:8] for r in rs],[r[:6] for r in level["entries"]])
R.eq("all level aliases",levels["levels"],raw["levels"])
R.eq("all initial aliases",levels["initial"],raw["initial"])
R.eq("all count aliases",levels["counts"],raw["counts"])
R.eq("levels source pin",levels["source"],ex["raw"])
R.eq("complete phase interval",raw["phase_interval"],[53,65])
R.eq("complete phase sequence",[l["phase"] for l in raw["levels"]],list(range(53,66)))
negative=[r["root"] for r in original["roots"] if r["feasible"] is False]
positive=[r["root"] for r in original["roots"] if r["feasible"] is True]
R.eq("complete negative initial keys",[r["key"] for r in raw["initial"]],negative)
R.eq("sole positive key retained",positive,[[105,11,16,8]])
R.eq("positive exclusion metadata",raw["positive_exclusion"]["original_key"],positive[0])
R.eq("negative initial count",len(raw["initial"]),218)
selected={}; row_for={}; selected_by_phase={}; node_joins=[]
for level in raw["levels"]:
 s=level["phase"]; rows=level["rows"]; nodes=level["nodes"]; keys=[]; expected_keys=[]; refs=[]; expected_rows=[]; matched_rows=[]; flags=[]; alias_sizes=[]
 R.eq("complete row index domain "+str(s),[n["row_index"] for n in nodes],list(range(len(rows))))
 R.eq("complete sorted distinct rows "+str(s),rows,[list(q) for q in sorted(set(map(tuple,rows)))])
 R.eq("exact natural depth "+str(s),level["depth"],7-len([t for t in range(53,s) if t%4==0]))
 for n in nodes:
  alias_sizes.append((len(n["original_memo_records"]),len(n["original_keys"])))
  for rec,key in zip(n["original_memo_records"],n["original_keys"]):
   sid=(s,rec)
   if sid not in states or sid in selected:raise AssertionError("missing/duplicate original state "+str(sid))
   st=states[sid];selected[sid]=st;row_for[sid]=n["row_index"];refs.append(rec)
   keys.append(key);expected_keys.append(st[2:6]);matched_rows.append(rows[n["row_index"]]);expected_rows.append(st[8]);flags.append(st[6])
   node_joins.append([s,n["row_index"],rec,key,rows[n["row_index"]]])
 R.eq("all nonempty aligned aliases "+str(s),all(a>0 and a==b for a,b in alias_sizes))
 R.eq("all same original keys "+str(s),keys,expected_keys)
 R.eq("all same full physical rows "+str(s),matched_rows,expected_rows)
 R.eq("all original negative classifications "+str(s),flags,[0]*len(flags))
 R.eq("exact state count "+str(s),level["original_state_count"],len(refs))
 R.eq("exact source bounds "+str(s),all(len(q)==level["depth"] and all(type(x)is int and 0<=x<=18 for x in q) for q in rows))
 selected_by_phase[s]=set(refs)
R.eq("complete original initial record join",[r["original_memo_record"] for r in raw["initial"]],[by_key[(53,*k)][1] for k in negative])
R.eq("complete initial physical row join",[r["row_index"] for r in raw["initial"]],[row_for[by_key[(53,*k)]] for k in negative])
R.eq("complete initial selected set",sorted(selected_by_phase[53]),sorted(by_key[(53,*k)][1] for k in negative))
expected=[]; target_sets=collections.defaultdict(set); source_alternatives=[]; accepted_full_pairs=[]; rejected_pairs=[]
for s,rec in sorted(selected):
 for eta in (0,1):
  sid=(s,rec);j,e=edge_by[s,rec,eta];source_alternatives.append([s,rec,eta])
  if e[7] and e[8]:
   if e[4] is None or e[5] is None:raise AssertionError("missing accepted key")
   target=by_key[(s+1,*e[5])]
   if target not in selected or states[target][6]!=0:raise AssertionError("target outside negative closure")
   accepted_full_pairs.append([e[6],states[target][8]])
   target_sets[s+1].add(target[1]);tr,tid=row_for[target],target[1];rejection=None
  else:
   rejected_pairs.append([e[4],e[5]])
   tr,tid=None,None;rejection={"physical":bool(e[7]),"head":bool(e[8])}
  expected.append({"phase":s,"source_row":row_for[sid],"source_record":rec,"eta":eta,"recorded_edge":j,
                   "target_row":tr,"target_record":tid,"rejection":rejection})
R.eq("all accepted same-row target values",[x[0] for x in accepted_full_pairs],[x[1] for x in accepted_full_pairs])
R.eq("all rejected exact absent target fields",rejected_pairs,[[None,None]]*len(rejected_pairs))
R.eq("all original branch links",raw["branches"],expected)
R.eq("all complete inward alternatives",len(expected),2*len(selected))
R.eq("exact complete alternative count",len(expected),16236)
R.eq("unique complete alternative IDs",len(set(map(tuple,source_alternatives))),16236)
for s in range(54,66):
 R.eq("complete next-layer target set "+str(s),sorted(selected_by_phase[s]),sorted(target_sets[s]))
unused=sorted(sid for sid,st in states.items() if st[6]==0 and sid not in selected)
R.eq("unrelated negative records omitted",len(unused),96)
R.eq("no positive selected",sum(st[6]!=0 for st in selected.values()),0)
R.eq("empty terminal65 rows",raw["levels"][-1]["rows"],[])
counts={"initial_keys":len(raw["initial"]),"reachable_original_states":len(selected),
 "physical_rows":sum(len(l["rows"]) for l in raw["levels"]),"edge_obligations":len(expected),
 "retained_links":len(accepted_full_pairs),"rejected_alternatives":len(rejected_pairs),
 "unreachable_negative_records":len(unused),"positive_records_selected":0,"terminal65_rows":0}
for who,obj in [("raw",raw),("receipt",receipt),("manifest",ex)]:
 R.eq("all original joined counts "+who,obj["counts"],counts)
for field in ["query_calls","transition_arithmetic_calls","Lean_invocations"]:
 R.eq("raw qualification "+field,raw[field],0);R.eq("receipt qualification "+field,receipt[field],0)
joined={"schema":"p196-terminal65-complete-independent-saved-joins-v1","inputs":raw["inputs"],
 "extraction":ex["raw"],"node_columns":["phase","row_index","memo_record","key","full_row"],
 "nodes":node_joins,"expected_branches":expected,"unrelated_negative_states":unused,"positive_keys":positive}
jt=encode(joined);(HERE/"FULL_SAVED_JOINS.json").write_text(jt)
out=R.finish("LINEAGE_COMPARISON.json",{"counts":counts,"complete_join_table":{"path":"FULL_SAVED_JOINS.json",**pin(jt)},
 "prior_data_peer":m["original_data_peer"],"qualification":"Complete joins against closed saved verdicts. No physical recurrence, query, extractor or generator is run."})
print(json.dumps(out,indent=2))
