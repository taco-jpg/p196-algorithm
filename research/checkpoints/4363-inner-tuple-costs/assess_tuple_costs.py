"""Inactive costs and tuple-local support on the frozen52425 masks.
No CNF payload, graph generation, global propagation, search or source mutation.
"""
from pathlib import Path
from types import SimpleNamespace
from collections import Counter
import argparse,ast,hashlib,json,time
P=Path(__file__).resolve().parent
PINS={
 "rank-data.json":"088b6b28daec9378b8ed3ee2c50cfbfc05234aa92e6b121908f6573ce1dca2fd",
 "fourth-graph.json":"bf7edf39a66ddeced8e8843ec632bedaa4601290e50fdd7d3c40da618593a00a",
 "frozen-inner-snapshots.json":"acbe4a83356c7c34b30a73d2e763e43ef1fa54a2ae222eb67ad699e3e27627f4"
}
OLD_PINS={
 "cdcl-model.json":"f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
 "sat-mapping.json":"68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b",
 "reference_cdcl_encoding.py":"7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488",
 "emit_fourth_pair_supplement.py":"7eb795c4e7c097b9ce69fb40404237abf1faead4e36b29164550aa0b74279cda"
}
def sha(data):return hashlib.sha256(data).hexdigest()
def need(v,msg):
 if not v:raise ValueError(msg)
def pinned(root,pins):
 out={}
 for name,pin in pins.items():
  data=(root/name).read_bytes();need(sha(data)==pin,"Changed "+name);out[name]=data
 return out
def one_function(data,name):
 tree=ast.parse(data.decode())
 functions=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name==name]
 need(len(functions)==1,"Missing exact helper "+name)
 scope={};exec(compile(ast.Module(body=functions,type_ignores=[]),"pinned_"+name,"exec"),scope)
 return scope[name]
def digits(code,n):
 vals=[]
 for _ in range(n):vals.append(code%19);code//=19
 need(code==0,"Out-of-range saved code")
 return tuple(vals)
def families(graph,ranks):
 old=graph["stages"][0];fourth=graph["stages"][-1]
 all5=[[r["code"] for r in rows] for rows in ranks["ranked"]]
 final5=[[r["code"] for r in rows if r["rank"]==0] for rows in ranks["ranked"]]
 triples=[sorted({c//19 for c in rows}) for rows in final5]
 pairs=[sorted({c//361 for c in rows}) for rows in final5]
 pair0=[sorted({c//19 for c in rows}) for rows in old]
 direct4=[];direct5=[];fp=[];ft=[];fq=[]
 for p in range(12):
  a,b,c,d,e,f=map(set,(old[p],fourth[p],all5[p],final5[p],triples[p],pairs[p]))
  need(len(c)==len(all5[p])==19*len(b) and all(x//19 in b for x in c),"Changed Fifth seed")
  need(d<=c and e<=b,"Changed saved projections")
  direct4.append(sorted(a-b));direct5.append(sorted(c-d))
  fp.append(sorted(set(pair0[p])-f))
  ft.append(sorted(x for x in a if x//19 in f and x not in e))
  fq.append(sorted(x for x in c if x//19 in e and x not in d))
  for x in a:
   need((x//19 in fp[-1] or x in ft[-1])==(x not in e),"Triple factor coverage")
  for x in c:
   need((x//361 in fp[-1] or x//19 in ft[-1] or x in fq[-1])==(x not in d),
        "Full-code factor coverage")
 result={"direct_fourth":(direct4,[19,20,21]),"direct_fifth":(direct5,[18,19,20,21]),
         "factored_pairs":(fp,[20,21]),"factored_triples":(ft,[19,20,21]),
         "factored_four_tuples":(fq,[18,19,20,21])}
 counts={k:sum(map(len,v[0])) for k,v in result.items()}
 need(counts=={"direct_fourth":2137,"direct_fifth":8592,"factored_pairs":22,
      "factored_triples":1811,"factored_four_tuples":6844},"Saved deletion counts changed")
 return result,(old,fourth,final5,pairs),counts
def estimate(codes,columns,model,mapping,blocker,norm):
 enc=SimpleNamespace(model=SimpleNamespace(dom=model["dom"]),bits=mapping["bits"])
 decoded=[[(c,digits(c,len(columns))) for c in phase] for phase in codes]
 result={"source_phase_tuples":sum(map(len,codes)),"raw_actual_row_tuples":20*sum(map(len,codes)),
  "emitted_clauses":0,"domain_skipped":0,"tautology_skipped":0,"empty_clauses":0,
  "literal_occurrences":0,"body_bytes":0,"max_variable":0,"new_variables":0}
 lengths=Counter();rows=[];empty=[]
 for t,ids in enumerate(model["X"]):
  variables=[ids[c] for c in columns]
  need(len(set(variables))==len(columns),"Aliased original coefficient IDs")
  local={"row":t,"emitted":0,"domain_skipped":0,"tautology_skipped":0,"literals":0,"bytes":0}
  for code,values in decoded[t%12]:
   raw=blocker(enc,list(zip(variables,values)))
   if raw is None:
    result["domain_skipped"]+=1;local["domain_skipped"]+=1;continue
   clause=norm(raw)
   if clause is None:
    result["tautology_skipped"]+=1;local["tautology_skipped"]+=1;continue
   result["emitted_clauses"]+=1;local["emitted"]+=1
   if not clause:
    result["empty_clauses"]+=1
    if len(empty)<8:empty.append({"row":t,"code":code,"columns":columns,"values":values})
   count=len(clause);size=sum(len(str(v))+1 for v in clause)+2
   lengths[count]+=1;result["literal_occurrences"]+=count;local["literals"]+=count
   result["body_bytes"]+=size;local["bytes"]+=size
   result["max_variable"]=max(result["max_variable"],max(map(abs,clause),default=0))
  rows.append(local)
 need(result["emitted_clauses"]+result["domain_skipped"]+result["tautology_skipped"]==
      result["raw_actual_row_tuples"],"Cost accounting")
 result.update(columns=columns,length_counts=dict(sorted(lengths.items())),rows=rows,empty_examples=empty)
 result["dimacs_bytes_without_comments"]=result["body_bytes"]+len("p cnf 306606 "+str(result["emitted_clauses"])+"\n")
 result["scope"]="Counts only; no clause payload retained. Original root-domain guards only; no cross-clause minimization."
 return result

def supported(tuples,masks):
 count=0;support=[0]*len(masks)
 for values in tuples:
  if all(mask>>value&1 for mask,value in zip(masks,values)):
   count+=1
   for j,value in enumerate(values):support[j]|=1<<value
 return count,support

def diagnostic(masks,tables):
 old,fourth,final5,pairs=tables
 decode=lambda phases,n:[[digits(c,n) for c in p] for p in phases]
 old,final,fifth,pair=decode(old,3),decode(fourth,3),decode(final5,4),decode(pairs,2)
 sums=Counter();rows=[];phase=[Counter() for _ in range(12)]
 for t,mask in enumerate(masks):
  p=t%12;nold,_=supported(old[p],mask[1:])
  nf,fs=supported(final[p],mask[1:])
  nq,qs=supported(fifth[p],mask)
  np,ps=supported(pair[p],mask[2:])
  pair_masks=[mask[0],mask[1],*ps] if np else [0,0,0,0]
  fourth_masks=[mask[0],*fs] if nf else [0,0,0,0]
  counts={"old_triples":nold,"fourth_triples":nf,
   "fifth_seed_four_tuples":nf*mask[0].bit_count(),"final_fifth_four_tuples":nq,
   "pair_only_four_tuples":np*mask[0].bit_count()*mask[1].bit_count(),
   "fourth_removed_values":sum((a&~b).bit_count() for a,b in zip(mask,fourth_masks)),
   "fifth_removed_values":sum((a&~b).bit_count() for a,b in zip(mask,qs)),
   "fifth_extra_values_beyond_pairs":sum((a&~b).bit_count() for a,b in zip(pair_masks,qs)),
   "fifth_extra_values_beyond_fourth":sum((a&~b).bit_count() for a,b in zip(fourth_masks,qs)),
   "empty_fourth_row":int(nf==0),"empty_fifth_row":int(nq==0)}
  need(nq<=counts["fifth_seed_four_tuples"] and nq<=counts["pair_only_four_tuples"],"Support count order")
  need(all(q&~m==0 for q,m in zip(qs,mask)),"Support expands a frozen mask")
  sums.update(counts);phase[p].update(counts)
  rows.append({"row":t,**counts,"fourth_support":fourth_masks,"fifth_support":qs,"pair_support":pair_masks})
 return {"totals":dict(sums),"by_phase":[dict(x) for x in phase],"rows":rows}
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("--inputs",required=True)
 args=parser.parse_args();started=time.monotonic()
 fixed=pinned(P,PINS);raw=pinned(Path(args.inputs),OLD_PINS)
 graph=json.loads(fixed["fourth-graph.json"]);ranks=json.loads(fixed["rank-data.json"])
 snapshots=json.loads(fixed["frozen-inner-snapshots.json"])
 model=json.loads(raw["cdcl-model.json"]);mapping=json.loads(raw["sat-mapping.json"])
 need(len(model["X"])==240 and all(len(r)==23 for r in model["X"]),"Changed width/time")
 need(snapshots["columns"]==[18,19,20,21] and snapshots["cursor_nodes"]==52425,"Changed snapshot scope")
 blocker=one_function(raw["reference_cdcl_encoding.py"],"blocker_clause")
 norm=one_function(raw["emit_fourth_pair_supplement.py"],"norm")
 fam,tables,counts=families(graph,ranks)
 costs={name:estimate(codes,columns,model,mapping,blocker,norm) for name,(codes,columns) in fam.items()}
 groups={}
 for snap in snapshots["snapshots"]:
  masks=snap["masks"]
  need(len(masks)==240 and all(len(row)==4 and all(type(m)is int and 0<m<1<<19 for m in row) for row in masks),
       "Wrong frozen coefficient masks")
  encoded=json.dumps(masks,separators=(",",":")).encode();key=sha(encoded)
  if key not in groups:groups[key]={"snapshot_names":[],"masks":masks}
  groups[key]["snapshot_names"].append(snap["name"])
 support=[]
 for key,group in groups.items():
  support.append({"masks_sha256":key,"snapshots":group["snapshot_names"],
                  **diagnostic(group["masks"],tables)})
 def total(names):
  return {key:sum(costs[name][key] for name in names) for key in
   ("emitted_clauses","domain_skipped","tautology_skipped","empty_clauses","literal_occurrences","body_bytes")}
 direct=total(["direct_fourth","direct_fifth"])
 factored=total(["factored_pairs","factored_triples","factored_four_tuples"])
 result={"classification":"INACTIVE COMPUTATIONAL COST AND TUPLE-LOCAL SUPPORT ASSESSMENT",
  "source_sha256":sha(Path(__file__).read_bytes()),"source_inputs":PINS,"original_inputs":OLD_PINS,
  "fourth_checkpoint":"1d2bf2fd46cd09f75a4718e5b6e54a3f876d46e3",
  "fifth_checkpoint":"1472d1a55d8d4f6905a4e5fa5db1d03cfea8b3c0",
  "original_archive_commit":"78cd3c9cd9c5133d743ef1934547c9212242af65",
  "phase_tuple_counts":counts,"costs":costs,"direct_total":direct,"factored_total":factored,
  "raw_direct_clauses":214580,"raw_factored_clauses":173540,
  "factored_saved_clauses":direct["emitted_clauses"]-factored["emitted_clauses"],
  "factored_saved_body_bytes":direct["body_bytes"]-factored["body_bytes"],
  "original_cnf_clauses":1181020,"original_cnf_bytes":25920564,
  "snapshot_count":len(snapshots["snapshots"]),"distinct_inner_mask_snapshots":len(groups),
  "local_support":support,"elapsed_seconds":time.monotonic()-started,
  "calls":{"graph_generation":0,"edge_enumeration":0,"global_propagation":0,"solver":0,"lean_compiler":0},
  "payload_emitted":False,"running_constructor_modified":False,
  "formal_status":"Fourth/Fifth finite acceptance and exact exports remain separate prerequisites; no filter activated.",
  "limitations":[
   "Costs use original root domains only. Conditional frame masks do not authorize global clause omission.",
   "Local tuple-support unions do not simulate CNF propagation or prove solver speed.",
   "Saved frames are parent domains, not a claim about all remaining alternatives or native learned state.",
   "Factoring is checked against saved state sets; it adds no new physical edge or graph computation.",
   "No mathematical existence, refutation or P196 verdict is claimed."]}
 dest=P/"tuple-cost-support.json"
 need(not dest.exists(),"Refuse to overwrite an earlier assessment")
 dest.write_text(json.dumps(result,separators=(",",":"))+"\n")
 summary={k:result[k] for k in ["classification","phase_tuple_counts","direct_total","factored_total",
  "factored_saved_clauses","factored_saved_body_bytes","snapshot_count","distinct_inner_mask_snapshots","elapsed_seconds"]}
 summary["support_totals"]=[{"snapshots":s["snapshots"],"totals":s["totals"]} for s in support]
 summary["result_sha256"]=sha(dest.read_bytes());summary["result_bytes"]=dest.stat().st_size
 print(json.dumps(summary))
if __name__=="__main__":main()
