#!/usr/bin/env python3
"""Read-only independent comparison of saved sparse-third data and original receipts.
This program does not import, evaluate, or reimplement the research recurrence.
Only authenticated JSON fields, integer mask bits, and recorded identities are read.
Outputs are written solely inside this review directory.
"""
from pathlib import Path
import hashlib, json, collections, datetime

HERE = Path(__file__).resolve().parent
SPEC = json.loads((HERE / "REVIEW_INPUTS.json").read_text())
ORIGINAL = Path(SPEC["original_directory"])
MASK = (1 << 19) - 1
counts = collections.Counter()
failures = []

def pin_bytes(b):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest(),
            "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}

def pin_value(v):
    return pin_bytes((json.dumps(v, ensure_ascii=False, separators=(",", ":")) + "\n").encode())

def check(ok, section, label):
    counts[section] += 1
    if not ok:
        failures.append({"section": section, "label": label})
        raise AssertionError(f"{section}: {label}")

def same(a, b, section, label):
    check(a == b, section, label)

def mask_ok(v):
    return type(v) is int and 0 <= v <= MASK

def exact(path, expected, section):
    b = Path(path).read_bytes()
    same(pin_bytes(b), expected, section, str(path))
    return b

def dump(name, value):
    p = HERE / name
    p.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")
    return {"path": name, **pin_bytes(p.read_bytes())}

def selected_pin(row):
    return {k: row[k] for k in ("git_blob", "bytes", "sha256")}

BOUNDARY = json.loads(exact(HERE / "BOUNDARY.json", SPEC["boundary"], "source_bindings"))
SOURCE = exact(HERE / "PROGRAM.js.txt", SPEC["source"], "source_bindings").decode()
SOURCE_PEER = json.loads(exact(HERE / "SOURCE_PEER.json", SPEC["source_peer"], "source_bindings"))
DRIVER_PEER = json.loads(exact(HERE / "DRIVER_PEER.json", SPEC["driver_peer"], "source_bindings"))
INDEX = json.loads((HERE / "ORIGINAL_INDEX.json").read_text())
same(INDEX["file_count"], 13, "original_files", "complete original count")
same(INDEX["program"], SPEC["source"], "source_bindings", "original program")
same(INDEX["source_review"], SPEC["source_peer"], "source_bindings", "original source peer")
same(INDEX["driver_review"], SPEC["driver_peer"], "source_bindings", "original driver peer")
same(SOURCE_PEER["program"], SPEC["source"], "source_bindings", "reused full source review")
same(SOURCE_PEER["boundary"], SPEC["boundary"], "source_bindings", "reused exact boundary")
same(DRIVER_PEER["mathematical_source"], SPEC["source"], "source_bindings", "driver source")
original_bytes = {}
original_values = {}
original_pins = []
for f in INDEX["files"]:
    name = f["path"]
    check(name not in original_bytes, "original_files", "unique " + name)
    b = exact(ORIGINAL / name, selected_pin(f), "original_files")
    original_bytes[name] = b
    original_pins.append({"path": name, **pin_bytes(b)})
    if name.endswith(".json"):
        original_values[name] = json.loads(b)
same(set(p.name for p in ORIGINAL.iterdir() if p.is_file()), set(original_bytes),
     "original_files", "all original local files exactly indexed")
result = original_values["RESULT_DATA.json"]
same(pin_bytes(original_bytes["RESULT_DATA.json"]), SPEC["result"], "original_files", "result identity")
same(result["complete"], True, "result_contract", "complete")
same(result["stopped"], None, "result_contract", "not stopped")
same(result["unfinished_keys"], [], "result_contract", "no unfinished states")
same(result["status"], "COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED", "result_contract", "qualified status")
same(result["limits"], BOUNDARY["algorithm_limits"], "result_contract", "unchanged resource limits")
same(result["root_mask_columns"], ["first_extra","second_extra","old_projected_dead","new_dead","live","unknown"],
     "result_contract", "full mask interpretation")
same(result["retained_forced_history"], {"two_column":73115,"third_column":66624,
     "used_in_unforced_recurrence":False,"preserved_by_exact_original_input_references":True},
     "result_contract", "forced histories only")
for k in ("old_one_column_query_replays","old_two_column_query_replays","old_third_column_query_replays",
          "incoming_image_enumerations","forced_code_searches","old_transition_model_invocations",
          "old_census_replays","Lean_invocations"):
    same(result[k], 0, "result_contract", k)
same(result["incoming_conditioned_result_unchanged"], True, "result_contract", "old incoming result retained")

raw_inputs = {}
inputs = {}
input_pins = []
for f in SPEC["mathematical_inputs"]:
    b = exact(f["path"], f["pin"], "original_inputs")
    v = json.loads(b)
    raw_inputs[f["argument"]] = b
    inputs[f["argument"]] = v[f["json_field"]] if f["json_field"] is not None else v
    input_pins.append(f)
same(BOUNDARY["inputs"], input_pins, "source_bindings", "all eight fixed inputs")
same(inputs["leftRows"], BOUNDARY["field_origin"]["leftRows"]["exact_rows"], "source_bindings", "scalar table bytes")
stages = {r["phase"]: r for r in inputs["flat"] if 22 <= r["phase"] <= 53}
same(set(stages), set(range(22,54)), "saved_stages", "all 32 phases")
stage_shape = []
for t, s in sorted(stages.items()):
    depth = 12 - ((t-1)//4 - 5)
    check(all(len(p)==depth and all(type(x) is int and 0<=x<=18 for x in p) for p in s["states"]),
          "saved_stages", f"{t} retained row depths and bounds")
    if t > 22:
        keys = []
        for e in s["edges"]:
            check(len(e)==3, "saved_edges", f"{t} triple")
            i,c,j = e
            check(0<=i<len(stages[t-1]["states"]) and c in (0,1) and 0<=j<len(s["states"]),
                  "saved_edges", f"{t} edge range")
            keys.append((i,c))
        same(len(keys), len(set(keys)), "saved_stages", f"{t} deterministic saved edge keys")
    stage_shape.append({"phase":t,"depth":depth,"rows":len(s["states"]),"edges":len(s["edges"]),
                        "states_pin":pin_value(s["states"]),"edges_pin":pin_value(s["edges"])})

# Combine immutable saved classifications using masks only. No successor is computed.
one = {}
one_summaries = []
for l in inputs["firstBase"]["levels"]:
    t = l["phase"]
    check(t not in one and t in stages, "one_memo", f"{t} unique base")
    same(len(l["visited"]),len(stages[t]["states"]), "one_memo", f"{t} visited length")
    same(len(l["live"]),len(l["visited"]), "one_memo", f"{t} live length")
    for v,p in zip(l["visited"],l["live"]):
        check(mask_ok(v) and mask_ok(p) and p & ~v == 0, "one_memo", f"{t} base masks")
    one[t] = [list(l["visited"]), list(l["live"])]
same(set(one),set(stages),"one_memo","complete base")
seen = set()
for l in inputs["firstDelta"]["memo_extension"]:
    t=l["phase"]
    check(t in one and t not in seen,"one_memo",f"{t} unique delta"); seen.add(t)
    v,p=one[t]
    same((len(l["visited_added"]),len(l["live_added"])),(len(v),len(v)),"one_memo",f"{t} delta shape")
    for i,(dv,dp) in enumerate(zip(l["visited_added"],l["live_added"])):
        check(mask_ok(dv) and mask_ok(dp) and dp & ~dv == 0 and v[i] & dv == 0,
              "one_memo",f"{t}/{i} disjoint delta")
        v[i] |= dv; p[i] |= dp
same(seen,set(stages),"one_memo","complete delta")
for t,(v,p) in sorted(one.items()):
    one_summaries.append({"phase":t,"visited":sum(x.bit_count() for x in v),"live":sum(x.bit_count() for x in p),
                          "merged_masks_pin":pin_value([v,p])})
one_count=sum(x["visited"] for x in one_summaries)
same(one_count,124289,"one_memo","complete inherited decision count")
same(one_count,inputs["firstBase"]["counts"]["visited_states"]+inputs["firstDelta"]["counts"]["added_future_states"],
     "one_memo","original count addition")

two={t:{} for t in stages}
for name,field,extension in (("twoBase","levels",False),("twoDelta","memo_extension",True)):
    seen=set()
    for l in inputs[name][field]:
        t=l["phase"]
        check(t in stages and t not in seen,"two_memo",f"{name}/{t} phase");seen.add(t)
        keys=set()
        for row in l["entries"]:
            same(len(row),5,"two_memo",f"{name}/{t} row shape")
            i,x,v,p,w=row;k=(i,x)
            check(0<=i<len(stages[t]["states"]) and 0<=x<19 and k not in keys,"two_memo",f"{name}/{t}/{k} identity");keys.add(k)
            check(all(mask_ok(z) for z in (v,p,w)) and p & ~v == 0 and w & ~p == 0,
                  "two_memo",f"{name}/{t}/{k} masks")
            old=two[t].get(k,(0,0,0))
            check(old[0]&v==0 if extension else k not in two[t],"two_memo",f"{name}/{t}/{k} no overwrite")
            two[t][k]=(old[0]|v,old[1]|p,old[2]|w)
    same(seen,set(stages),"two_memo",f"{name} all phases")
two_summaries=[]
for t,m in sorted(two.items()):
    rows=[[i,x,*r] for (i,x),r in sorted(m.items())]
    two_summaries.append({"phase":t,"buckets":len(rows),"visited":sum(r[2].bit_count() for r in rows),
                          "live":sum(r[3].bit_count() for r in rows),"merged_masks_pin":pin_value(rows)})
two_count=sum(r["visited"] for r in two_summaries)
same(two_count,38020,"two_memo","complete inherited decision count")
same(two_count,inputs["twoBase"]["counts"]["completed_future_states"]+inputs["twoDelta"]["counts"]["new_states"],
     "two_memo","original count addition")

def lower_negative(t,i,x,y):
    v,p=one[t]; b=1<<x
    if v[i]&b and not p[i]&b: return "one"
    q=two[t].get((i,x),(0,0,0)); b=1<<y
    return "two" if q[0]&b and not q[1]&b else None

old_three={t:{} for t in stages}
old_summaries=[]
seen=set()
for l in inputs["thirdBase"]["levels"]:
    t=l["phase"];check(t in stages and t not in seen,"third_memo",f"{t} phase");seen.add(t)
    for row in l["entries"]:
        same(len(row),6,"third_memo",f"{t} shape")
        i,x,y,v,p,w=row;k=(i,x,y)
        check(0<=i<len(stages[t]["states"]) and 0<=x<19 and 0<=y<19 and k not in old_three[t],
              "third_memo",f"{t}/{k} key")
        check(all(mask_ok(z) for z in (v,p,w)) and v>0 and p & ~v == 0 and w & ~p == 0,
              "third_memo",f"{t}/{k} masks")
        check(not p or lower_negative(t,i,x,y) is None,"third_memo",f"{t}/{k} positive projection consistency")
        old_three[t][k]=(v,p,w)
    old_summaries.append({"phase":t,"buckets":len(l["entries"]),
        "visited":sum(r[3].bit_count() for r in l["entries"]),
        "live":sum(r[4].bit_count() for r in l["entries"]),"entries_pin":pin_value(l["entries"])})
same(seen,set(stages),"third_memo","complete inherited phases")
old_count=sum(r["visited"] for r in old_summaries)
same(old_count,66547,"third_memo","inherited total")
same(sum(r["live"] for r in old_summaries),7144,"third_memo","inherited live")
same(sum(r["buckets"] for r in old_summaries),13800,"third_memo","inherited buckets")
same(inputs["thirdBase"]["counts"]["completed_future_states"],old_count,"third_memo","original declared total")

forced_summaries=[]
for name,extras,total in (("twoBase",2,73115),("thirdBase",3,66624)):
    seen=set();actual=0
    for l in inputs[name]["forced_levels"]:
        t=l["phase"];check(t in (22,23,24) and t not in seen,"forced_history",f"{name}/{t} phase");seen.add(t)
        same(l.get("unfinished_keys",[]),[],"forced_history",f"{name}/{t} complete")
        keys=set()
        for k,v in l["entries"]:
            check(type(k) is int and 0<=k<len(stages[t]["states"])*19**extras*8 and k not in keys and
                  v in (0,1,2) and k%8 < 1<<(25-t),"forced_history",f"{name}/{t}/{k} immutable record")
            keys.add(k)
        actual+=len(keys)
        forced_summaries.append({"source":name,"phase":t,"entries":len(keys),"entries_pin":pin_value(l["entries"]),
                                 "used_as_unforced_decision":False})
    same(seen,{22,23,24},"forced_history",name+" phases")
    same(actual,total,"forced_history",name+" exact count")

# Every new saved bucket is disjoint from every inherited third-column bucket.
new_three={t:{} for t in stages}
new_rows=[]
new_summaries=[]
seen=set()
for l in result["memo_extension"]:
    t=l["phase"];check(t in stages and t not in seen,"new_memo",f"{t} phase");seen.add(t)
    same(l["entries"],sorted(l["entries"]),"new_memo",f"{t} canonical order")
    for row in l["entries"]:
        same(len(row),6,"new_memo",f"{t} shape")
        i,x,y,v,p,w=row;k=(i,x,y);old=old_three[t].get(k,(0,0,0))
        check(0<=i<len(stages[t]["states"]) and 0<=x<19 and 0<=y<19 and k not in new_three[t],
              "new_memo",f"{t}/{k} identity")
        check(all(mask_ok(z) for z in (v,p,w)) and v>0 and p & ~v == 0 and w & ~p == 0,
              "new_memo",f"{t}/{k} completed masks")
        same(v&old[0],0,"new_memo",f"{t}/{k} no inherited overwrite")
        same(lower_negative(t,i,x,y),None,"new_memo",f"{t}/{k} no shorter-negative insertion")
        new_three[t][k]=(v,p,w)
        new_rows.append({"phase":t,"row":row,"inherited_masks":list(old),"disjoint":True,
                         "shorter_projection_negative":False})
    new_summaries.append({"phase":t,"buckets":len(l["entries"]),
        "visited":sum(r[3].bit_count() for r in l["entries"]),
        "live":sum(r[4].bit_count() for r in l["entries"]),
        "entries_pin":pin_value(l["entries"])})
same(seen,set(stages),"new_memo","all 32 explicit phases")
new_count=sum(r["visited"] for r in new_summaries)
new_live=sum(r["live"] for r in new_summaries)
same((new_count,new_live,new_count-new_live),(8843,353,8490),"new_memo","complete exact new totals")
same(sum(r["buckets"] for r in new_summaries),773,"new_memo","new buckets")
same(new_three[53],{},"new_memo","zero new terminal classifications")
same((result["counts"]["completed_new_future_states"],result["counts"]["new_future_live"],
      result["counts"]["new_future_dead"],result["counts"]["entered_future_states"],
      result["counts"]["reserved_memo_buckets"]),(8843,353,8490,8843,773),"new_memo","result counts")
same(result["counts"]["unfinished_states"],0,"new_memo","completed-only extension")

lookup=inputs["lookup"]
same(lookup["total_initial_triples"],27436,"root_projection","lookup domain")
same(lookup["roots"].__len__(),4,"root_projection","lookup roots")
same(result["lookup_git_blob"],next(f["pin"]["git_blob"] for f in input_pins if f["argument"]=="lookup"),
     "root_projection","lookup immutable identity")
root_rows=[]
root_summaries=[]
positive_triples=[]
all_completed=all_prior=0
for ri,(r,old) in enumerate(zip(result["roots"],lookup["roots"])):
    same(r["parameter"],BOUNDARY["root_contract"]["roots"][ri],"root_projection",f"{ri} parameter")
    same(r["parameter"],old["parameter"],"root_projection",f"{ri} lookup parameter")
    same(r["old_index"],BOUNDARY["root_contract"]["old_indices"][ri],"root_projection",f"{ri} index")
    same(r["old_index"],old["old_index"],"root_projection",f"{ri} same index")
    same(r["seed"],old["seed"],"root_projection",f"{ri} same prefix")
    same(r["seed"],stages[22]["states"][r["old_index"]],"root_projection",f"{ri} physical saved row")
    same((len(r["masks"]),len(old["masks"]),len(old["all_saved_memos_masks"])),(361,361,361),
         "root_projection",f"{ri} full pair grid")
    pairs=set();prior=added=live=unknown=0;root_positive=[]
    for row,pre,all_pre in zip(r["masks"],old["masks"],old["all_saved_memos_masks"]):
        same(len(row),6,"root_masks",f"{ri} six columns")
        x,y,d0,dn,p,u=row
        same([x,y],pre[:2],"root_masks",f"{ri}/{x}/{y} same pair")
        check(0<=x<19 and 0<=y<19 and (x,y) not in pairs,"root_masks",f"{ri}/{x}/{y} unique pair");pairs.add((x,y))
        check(all(mask_ok(z) for z in (d0,dn,p,u)),"root_masks",f"{ri}/{x}/{y} bounded masks")
        same(pre[3:6],[0,0,0],"root_masks",f"{ri}/{x}/{y} original one-only negative")
        same(d0,pre[2],"root_masks",f"{ri}/{x}/{y} prior mask preserved")
        same(all_pre,[x,y,pre[2],0,pre[6]],"root_masks",f"{ri}/{x}/{y} all-memo lookup preserved")
        same((d0|dn|p|u),MASK,"root_masks",f"{ri}/{x}/{y} complete union")
        same(sum(z.bit_count() for z in (d0,dn,p,u)),19,"root_masks",f"{ri}/{x}/{y} pairwise disjoint")
        same(dn|p|u,pre[6],"root_masks",f"{ri}/{x}/{y} only unknowns extended")
        same(u,0,"root_masks",f"{ri}/{x}/{y} no pending")
        wanted=MASK if x in BOUNDARY["root_contract"]["unknown_first_extras"][ri] else 0
        same(pre[6],wanted,"root_masks",f"{ri}/{x}/{y} exact sparse grid")
        reason=lower_negative(22,r["old_index"],x,y)
        same(d0,MASK if reason=="one" else 0,"root_masks",f"{ri}/{x}/{y} old negative lookup")
        saved=new_three[22].get((r["old_index"],x,y),(0,0,0))
        same(saved[0],dn|p,"root_masks",f"{ri}/{x}/{y} exact new visited root mask")
        same(saved[1],p,"root_masks",f"{ri}/{x}/{y} exact new live root mask")
        same(old_three[22].get((r["old_index"],x,y),(0,0,0))[0] & pre[6],0,
             "root_masks",f"{ri}/{x}/{y} no old third overwrite")
        for z in range(19):
            b=1<<z
            if p&b: root_positive.append([x,y,z]);positive_triples.append({"root":ri,"parameter":r["parameter"],"triple":[x,y,z]})
        prior+=d0.bit_count();added+=dn.bit_count();live+=p.bit_count();unknown+=u.bit_count()
        root_rows.append({"root":ri,"row":row,"lookup_row":pre,"new_saved_masks":list(saved),"all_saved_lookup":all_pre})
    same(len(pairs),361,"root_projection",f"{ri} all pairs")
    same((prior,added,live,unknown),(r["known_dead_before"],r["new_dead"],r["known_live"],r["unknown"]),
         "root_projection",f"{ri} declared mask counts")
    same(prior+added,r["known_dead"],"root_projection",f"{ri} total dead")
    same(prior+added+live+unknown,6859,"root_projection",f"{ri} all triples")
    same(r["first_positive"],root_positive[0] if root_positive else None,"root_projection",f"{ri} first positive")
    same(r["all_unforced_extensions_closed"],prior+added==6859,"root_projection",f"{ri} closure flag")
    same(r["status"],"POSITIVE_PARTIAL_PATH_OBSTRUCTS_UNCONDITIONAL_CLOSURE" if live else "COMPUTATIONAL_UNFORCED_FAMILY_CLOSED",
         "root_projection",f"{ri} qualified status")
    all_prior+=prior;all_completed+=added+live
    root_summaries.append({k:r[k] for k in ("parameter","old_index","known_dead_before","new_dead","known_dead","known_live","unknown","total","first_positive","all_unforced_extensions_closed","status")})
same((all_prior,all_completed),(23104,4332),"root_projection","full original/sparse partition")
same([(r["known_dead"],r["known_live"]) for r in result["roots"]],[(6859,0),(6859,0),(6726,133),(6859,0)],
     "root_projection","exact four outcomes")
same(len(positive_triples),133,"positive_projection","all retained positives")
check(all(r["root"]==2 and r["triple"][0]==0 for r in positive_triples),
      "positive_projection","every positive has C first_extra zero")
same([r["triple"] for r in positive_triples],sorted(r["triple"] for r in positive_triples),
     "positive_projection","canonical positive list")
positive_by_second=[]
for y in range(19):
    zs=[r["triple"][2] for r in positive_triples if r["triple"][1]==y]
    positive_by_second.append({"first_extra":0,"second_extra":y,"third_extras":zs,"count":len(zs)})

dependencies=[]
for field,arity in (("one_column_negative",3),("two_column_negative",4),("inherited_three_column_negative",5)):
    values=result["dependency_references"][field]
    same(values,sorted(values),"dependency_records",field+" canonical")
    same(len(values),len({tuple(x) for x in values}),"dependency_records",field+" unique")
    for row in values:
        same(len(row),arity,"dependency_records",field+" arity")
        t,i,x,*rest=row
        check(t in stages and 0<=i<len(stages[t]["states"]) and 0<=x<19,
              "dependency_records",field+" key")
        if arity==3:
            v,p=one[t][0][i],one[t][1][i];bit=1<<x; witness=[v,p]
        elif arity==4:
            y,=rest;check(0<=y<19,"dependency_records","two suffix bound")
            v,p,w=two[t][(i,x)];bit=1<<y;witness=[v,p,w]
        else:
            y,z=rest;check(0<=y<19 and 0<=z<19,"dependency_records","third suffix bounds")
            v,p,w=old_three[t][(i,x,y)];bit=1<<z;witness=[v,p,w]
        check(v&bit and not p&bit,"dependency_records",field+" exact inherited negative")
        dependencies.append({"kind":field,"key":row,"inherited_mask_record":witness,"known_negative":True})
same([len(result["dependency_references"][k]) for k in result["dependency_references"]],[18,41,158],
     "dependency_records","complete reference counts")

# Original single-invocation provenance. This reads receipts; it does not rerun the driver.
execution=original_values["EXECUTION_RECEIPT.json"]; host=original_values["HOST_RECEIPT.json"]
query=original_values["QUERY_STARTED.json"]; lock=original_values["INVOCATION_LOCK.json"]
auth=original_values["INPUT_AUTHENTICATION.json"]; ha=original_values["HOST_AUTHENTICATION.json"]
command=original_values["HOST_COMMAND.json"]; attempt=original_values["HOST_ATTEMPT_STARTED.json"]
child=original_values["HOST_CHILD_STARTED.json"]
invocation="16c0650ba465493cabcabb4e74980c1e"
for name,obj in (("execution",execution),("host",host),("query",query),("lock",lock),("input",auth),("attempt",attempt)):
    same(obj["invocation_id"],invocation,"execution_receipts",name+" invocation")
same(execution["started"],query,"execution_receipts","complete original start record")
for obj in (execution,query,auth):
    same(obj["program"],SPEC["source"],"execution_receipts","source identity")
    same(obj["boundary"],SPEC["boundary"],"execution_receipts","boundary identity")
same(auth["inputs"],input_pins,"execution_receipts","full authenticated input list")
same(ha["inputs"],[{k:f[k] for k in ("argument","path","pin")} for f in input_pins],
     "execution_receipts","independent host authentication list")
same(ha["source"],SPEC["source"],"execution_receipts","host source")
same(ha["boundary"],SPEC["boundary"],"execution_receipts","host boundary")
same(ha["worker"],DRIVER_PEER["worker"],"execution_receipts","exact reviewed worker")
same(ha["monitor_source"],DRIVER_PEER["monitor"],"execution_receipts","exact reviewed monitor")
same(ha["bindings"],DRIVER_PEER["bindings"],"execution_receipts","exact reviewed fixed bindings")
same(ha["query_invocations_so_far"],0,"execution_receipts","preflight before invocation")
same(auth["mathematical_invocations_before_this_record"],0,"execution_receipts","worker before invocation")
same(auth["forced_histories_are_not_root_premises"],True,"execution_receipts","no forced premise")
same(execution["counts"],result["counts"],"execution_receipts","complete count identity")
same(execution["status"],result["status"],"execution_receipts","result status")
same((execution["complete"],execution["stopped"]),(True,None),"execution_receipts","complete receipt")
same(selected_pin(execution["original_result"]),SPEC["result"],"execution_receipts","raw result binding")
same(execution["new_mathematical_invocations"],1,"execution_receipts","one recorded invocation")
for er,r in zip(execution["roots"],result["roots"]):
    same(er,{k:r[k] for k in er},"execution_receipts","complete root receipt projection")
same(host["exit_code"],0,"execution_receipts","original child rc")
for k in ("kill_reason","host_error","verification_error"):
    same(host[k],None,"execution_receipts",k)
same((host["original_result_raw_verified"],host["query_started_marker_present"]),(True,True),"execution_receipts","retained raw outcome")
same((host["mathematical_invocations"],host["mathematical_invocation_upper_bound"],host["retry_allowed"]),(1,1,False),
     "execution_receipts","single invocation/no retry")
same(host["command"],lock["command"],"execution_receipts","exact lock command")
same(command["command"],host["command"],"execution_receipts","exact executed command")
same(child["pid"],auth["process"]["pid"],"execution_receipts","same child pid")
same(lock["monitor_pid"],auth["process"]["ppid"],"execution_receipts","same parent pid")
same(lock["worker_pin"],DRIVER_PEER["worker"],"execution_receipts","same reviewed worker")
same(lock["node_pin"],ha["node"]["pin"],"execution_receipts","original observed binary identity")
same(auth["process"]["execArgv"],["--max-old-space-size=1536"],"execution_receipts","bounded Node argument")
same(host["limits"],{"wall_seconds":60,"node_old_space_mib":1536,"rss_bytes":2147483648,"result_bytes":134217728},
     "execution_receipts","unchanged driver limits")
check(0<=host["host_wall_seconds"]<=60 and 0<=host["through_child_exit_seconds"]<=host["host_wall_seconds"],
      "execution_receipts","recorded wall bound")
check(0<=result["elapsed_ms"]<=execution["elapsed_call_ms"]<=1000*host["host_wall_seconds"],
      "execution_receipts","algorithm/call/host timer scopes")
for row in host["artifacts"]:
    same(selected_pin(row),pin_bytes(original_bytes[row["path"]]),"execution_receipts","host raw artifact "+row["path"])
same(set(x["path"] for x in host["artifacts"]),set(original_bytes)-{"HOST_RECEIPT.json"},
     "execution_receipts","all 12 externally hashed original siblings")
same(original_bytes["STDERR.txt"],b"","execution_receipts","original empty stderr")
stdout=json.loads(original_bytes["STDOUT.txt"])
same(stdout["counts"],result["counts"],"execution_receipts","stdout complete count copy")
same(stdout["result"],SPEC["result"],"execution_receipts","stdout raw result identity")
same(selected_pin(stdout["receipt"]),pin_bytes(original_bytes["EXECUTION_RECEIPT.json"]),
     "execution_receipts","stdout original receipt identity")
for row,r in zip(stdout["roots"],result["roots"]):
    same(row,{"parameter":r["parameter"],"dead":r["known_dead"],"live":r["known_live"],"unknown":r["unknown"],
              "first_positive":r["first_positive"]},"execution_receipts","stdout root projection")
samples=[json.loads(line) for line in original_bytes["RSS_SAMPLES.jsonl"].splitlines()]
same(len(samples),host["rss_observation"]["samples"],"execution_receipts","full sample count")
same(max(x["rss_bytes"] for x in samples),host["rss_observation"]["peak_observed_bytes"],
     "execution_receipts","sampled RSS maximum")
same(max(x["hwm_bytes"] for x in samples),host["rss_observation"]["maximum_reported_VmHWM_bytes"],
     "execution_receipts","sampled high-water maximum")
check(all(x["pid"]==child["pid"] and 0<=x["rss_bytes"]<=x["hwm_bytes"]<=2147483648 for x in samples),
      "execution_receipts","sampled child and bounds")
same([x["elapsed_seconds"] for x in samples],sorted(x["elapsed_seconds"] for x in samples),
     "execution_receipts","sample order")

# Full immutable input and original-byte readback after all comparisons.
for f in input_pins:
    exact(f["path"],f["pin"],"post_readback")
for f in INDEX["files"]:
    exact(ORIGINAL/f["path"],selected_pin(f),"post_readback")
same(result["counts"]["inherited_third_hits"],result["counts"]["inherited_third_dead_hits"]+result["counts"]["inherited_third_live_hits"],
     "reported_metrics","reported inherited hits arithmetic")
check(result["counts"]["new_future_transitions"]<=2*new_count and
      result["counts"]["new_future_missing_edges"]<=result["counts"]["new_future_transitions"],
      "reported_metrics","reported bounded transition accounting")

artifacts=[]
artifacts.append(dump("ORIGINAL_INPUT_COMPARISON.json",{
    "schema":"P196.sparse-third-original-byte-comparison.v1","source":SPEC["source"],"boundary":SPEC["boundary"],
    "source_peer":SPEC["source_peer"],"driver_peer":SPEC["driver_peer"],"inputs":input_pins,
    "originals":original_pins,"pre_and_post_readback":"ALL_EXACT",
    "same_invocation_id":invocation,"raw_execution_unchanged":True,"stage_shapes":stage_shape,
    "recorded_timing":{"algorithm_ms":result["elapsed_ms"],"call_ms":execution["elapsed_call_ms"],
                       "host_wall_seconds":host["host_wall_seconds"]},
    "recorded_memory":host["rss_observation"],
    "historical_host_binary":"Compared original metadata only; no new version or binary invocation."}))
artifacts.append(dump("INHERITED_AND_NEW_MEMO_COMPARISON.json",{
    "schema":"P196.sparse-third-mask-memo-comparison.v1",
    "one":one_summaries,"two":two_summaries,"third":old_summaries,"forced_history":forced_summaries,
    "new_summary":new_summaries,"all_new_records":new_rows,"all_negative_dependencies":dependencies,
    "one_total":one_count,"two_total":two_count,"third_total":old_count,
    "new_total":new_count,"new_live":new_live,"new_dead":new_count-new_live,
    "forced_history_used_for_unforced_classification":False,
    "method":"Integer-mask readback and disjointness only. No low-carry, update, future, forced, successor, or transition evaluation."}))
artifacts.append(dump("ROOT_AND_POSITIVE_PROJECTION.json",{
    "schema":"P196.sparse-third-complete-root-projection.v1",
    "result":SPEC["result"],"roots":root_summaries,"all_1444_mask_comparisons":root_rows,
    "all_133_positive_triples":positive_triples,"positive_by_second_extra":positive_by_second,
    "all_positive_first_extras":[0],"unconditional_closed_root_indices":[0,1,3],
    "conditional_C_scope":"For C=(6,0,5,4), all saved positive triples have first_extra=0. Computational closure of actual C additionally needs the independently reviewed incoming nonzero theorem and finite/actual transport.",
    "width_assumption":15,"width_derived_from_original_15_premises":False,
    "negative_computation_is_not_a_Lean_certificate":True}))
summary={
 "schema":"P196.sparse-unforced-third-data-independent-comparison.v1",
 "status":"PASS_SAVED_DATA_AND_ORIGINAL_PROVENANCE_ONLY",
 "checks":sum(counts.values()),"checks_by_section":dict(counts),"failures":failures,
 "source":SPEC["source"],"result":SPEC["result"],"components":artifacts,
 "result_counts":result["counts"],"roots":root_summaries,
 "recomputed_from_saved_masks":{
   "one":one_count,"two":two_count,"third":old_count,"new":new_count,"new_live":new_live,
   "new_dead":new_count-new_live,"root_old_negative":all_prior,"root_new_completed":all_completed,
   "positive_triples":len(positive_triples),"positive_first_extras":[0]},
 "reported_only_not_replayed":{
   k:result["counts"][k] for k in ("known_one_column_dead_hits","known_two_column_dead_hits","inherited_third_hits",
       "inherited_third_dead_hits","inherited_third_live_hits","new_future_transitions","new_future_missing_edges",
       "future_cache_hits")},
 "qualification":"This independently verifies exact stored bytes, mask accounting, inherited/new disjointness, root projections and original single-invocation receipts. It does not recompute any recurrence, certify completeness of generated Lean trees, claim compilation, or derive width15 from original width12 premises.",
 "review_actions":{"recurrence_evaluations":0,"research_queries":0,"old_query_replays":0,"native_invocations":0,
                   "object_reads_or_installations":0,"source_or_input_mutations":0}}
summary_pin=dump("COMPARISON.json",summary)
print(json.dumps({"status":summary["status"],"checks":summary["checks"],"counts":dict(counts),
                  "positive_projection":positive_by_second,"components":artifacts,"comparison":summary_pin},indent=2))
