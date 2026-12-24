"""Inspect retained graph data and saved closing paths; zero graph expansion."""
from pathlib import Path
from datetime import datetime,timezone
import gzip,json,hashlib,time
ROOT=Path(__file__).resolve().parent
SRC=ROOT/"result"
def read(name):
    return json.loads(gzip.decompress((SRC/(name+".json.gz")).read_bytes()))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
start=time.monotonic()
states=read("augmented_states")
parents=read("augmented_parents")
closures=read("closing_digits")
lengths=[]
for i,p in enumerate(parents):
    if p is None:
        assert i==0
        lengths.append(0)
    else:
        assert p[0]<i
        lengths.append(lengths[p[0]]+1)
    assert states[i][2]==min(14,lengths[i])
rows=[]
for node,ds in enumerate(closures):
    if not ds:continue
    entries=[{"augmented_state_id":i,"residue":s[1],"depth_cap":s[2],
              "first_parent_path_pairs":lengths[i],"m":lengths[i]-2,
              "residue_compatible_digits":[d for d in ds if (s[1]+d)%11==0]}
             for i,s in enumerate(states) if s[0]==node]
    rows.append({"node":node,"closing_digits":ds,"observed_residues":sorted({x["residue"] for x in entries}),
                 "depth_caps":sorted({x["depth_cap"] for x in entries}),
                 "first_parent_path_m_values":sorted({x["m"] for x in entries}),
                 "saved_augmented_paths":entries})
OLD=ROOT.parent/"p196_thirteenth_center_discovery/result"
preservation={}
cached={"augmented_states":states,"augmented_parents":parents,"closing_digits":closures}
for name in ["nodes","edges","depths","parents","augmented_states","augmented_parents","augmented_transitions","closing_digits","closure_complete"]:
    before=json.loads(gzip.decompress((OLD/(name+".json.gz")).read_bytes()))
    after=cached[name] if name in cached else read(name)
    assert after[:len(before)]==before,name
    preservation[name]={"original_length":len(before),"current_length":len(after),"retained_prefix_exact":True,
                        "original_file_sha256":sha(OLD/(name+".json.gz")),
                        "current_file_sha256":sha(SRC/(name+".json.gz"))}
completed=set(read("completed"));queue=read("physical_frontier");interrupted=read("physical_interrupted")
assert interrupted=={"node":86045,"next_child_index":35}
assert len(queue)==len(set(queue)) and not completed&set(queue)
assert interrupted["node"] not in completed|set(queue)
assert completed|set(queue)|{interrupted["node"]}==set(range(len(closures)))
edges=read("edges");adjcounts=[0]*len(closures)
for e in edges:adjcounts[e["from"]]+=1
oldcompleted=set(json.loads(gzip.decompress((OLD/"completed.json.gz").read_bytes())))
assert all(e["from"] not in oldcompleted for e in edges[preservation["edges"]["original_length"]:])
cursors=read("augmented_cursors");aq=read("augmented_frontier")
assert {i for i,s in enumerate(states) if cursors[i]<adjcounts[s[0]]}==set(aq)
assert sum(cursors)==preservation["augmented_transitions"]["current_length"]
report={"status":"SAVED_DATA_INSPECTION_ONLY","utc":datetime.now(timezone.utc).isoformat(),
        "seconds":time.monotonic()-start,
        "original_checkpoint":"b05cdeee00774966774fa57450614d22b3be3a13",
        "source_augmented_states_sha256":sha(SRC/"augmented_states.json.gz"),
        "source_augmented_parents_sha256":sha(SRC/"augmented_parents.json.gz"),
        "source_closing_digits_sha256":sha(SRC/"closing_digits.json.gz"),
        "script_sha256":sha(Path(__file__)),"closing_nodes":rows,
        "pending_augmented_updates":len(read("augmented_frontier")),
        "saved_augmented_propagation_complete":False,"physical_graph_closed":False,
        "retained_array_prefixes":preservation,"physical_frontier_partition_exact":True,
        "augmented_pending_partition_exact":True,"completed_thirteen_nodes_received_no_new_edges":True,
        "new_physical_transitions":0,"new_augmented_states":0,"native_processes":0}
(ROOT/"continuation_saved_analysis.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
