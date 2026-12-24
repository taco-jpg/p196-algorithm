"""Inspect only saved augmented paths at saved closing nodes; zero graph expansion."""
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
report={"status":"SAVED_DATA_INSPECTION_ONLY","utc":datetime.now(timezone.utc).isoformat(),
        "seconds":time.monotonic()-start,
        "original_checkpoint":"7368b55f32a1cf4f734e42b75fdb797f753ff62d",
        "source_augmented_states_sha256":sha(SRC/"augmented_states.json.gz"),
        "source_augmented_parents_sha256":sha(SRC/"augmented_parents.json.gz"),
        "source_closing_digits_sha256":sha(SRC/"closing_digits.json.gz"),
        "script_sha256":sha(Path(__file__)),"closing_nodes":rows,
        "pending_augmented_updates":len(read("augmented_frontier")),
        "saved_augmented_propagation_complete":False,"physical_graph_closed":False,
        "new_physical_transitions":0,"new_augmented_states":0,"native_processes":0}
(ROOT/"saved_closing_profiles.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))


