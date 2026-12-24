"""Read-only audit of the emitted supplementary literal/ID stream."""
from pathlib import Path
import json,hashlib
HERE=Path(__file__).resolve().parent
root=Path("/tmp/4363-t240-producer/research/checkpoints/4363-w20-t240")
model=json.loads((root/"cdcl-model.json").read_text())
mapping=json.loads((root/"sat-mapping.json").read_text())
meta=json.loads((HERE/"quotient-prepared/quotient-preparation.json").read_text())
cnf=HERE/"quotient-prepared/phasecharge-quotient-extra.cnf"
allowed={1}|{abs(bit) for row in model["X"] for v in row for bit in mapping["bits"][v]}
seen_old=set();seen_new=set();clauses=empty=0;maximum=0
with cnf.open() as f:
    head=f.readline().split()
    assert head==["p","cnf",str(meta["supplement_maximum_variable"]),str(meta["supplement_clauses"])]
    for line in f:
        values=list(map(int,line.split()))
        assert values and values[-1]==0 and 0 not in values[:-1]
        clause=values[:-1];clauses+=1;empty+=not clause
        for lit in clause:
            v=abs(lit);maximum=max(maximum,v)
            if v<=meta["base_variables"]:
                assert v in allowed,("non-X original variable",v)
                seen_old.add(v)
            else:seen_new.add(v)
assert clauses==meta["supplement_clauses"] and maximum==meta["supplement_maximum_variable"]
assert seen_new==set(range(meta["base_variables"]+1,maximum+1))
assert clauses==1+sum(row["clauses"] for row in meta["rows"])
assert len(meta["rows"])==240
for t,row in enumerate(meta["rows"]):
    assert row["phase"]==t and row["semantic_X_ids"]==model["X"][t]
quotient_ids=[v for row in meta["rows"] for v in row["quotient_bits"]]
assert all(len(row["quotient_bits"])==6 for row in meta["rows"])
assert len(quotient_ids)==len(set(quotient_ids))==1440
assert set(quotient_ids)<=seen_new
assert meta["arithmetic_bits"]==10 and meta["every_addition_retains_zero_overflow"]
receipt={
    "independent_quotient_bit_vectors":240,
    "distinct_quotient_variables":len(quotient_ids),
    "status":"PASS_QUOTIENT_LITERAL_AND_ID_STREAM_AUDIT",
    "clauses":clauses,"empty_clauses":empty,"maximum_variable":maximum,
    "new_variable_count":len(seen_new),"new_variable_interval":[meta["base_variables"]+1,maximum],
    "referenced_original_variable_count":len(seen_old),
    "every_original_reference_is_an_actual_X_bit_or_constant1":True,
    "all240_phase_and_semantic_ID_rows_match":True,
    "supplement_sha256":hashlib.sha256(cnf.read_bytes()).hexdigest(),
    "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "solver_invoked":False,"propagation_invoked":False,
    "scope":"Literal accounting only; not a formal encoder correctness proof or a refutation."}
assert receipt["supplement_sha256"]==meta["supplement_sha256"]
(HERE/"quotient-stream-audit.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
