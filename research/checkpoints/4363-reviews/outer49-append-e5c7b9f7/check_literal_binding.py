"""Independent literal binding only; no emitter import, solver, or Boolean census."""
import argparse, hashlib, json
from pathlib import Path
def digest(raw):
    return hashlib.sha256(raw).hexdigest()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--inputs", required=True)
    ap.add_argument("--packet", required=True)
    args=ap.parse_args()
    root=Path(args.inputs)
    expected=json.loads(Path(args.packet).read_bytes())
    raws={name:(root/name).read_bytes() for name in expected["input_pins"]}
    for name,pin in expected["input_pins"].items():
        assert digest(raws[name])==pin,(name,"source pin")
    model=json.loads(raws["cdcl-model.json"])
    mapping=json.loads(raws["sat-mapping.json"])
    assert len(model["X"])==240 and all(len(row)==23 for row in model["X"])
    assert len(model["dom"])==len(mapping["bits"])==28096
    clauses=[]; all_ids=[]; observations=[]
    for record in expected["bindings"]:
        t=record["phase"]
        assert t in [49,129,209]
        ids=model["X"][t][:3]
        values=[10,6,2]
        assert ids==record["ids"]
        assert [model["names"][v] for v in ids]==record["names"]
        assert [model["dom"][v] for v in ids]==record["original_masks"]
        assert [[v,x] for v,x in zip(ids,values)]==record["prefix"]
        vectors=[mapping["bits"][v] for v in ids]
        assert vectors==record["bit_vectors"]
        assert all(abs(lit)==1 for lit in vectors[0])
        assert sum((1<<i) for i,lit in enumerate(vectors[0]) if lit==1)==10
        raw=[]
        for v,value,vector in zip(ids,values,vectors):
            assert model["dom"][v] & (1<<value)
            assert value < (1<<len(vector))
            for i,lit in enumerate(vector):
                assert 1<=abs(lit)<=306606
                raw.append(-lit if (value>>i)&1 else lit)
        assert raw==record["raw_blocker"]
        assert 1 not in raw
        norm=[]
        for lit in raw:
            if lit==-1:
                continue
            assert -lit not in norm
            if lit not in norm:
                norm.append(lit)
        assert norm==record["normalized_clause"]
        assert len(norm)==8 and all(2<=abs(lit)<=306606 for lit in norm)
        clauses.append(norm);all_ids.extend(ids)
        observations.append({"phase":t,"actual_ids":ids,"literal_clause":norm,
            "fixed_head":10,"domain_guards":3,"constant_false_literals_removed":4})
    assert [r["phase"] for r in expected["bindings"]]==[49,129,209]
    assert len(set(all_ids))==9
    body="".join(" ".join(str(x) for x in c)+" 0\n" for c in clauses)
    payload="c INACTIVE; original Outer49 necessary prefix exclusions only\np cnf 306606 3\n"+body
    assert payload==expected["payload"]
    assert len(payload.encode())==expected["payload_bytes"]==228
    assert digest(payload.encode())==expected["payload_sha256"]
    assert digest(body.encode())==expected["body_sha256"]
    for name,pin in expected["input_pins"].items():
        assert digest((root/name).read_bytes())==pin
    print(json.dumps({"status":"INDEPENDENT_LITERAL_BINDING_PASS",
        "packet_source":expected["source_commit"],"input_hashes":expected["input_pins"],
        "payload_sha256":digest(payload.encode()),"payload_bytes":228,
        "clauses":3,"new_variables":0,"bindings":observations,
        "original_inputs_unchanged":True,"owner_emitter_imported":False,
        "helpers_executed":False,"boolean_control_rerun":False,
        "solver_calls":0,"propagation_calls":0,"compiler_runs":0,
        "scope":"Necessary-clause literal binding only; packet remains inactive."},
        indent=2,sort_keys=True))
if __name__=="__main__":
    main()

