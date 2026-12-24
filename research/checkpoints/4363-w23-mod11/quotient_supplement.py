"""Separate whole-row quotient alternative; no solver or live injection.

Only the pinned Bits.add/equal/eqbits Boolean operations are used.
This file never alters the baseline supplement or the original query.
"""
from pathlib import Path
import argparse,json
from mod11_supplement import (
    StreamBits,load_original,odd_width_charges,sha256,INPUT_PINS,REUSE_PINS,
    PHASE_PIN,BASE_NV,BASE_CLAUSES)

HERE=Path(__file__).resolve().parent

def add10(b,left,right):
    assert len(left)<=10 and len(right)<=10
    result,carry=b.add(left,right,10)
    b.equal(carry,-1)
    return result

def sum10(b,words):
    # Balanced parenthesization of ordinary addition only.
    work=[list(word) for word in words]
    if not work:return b.const(0,10)
    while len(work)>1:
        work=[add10(b,work[i],work[i+1]) if i+1<len(work) else work[i]
              for i in range(0,len(work),2)]
    return work[0]+[-1]*(10-len(work[0]))

def eleven_times6(b,k):
    assert len(k)==6
    return sum10(b,[k,[-1]+k,[-1,-1,-1]+k])

def quotient_equation(b,even,odd,k,q):
    assert 0<=q<11
    left=add10(b,even,b.const(198,10))
    right=sum10(b,[odd,eleven_times6(b,k),b.const(q,10)])
    b.eqbits(left,right)
    return left,right

def row_quotient(b,row,q):
    assert len(row)==23
    even=sum10(b,row[::2])
    odd=sum10(b,row[1::2])
    k=[b.fresh() for _ in range(6)]
    quotient_equation(b,even,odd,k,q)
    return k

def emit_quotient(input_dir,output_dir):
    original,model,mapping=load_original(input_dir)
    charges=odd_width_charges()
    outdir=Path(output_dir).resolve()
    assert outdir!=original and original not in outdir.parents
    outdir.mkdir(parents=True,exist_ok=True)
    target=outdir/"phasecharge-quotient-extra.cnf"
    rows=[]
    with target.open("x+") as out:
        out.write(" "*127+"\n")
        b=StreamBits(lambda c:out.write(" ".join(map(str,c))+" 0\n"))
        b.nv=BASE_NV
        for t in range(240):
            start_nv,start_count=b.nv,b.count
            ids=model["X"][t]
            k=row_quotient(b,[mapping["bits"][v] for v in ids],charges[t])
            rows.append({"phase":t,"target":charges[t],"semantic_X_ids":ids,
                         "quotient_bits":k,"new_variables":b.nv-start_nv,
                         "clauses":b.count-start_count})
            b.cache.clear()
        header=f"p cnf {b.nv} {b.count}"
        assert len(header)<127
        out.seek(0);out.write(header+" "*(127-len(header))+"\n")
    for name,wanted in INPUT_PINS.items():
        assert sha256(original/name)==wanted,("original input changed",name)
    meta={
        "status":"QUOTIENT_ALTERNATIVE_PREPARED_NOT_ACTIVATED",
        "source_sha256":sha256(__file__),
        "baseline_helper_sha256":sha256(HERE/"mod11_supplement.py"),
        "original_inputs_sha256":INPUT_PINS,
        "original_inputs_unchanged":True,
        "reused_sources_sha256":REUSE_PINS,
        "existing_lean_basis":{"commit":"1102350db5ca16b0b680ef6a19a97270f796dd0c",
            "theorem":"W20ScalarT240.caps_phase_charge_table","source_sha256":PHASE_PIN},
        "quotient_lean_status":"PENDING_ROOT_FORMALIZATION",
        "equation":"E+198=O+11*k+q; E=sum X[t][even j], O=sum X[t][odd j]",
        "ranges":{"E":[0,216],"O":[0,198],"q":[0,10],"encoded_k":[0,63],
                  "possible_k_when_equal":[0,37],"left":[198,414],"right":[0,901]},
        "arithmetic_bits":10,"every_addition_retains_zero_overflow":True,
        "quotient_bits_per_row":6,"phase_count":240,"coefficient_width":23,
        "base_variables":BASE_NV,"base_clauses":BASE_CLAUSES,
        "new_variables":b.nv-BASE_NV,"auxiliary_interval":[BASE_NV+1,b.nv],
        "supplement_maximum_variable":b.nv,"supplement_clauses":b.count,
        "combined_clause_count_if_later_authorized":BASE_CLAUSES+b.count,
        "supplement_sha256":sha256(target),"supplement_bytes":target.stat().st_size,
        "mutually_exclusive_with_baseline_auxiliary_numbering":True,
        "rows":rows,
        "solver_invoked":False,"live_injection":False,
        "scope":"Candidate-generator preparation; no formal encoder proof, refutation, or cap witness."}
    (outdir/"quotient-preparation.json").write_text(json.dumps(meta,indent=2)+"\n")
    print(json.dumps({k:v for k,v in meta.items() if k!="rows"}),flush=True)
    return meta

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--input-dir",required=True)
    p.add_argument("--output-dir",required=True);a=p.parse_args()
    emit_quotient(a.input_dir,a.output_dir)
