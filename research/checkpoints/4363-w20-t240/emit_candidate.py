#!/usr/bin/env python3
"""Emit a concrete UNVERIFIED Lean certificate only from an actual SAT model.
No search, invented candidate, return hypothesis, or asserted theorem is supplied.
The emitted core_edges computation must pass the Lean kernel.
"""
import argparse,json,pathlib
HERE=pathlib.Path(__file__).resolve().parent
ROOT=HERE.parents[2]
SOURCE=ROOT/"calculation/renewal_synthesis_20261221/resume_certificate"
PROOF="namespace W20Scalar240Witness\nopen Agent120.Neutral LatticeBand P8UniversalPump\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n__ROWS__\n\ndef ph (t : Nat) : Fin 8 := ⟨t%8, Nat.mod_lt _ (by decide)⟩\ndef movingCut (t : Nat) : Nat := (t+3)/4\ndef repeats (t : Nat) : Nat := 240+movingCut t/20\ndef scalarValue (t : Nat) : Nat := ([8,16,14,10,2,4] : List Nat).getD (t%6) 0\ndef stock (t : Nat) : Nat := ([2,1,1,2] : List Nat).getD (t%4) 0\ndef smallCore (t : Nat) : List Nat :=\n  let A := (tile (ph t)).take (movingCut t%20) ++ rows.getD (t%240) []\n  A ++ List.replicate (stock t) (scalarValue t) ++ A.reverse\ndef centre : List Nat := smallCore 0\n\ntheorem core_bounds : ∀ t : Fin 241, ∀ x ∈ smallCore t.val, x≤18 := by\n  decide +kernel\n\ntheorem core_edges : ∀ t : Fin 240,\n    nextCore (ph t.val) (smallCore t.val) =\n      rp (tile (ph (t.val+1))) (1+(repeats (t.val+1)-repeats t.val)) ++\n      smallCore (t.val+1) ++\n      rp (tile (ph (t.val+1))).reverse (1+(repeats (t.val+1)-repeats t.val)) := by\n  decide +kernel\n\ntheorem physical_edge (t : Fin 240) :\n    wordStep (template (ph t.val) (repeats t.val) (smallCore t.val)) =\n      template (ph (t.val+1)) (repeats (t.val+1)) (smallCore (t.val+1)) := by\n  have hpos : 0<repeats t.val := by unfold repeats; omega\n  have hmono : repeats t.val≤repeats (t.val+1) := by\n    unfold repeats movingCut\n    omega\n  have hphase : nextPhase (ph t.val)=ph (t.val+1) := by\n    apply Fin.ext\n    change (t.val%8+1)%8=(t.val+1)%8\n    omega\n  have hb := core_bounds ⟨t.val,by omega⟩\n  have he := actual_pair_step (ph t.val) (repeats t.val-1) (smallCore t.val) hb\n  have hprev : repeats t.val-1+1=repeats t.val := by omega\n  change wordStep (template (ph t.val) (repeats t.val-1+1) (smallCore t.val)) = _ at he\n  rw [hprev,hphase,core_edges t,←template_add_core] at he\n  have hsize : repeats t.val-1+(1+(repeats (t.val+1)-repeats t.val)) =\n      repeats (t.val+1) := by omega\n  simpa only [hsize] using he\n\ntheorem finite_trace : ∀ n : Nat, n≤240 →\n    wordIter n (template 0 240 centre) =\n      template (ph n) (repeats n) (smallCore n) := by\n  intro n\n  induction n with\n  | zero => intro _; rfl\n  | succ n ih =>\n    intro hn\n    rw [wordIter,ih (by omega)]\n    exact physical_edge ⟨n,by omega⟩\n\ntheorem raw_return :\n    wordIter 240 (template 0 240 centre)=template 0 243 centre := by\n  exact finite_trace 240 (by decide)\n\ntheorem decimal_lychrel :\n    0<val 10 (template 0 240 centre) ∧ Lychrel 10 (val 10 (template 0 240 centre)) := by\n  exact t240_return_suffices centre (core_bounds ⟨0,by decide⟩) raw_return\n\nend W20Scalar240Witness\n#print axioms W20Scalar240Witness.core_edges\n#print axioms W20Scalar240Witness.raw_return\n#print axioms W20Scalar240Witness.decimal_lychrel\n"

def word_step(P):
    carry=0;ds=[]
    for x in P:
        y=x+carry;ds.append(y%10);carry=y//10
    if carry:ds.append(carry)
    while ds and ds[-1]==0:ds.pop()
    return [a+b for a,b in zip(ds,reversed(ds))]

def main():
    ap=argparse.ArgumentParser();ap.add_argument("model");ap.add_argument("--out",required=True)
    a=ap.parse_args();model=json.loads(pathlib.Path(a.model).read_text())
    if model.get("status")!="SAT" or model.get("control"):
        raise SystemExit("Actual non-control SAT model required; no witness emitted.")
    if model.get("period")!=240 or model.get("right_word")!=[8] or model.get("mask")!=[1,0,0,0]:
        raise SystemExit("This consumer requires the exact scalar8 T240/mask1000 model.")
    rows=model["junction"];width=model["width"]
    assert len(rows)==240 and all(len(r)==width and all(0<=x<=18 for x in r) for r in rows)
    fixture=json.loads((SOURCE/"w20_scalar_fixture.json").read_text())
    B,W=fixture["exterior"],fixture["left_rows"]
    def core(t):
        A=W[t%8][:((t+3)//4)%20]+rows[t%240]
        return A+[[8,16,14,10,2,4][t%6]]*[2,1,1,2][t%4]+A[::-1]
    def repeats(t):return 240+((t+3)//4)//20
    for t in range(240):
        nt=(t+1)%8
        P=B[t%8]+W[t%8]+core(t)+W[t%8][::-1]+B[t%8][::-1]
        Q=word_step(P)
        assert Q[:len(B[nt])]==B[nt] and Q[-len(B[nt]):]==B[nt][::-1],t
        actual=Q[len(B[nt]):-len(B[nt])]
        k=1+repeats(t+1)-repeats(t)
        assert actual==W[nt]*k+core(t+1)+W[nt][::-1]*k,("core edge",t)
    out=pathlib.Path(a.out);out.mkdir(parents=True,exist_ok=True)
    data="def rows : List (List Nat) := [\n"+",\n".join("  ["+",".join(map(str,r))+"]" for r in rows)+"\n]\n"
    (out/"Witness.lean").write_text("import P196.P8UniversalPump.Main\n"+PROOF.replace("__ROWS__",data))
    (out/"candidate-check.json").write_text(json.dumps(dict(status="UNVERIFIED_LEAN_SOURCE",
        short_physical_edges_checked=240,width=width,period=240,model=str(a.model),
        all_time_endpoint="P8UniversalPump.t240_return_suffices",
        required_kernel_endpoints=["W20Scalar240Witness.core_edges",
            "W20Scalar240Witness.raw_return","W20Scalar240Witness.decimal_lychrel"]),indent=2)+"\n")
    print(out/"Witness.lean")

if __name__=="__main__":main()
