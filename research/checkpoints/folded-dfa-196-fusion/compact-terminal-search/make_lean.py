"""Reuse the preceding arithmetic generator for independently checked aliases."""
import importlib.util
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
prior=HERE.parent/"precedence-refinement"
sys.path.insert(0,str(prior))
spec=importlib.util.spec_from_file_location("precedence_lean",prior/"make_lean.py")
previous=importlib.util.module_from_spec(spec)
spec.loader.exec_module(previous)


if __name__=="__main__":
    data=Path(sys.argv[1])
    print(previous.factor.HEADER.replace("FoldedDFAFactorObstruction","FoldedDFACompactObstruction"),end="")
    for n in (10,11):
        row=json.loads((data/f"prior-{n}.json").read_text())
        if row["status"]=="REFUTED":
            previous.emit_path(f"resume_{n}",row["proof"])
    for i,row in enumerate(previous.jsonl(data/"reset.log")):
        proof=previous.shortest([row])
        if proof:
            previous.emit_path(f"reset_{i}",proof)
    for name in ("reset-resume","reset-hinted"):
        for row in previous.jsonl(data/f"{name}.log"):
            if row["status"]=="REFUTED":
                previous.emit_path(f"{name.replace('-','_')}_{row['round']}",row["proof"])
    print("end FoldedDFACompactObstruction")
