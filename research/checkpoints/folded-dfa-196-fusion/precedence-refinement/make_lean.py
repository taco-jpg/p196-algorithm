"""Generate representatives' arithmetic endpoints from the exact table refutations."""
import importlib.util
import json
from pathlib import Path
import sys

from search import FACTOR, jsonl, path_proofs
from suffix_search import ordinary, step

spec=importlib.util.spec_from_file_location("factor_lean",FACTOR/"make_lean.py")
factor=importlib.util.module_from_spec(spec)
spec.loader.exec_module(factor)


def emit_path(name, proof):
    index,offset,*path=proof.split()
    values=[ordinary(w) for w in path]
    rows=[dict(ordinary=str(n),successor=str(step(n))) for n in values]
    steps=int(offset)+1
    end=values[-1]
    for _ in range(steps):
        end=step(end)
    assert str(end)==str(end)[::-1]
    factor.emit(name,dict(index=int(index),steps=steps),dict(rows=rows,palindrome=str(end)))


def shortest(rows):
    paths=[p for row in rows for p in path_proofs(row)]
    return min(paths,key=lambda p:(len(p.split())+int(p.split()[1]),p),default=None)


if __name__=="__main__":
    root=Path(sys.argv[1])
    print(factor.HEADER.replace("FoldedDFAFactorObstruction","FoldedDFAPrecedenceObstruction"),end="")
    for name,trace in (("depth_five","precedence5"),("depth_six","precedence6"),
                       ("bounded_length","precedence6-length"),("seed_guard_six","precedence6-cover"),
                       ("seed_guard_seven","precedence6-cover7")):
        proof=shortest(jsonl(root/f"{trace}.log"))
        if proof:
            emit_path(name,proof)
    resume=json.loads((root/"resume10.json").read_text())
    if resume["status"]=="REFUTED":
        emit_path("higher_product_cap",resume["proof"])
    print("end FoldedDFAPrecedenceObstruction")
