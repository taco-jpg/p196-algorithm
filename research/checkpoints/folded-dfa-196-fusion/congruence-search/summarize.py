"""Check the search-wide distinct table and arithmetic path counts."""
import json
from collections import Counter
from pathlib import Path
import sys

from search import HERE, actual, canonical, fold, ordinary, prior, rows, run, step, verify_path


def check_all(work):
    old,_ = prior(HERE.parent,work)
    seen = set()
    states = Counter()
    steps = Counter()
    products = []
    for trial in ("49","50","51","hard","deep","deep-full"):
        for file in sorted((work/f"trial-{trial}/models").glob("*.json")):
            model=json.loads(file.read_text())
            if model.get("skip"):
                continue
            table=model["transition"]
            key=canonical(table)[0]
            assert key not in old and key not in seen
            seen.add(key)
            states[len(table)] += 1
            report=file.with_suffix(".quotient").read_text()
            header=report.splitlines()[0].split()
            assert header[0::2]==["product","arcs","blocked","complete"] and header[-1]=="1"
            products.append(int(header[1]))
            for t,path in rows(report):
                verify_path(table,actual,t,path,(fold,ordinary,run,step))
                steps[len(path)-1]+=1
    return {"tables":len(seen),"states":dict(states),"path_records":sum(steps.values()),
            "successor_edges":dict(steps),"largest_product":max(products)}


if __name__=="__main__":
    print(json.dumps(check_all(Path(sys.argv[1])),indent=2,sort_keys=True))
