"""Generate the arithmetic contradiction endpoints for the three recorded chains."""
import argparse
import importlib.util
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
earlier=HERE.parent/"factor-refinement"
sys.path.insert(0,str(earlier))
spec=importlib.util.spec_from_file_location("factor_lean",earlier/"make_lean.py")
factor=importlib.util.module_from_spec(spec)
spec.loader.exec_module(factor)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("results",type=Path)
    a=p.parse_args()
    print(factor.HEADER.replace("FoldedDFAFactorObstruction","FoldedDFAEulerObstruction"),end="")
    for phase,report,evidence in (("two","dive-phase-6.json","witness-phase.json"),
        ("three","dive-phase3pair-6.json","witness-phase3.json"),
        ("four","dive-phase4pair-6.json","witness-phase4.json")):
        factor.emit(f"phase_{phase}",json.loads((a.results/report).read_text()),
                    json.loads((a.results/evidence).read_text()))
    print("end FoldedDFAEulerObstruction")
