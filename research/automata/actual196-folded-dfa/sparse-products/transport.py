"""Store split choices and counterexamples. The choices recover the full table."""
import argparse
import json
import lzma
from pathlib import Path

from filter_refinement import encode, transition_digest


def pack(source,dest):
    dest.mkdir(exist_ok=True,parents=True)
    for name in ("config.json","fibers.json"):
        (dest/name).write_bytes((source/name).read_bytes())
    with lzma.open(dest/"models.jsonl.xz","wt",preset=3) as f:
        for i,path in enumerate(sorted((source/"models").glob("*.json"))):
            assert path.stem==f"{i:03}"
            m=json.loads(path.read_text())
            table=m.pop("transition")
            m.update(states=len(table),transition_sha256=transition_digest(table))
            report=None if m.get("skip") else path.with_suffix(".quotient").read_text()
            f.write(encode([m,report]))


def unpack(source,dest):
    d=dest/"models"
    d.mkdir(parents=True,exist_ok=True)
    for name in ("config.json","fibers.json"):
        (dest/name).write_bytes((source/name).read_bytes())
    with lzma.open(source/"models.jsonl.xz","rt") as f:
        for i,line in enumerate(f):
            model,report=json.loads(line)
            p=d/f"{i:03}"
            p.with_suffix(".json").write_text(encode(model))
            if report is not None:
                p.with_suffix(".quotient").write_text(report)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("pack","unpack"))
    parser.add_argument("source",type=Path)
    parser.add_argument("dest",type=Path)
    args=parser.parse_args()
    (pack if args.mode=="pack" else unpack)(args.source,args.dest)
