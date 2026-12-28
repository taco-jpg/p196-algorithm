"""Store complete model data and native reports in a lossless stream."""
import argparse
import json
import lzma
from pathlib import Path


def pack(trial,path):
    files = sorted((trial/"models").glob("*.json"))
    with lzma.open(path,"wt",preset=3) as stream:
        for i,file in enumerate(files):
            assert file.stem==f"{i:03}"
            model = file.read_text()
            report = file.with_suffix(".quotient")
            witness = None if json.loads(model).get("skip") else report.read_text()
            stream.write(json.dumps([model,witness],separators=(",",":"))+"\n")


def unpack(source,trial):
    trial.mkdir(parents=True,exist_ok=True)
    model_dir=trial/"models"
    model_dir.mkdir(exist_ok=True)
    for f in sorted(source.glob("*.json")):
        (trial/f.name).write_bytes(f.read_bytes())
    with lzma.open(source/"models.jsonl.xz","rt") as stream:
        for i,line in enumerate(stream):
            model,witness = json.loads(line)
            (model_dir/f"{i:03}.json").write_text(model)
            if witness is not None:
                (model_dir/f"{i:03}.quotient").write_text(witness)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("pack","unpack"))
    parser.add_argument("source",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    (pack if args.mode=="pack" else unpack)(args.source,args.output)
