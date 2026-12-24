#!/usr/bin/env python3
"""Extract four saved width-five walks. No predecessor enumeration is run."""
import argparse
import gzip
import json
import runpy
from pathlib import Path

def read_json(path):
    raw=path.read_bytes()
    return json.loads(gzip.decompress(raw) if path.suffix==".gz" else raw)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root-data",type=Path,required=True)
    p.add_argument("--sibling-data",type=Path,required=True)
    p.add_argument("--forward-helper",type=Path,
        default=Path(__file__).with_name("extract_shared_four_cycle.py"))
    p.add_argument("--output",type=Path,
        default=Path(__file__).with_name("shared_five_cycle_witness.json"))
    args=p.parse_args()
    helper=runpy.run_path(str(args.forward_helper))
    forward,pack=helper["forward"],helper["pack"]
    roots=read_json(args.root_data)["probes"][:2]
    siblings=read_json(args.sibling_data)["probes"]
    cycle=roots[0]["cycle"]
    assert cycle==roots[1]["cycle"] and len(cycle)==49
    other=siblings[0]["cycle"]
    assert other==siblings[1]["cycle"] and len(other)==49
    z=cycle[0];offset=other.index(z)
    assert other[offset:-1]+other[:offset+1]==cycle
    entries=[v["entry_stack"][:v["entry_stack"].index(z)+1] for v in roots]
    for v in siblings:
        entry=v["entry_stack"][:v["entry_stack"].index(other[0])+1]+other[1:offset+1]
        assert entry[-1]==z
        entries.append(entry)
    assert [len(v)-1 for v in entries]==[121,121,144,144]
    cutA=max((i for i,(u,v) in enumerate(zip(entries[0],entries[1])) if u!=v),default=-1)+1
    cutB=max((i for i,(u,v) in enumerate(zip(entries[2],entries[3])) if u!=v),default=-1)+1
    assert entries[0][cutA:]==entries[1][cutA:] and entries[2][cutB:]==entries[3][cutB:]
    parts={"lead0":entries[0][:cutA+1],"lead1":entries[1][:cutA+1],"tailA":entries[0][cutA:],
           "lead2":entries[2][:cutB+1],"lead3":entries[3][:cutB+1],"tailB":entries[2][cutB:],"cycle":cycle}
    result={"status":"fixed-walk data; Lean pending","targets":[v[0] for v in entries],
            "cycle_root":z,"entry_lengths":[121,121,144,144],"cycle_length":48,"parts":{}}
    for name,words in parts.items():
        pairs=[]
        for target,source in zip(words,words[1:]):
            assert len(target)==len(source)==5 and source[0]>0 and all(0<=x<19 for x in source)
            ports=[h for h in (0,1) if forward(source,h)==target]
            assert ports,(target,source)
            pairs.append([source,ports[0]])
        result["parts"][name]={"words":words,"pairs":pairs,"packed":list(map(pack,pairs))}
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"entry_lengths":result["entry_lengths"],"cycle_root":z,
        "cycle_length":48,"fixed_segment_edges":sum(len(v["pairs"]) for v in result["parts"].values())}))

if __name__=="__main__":
    main()
