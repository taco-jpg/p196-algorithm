#!/usr/bin/env python3
"""Enumerate all head-defect profiles in the necessary two-column relation."""
import json
from pathlib import Path
from outer_pair_projection import pair_edges
from head_projection import result,ports
ROOT=Path(__file__).resolve().parent

def profiles():
    domains=result()["domains"]
    layers=[pair_edges(t,0,domains) for t in range(80)]
    all_masks=set()
    by_second_start={}
    for x in domains[0]:
        for y in range(19):
            start=19*x+y
            cur={(start,0)}
            for t in range(240):
                nxt=set()
                for source,mask in cur:
                    for edge in layers[t%80].get(source,[]):
                        target=edge["target"]
                        phase=(t+1)%240
                        bit=0
                        if target//19 != ports(phase)["bulk"]:
                            if phase%80 in (25,26,27):
                                bit=1<<(phase//80*2)
                            elif phase%80==45:
                                bit=1<<(phase//80*2+1)
                            else:
                                raise AssertionError(phase)
                        nxt.add((target,mask|bit))
                cur=nxt
            masks={mask for target,mask in cur if target==start}
            if masks:
                by_second_start[y]=sorted(masks)
            all_masks|=masks
    return dict(status="COMPUTED_NOT_LEAN_VERIFIED",horizon=240,
                scope="Necessary coherent two-column projection for width>=3; not capsB.",
                bit_order=["lap0 phase25..27","lap0 phase45","lap1 phase25..27",
                           "lap1 phase45","lap2 phase25..27","lap2 phase45"],
                profiles=len(all_masks),masks=sorted(all_masks),
                by_second_start=by_second_start)

if __name__=="__main__":
    r=profiles()
    assert r["masks"]==[0,2,8,10,32,34,40,42]
    (ROOT/"outer_pair_profiles.json").write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(r))
