"""Validate the two encodings on the existing binary expanding family.

Source: p196-algorithm/reports/REPORT_202.md, Section 5, P_1 phase at k=m+2.
This deliberately reproduces a known positive control, not a new result.
"""
import json
from pathlib import Path
import fixed_clock
import free_clock

pins = {'A':'11', 'U':'0', 'B':'10'}
results=[]
for name,fn,arg in [
    ('fixed',fixed_clock.synth,[1,0,1,0]),
    ('free',free_clock.synth,4),
]:
    result=fn(2,2,1,arg,[1,2],30000,base=2,pins=pins)
    assert result['status']=='sat',result
    # Separate ordinary integer computation checks every returned transition.
    for orbit in result['orbits']:
        ns=orbit['numbers']
        for source,target in zip(ns,ns[1:]):
            assert int(source,2)+int(source[::-1],2)==int(target,2)
        assert all(s!=s[::-1] for s in ns)
    result['engine']=name
    result['known_template']='x_m=11 0^m 10; N_m=x_m || complement(x_m); four steps to m+1'
    results.append(result)
print(json.dumps(results,indent=2))
