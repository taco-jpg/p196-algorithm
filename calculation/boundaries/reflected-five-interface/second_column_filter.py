"""Add exact U5 second-column domain units only after the Lean proof gate."""
import hashlib
import json
from pathlib import Path

DATA_FILE=Path(__file__).with_name('u5_f2_dp.json')
EXPECTED_DATA_SHA256='81301d9cfd3d927d3bd5db6b16eb3d36fc42900087924300d9278dcd4c905fdd'
PROOF_MODULE='P196.Periodic.Bulk.ConditionalInterface124.SecondColumn'
PROOF_ENDPOINT='U5SecondColumn.second_column_domains'

def validated_data(X,target):
    raw=DATA_FILE.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==EXPECTED_DATA_SHA256,'F2 data differs from the certified table.'
    data=json.loads(raw)
    assert target['period']==len(X)==data['period']==124
    assert list(map(int,target['clock']))==data['clock']
    assert all(len(row)>=2 and len(row[1])==19 for row in X)
    assert len(data['domain_values'])==len(data['domains'])==124
    for values,mask in zip(data['domain_values'],data['domains']):
        assert values and len(values)==len(set(values)) and all(0<=x<=18 for x in values)
        assert mask==sum(1<<x for x in values)
    return data

def add_filter(E,X,L,H,target,selector):
    data=validated_data(X,target)
    before_vars,before_clauses=E.nv,E.nc;excluded=0
    for t,allowed in enumerate(data['domain_values']):
        for value,literal in enumerate(X[t][1]):
            if value not in allowed:E.add([-literal]);excluded+=1
    assert excluded==1992 and E.nv==before_vars
    return dict(component='second_column_domains',column=1,period=124,
                excluded_values=excluded,variables_added=0,clauses_added=E.nc-before_clauses,
                data_sha256=EXPECTED_DATA_SHA256,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                proof_module=PROOF_MODULE,proof_endpoint=PROOF_ENDPOINT,
                proof_gate='Install only after official verification of the two-ColumnStep domain theorem.',
                scope='Necessary domain units only; no bulk target or infinite orbit asserted.')
