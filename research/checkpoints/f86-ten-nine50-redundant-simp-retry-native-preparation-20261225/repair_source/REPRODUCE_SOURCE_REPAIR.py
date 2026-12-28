from pathlib import Path
import json
root=Path(__file__).resolve().parent
old=(root/'reference/BeforeGenericSource.lean').read_text()
new=(root/'generic/ThreeTwelveTenSamePredecessorReturn.lean').read_text()
delta=json.loads((root/'SOURCE_DELTA.json').read_text())
assert len(delta['operations'])==1
op=delta['operations'][0]
assert old.count(op['before'])==1 and new.count(op['after'])==1
assert old.replace(op['before'],op['after'])==new
assert new.replace(op['after'],op['before'])==old
print(json.dumps({'forward_inverse':'PASS','source_edits':1,'native_executions':0}))
