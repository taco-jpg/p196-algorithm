from pathlib import Path
import json
root=Path(__file__).resolve().parent
old=(root/'reference/BeforeGenericSource.lean').read_text()
new=(root/'generic/ThreeTwelveTenSamePredecessorReturn.lean').read_text()
delta=json.loads((root/'SOURCE_DELTA.json').read_text())
work=old
for op in delta['operations']:
 assert work.count(op['before'])==1
 work=work.replace(op['before'],op['after'])
assert work==new
for op in reversed(delta['operations']):
 assert work.count(op['after'])==1
 work=work.replace(op['after'],op['before'])
assert work==old
print(json.dumps({'forward_inverse':'PASS','source_edits':2,'native_executions':0}))
