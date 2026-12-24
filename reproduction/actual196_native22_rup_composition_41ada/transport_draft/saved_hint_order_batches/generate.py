from pathlib import Path
import json,hashlib
r=Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta')
b=r/'local_lean/P196/FoldedDFAMonitor/Native22Refutation/SavedHintOrder'
b.mkdir(parents=True,exist_ok=True)
rows=[]
for k,lo in enumerate(range(0,11649,128)):
 n=min(128,11649-lo)
 src=f'''import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderCore

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Saved learned indices [{lo},{lo+n}), without altering any original hint. -/
theorem range{k:03d}_checked : checkHintRange {lo} {n} = true := by
  decide +kernel

#print axioms range{k:03d}_checked
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
'''
 p=b/f'Part{k:03d}.lean'
 if p.exists() and p.read_text()!=src:raise RuntimeError('source drift')
 if not p.exists():p.write_text(src)
 rows.append({'index':k,'lo':lo,'count':n,'module':f'P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrder.Part{k:03d}','path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'group':f'saved_hint_order_part{k:03d}_verification','endpoint':f'Agent104.DFASafety.Native22Refutation.SavedHintOrder.range{k:03d}_checked'})
out={'schema':'p196-actual-saved-hint-order-batches-v1','inputs':{'trace_access_source':'687b4ed01479d69d3af9905f11353e99826a05acdff103c6b7ffdac1edd03de9','assembly_source':'29091ac8814fe8e72ad4b14b4f3dbf8a6efae90a9a7b936170f6b056166e8a20','range_soundness_source':'87a1215d725e4762d648c9bf1afd6b40679395d00354078ed9d30965c8362e48'},'range':[0,11649],'batch_size':128,'rows':rows,'literal_action_changes':0,'new_local_RUP_check':False,'status':'SOURCE_READY_WITH_FIRST_BATCH_COMPILED'}
p=r/'saved_hint_order_batches/manifest.json';p.parent.mkdir(exist_ok=True);p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'batches':len(rows),'total':sum(x['count']for x in rows),'manifest':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
