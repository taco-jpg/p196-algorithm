from pathlib import Path
import json,hashlib,zipfile,base64
p=Path('/workspace/scratch/ee28969dc423/research/third_coefficient_constraint')
readme='''# Third-coefficient consequence of the same-row erasure

Status: complete Lean draft; all three new endpoints are UNCOMPILED.

This responds to E8's issue481 comment8046663323. Ownership reply8046885717 keeps this consumer separate from E8's D2–7 production route.

For a depth3 PeriodicPrefixWalk, erase the SAME source rows using the already accepted periodic_prefix_erasure. Apply the pending inlet-mismatch consumer to that depth2 walk. It returns t:Fin23 at the exact original index q=304*j+t.val. Put c=(P q).getLast?.getD0, beta=b q, e=(rightFrameAt q).highIn. The erased inlet is exactly (c+beta)/10, not an independently chosen carry.

The proposed conclusion retains (c+beta)/10 != e. If e=0, it gives10<=c+beta and9<=c; c=9 then forces beta=1. If e=1, it gives c+beta<10 and c<=9; c=9 then forces beta=0. The proof uses the existing bit bounds on beta, the erased inlet, and e. Both branches are explicit in InletConstraint.

The second endpoint applies the SAME physical returning_prefix_walk at depth3, retaining the actual prefix take3 and actual reverse-tail carry after drop3. The third endpoint uses j<k to remove only the actual period modulus. Full304*k closure remains a hypothesis. The witnessed phases remain0..22 within each original lap.

The three imported-type audits expand InletConstraint into its full quotient/threshold/boundary disjunction. They do not merely check the exported predicate name.

The width2 path exclusion is genuinely accepted at41e3e67f, sourcea364/objectd14f/fullreceiptcad0342a. The erasure import's exact sourcecb06/objectb2ff/originalreceiptd908 were recovered from the existing original17787307302 artifact, with matching hashes. No existing theorem, graph query, or witness calculation was rerun. The immediate ForcedPrefixInletMismatch prerequisite is still UNCOMPILED at this checkpoint.

No new mathematical credit or global P196 conclusion is asserted. Required work is the independent source/type review, actual acceptance of the forced3 dependency, and the new compile/SAME-object replay/expanded-type audit.
'''
(p/'README.md').write_text(readme)
pair=p/'accepted_erasure_pair.zip'
with zipfile.ZipFile(pair,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for q in sorted((p/'dependencies').iterdir()):
  info=zipfile.ZipInfo(q.name,date_time=(2026,12,24,0,0,0));info.external_attr=0o100644<<16;info.compress_type=zipfile.ZIP_DEFLATED
  z.writestr(info,q.read_bytes())
c=json.loads((p/'checkpoint.json').read_text());c['erasure_carrier']={'filename':pair.name,'bytes':pair.stat().st_size,'sha256':hashlib.sha256(pair.read_bytes()).hexdigest(),'members':3}
(p/'checkpoint.json').write_text(json.dumps(c,indent=2,sort_keys=True)+'\n')
texts=[q for q in p.rglob('*') if q.is_file() and q.suffix not in ['.olean','.zip'] and '__pycache__' not in str(q)]
files=[{'path':str(q.relative_to(p)),'content':q.read_text()} for q in sorted(texts)]
print(json.dumps({'files':files,'binary':{'path':pair.name,'content_base64':base64.b64encode(pair.read_bytes()).decode(),'sha256':hashlib.sha256(pair.read_bytes()).hexdigest(),'bytes':pair.stat().st_size}}))
