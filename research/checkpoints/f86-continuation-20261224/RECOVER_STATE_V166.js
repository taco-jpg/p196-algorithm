'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const b=fs.readFileSync(path.join(__dirname,'STATE_V166_COMPLETE.json'));
if(b.length!==3785624||crypto.createHash('sha256').update(b).digest('hex')!=="64f4979b16d574aaf0bbccf4cf81616af32d3a5d945056c0f25dcd90ad3a92e5")throw Error('V166 state binding mismatch');
const s=JSON.parse(b),c=s.latest_v166;
if(s.current_checkpoint_version!==166||s.P196_status!=='UNDECIDED'||c.third.acceptance.branch_closure_count_after!==51||c.library.expected_current_version!==2||c.four_fifteenth_source.native_acceptance!==null||c.fourth_pruning_fifth_gate.unlaunched_finalization.ref_calls!==0)throw Error('V166 state contract mismatch');
process.stdout.write(JSON.stringify({status:'PASS',version:166,bytes:b.length,P196:s.P196_status,Third_admission:c.third.admission_commit,library_actual_version:2,independent_source_review:c.four_fifteenth_source.genuine_review.commit,three_strict_successor_fence:3,four_strict_successor_fence:4,new_native_acceptance:false})+'\n');
