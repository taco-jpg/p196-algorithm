'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const b=fs.readFileSync(path.join(__dirname,'STATE_V165_COMPLETE.json'));
if(b.length!==3613076||crypto.createHash('sha256').update(b).digest('hex')!=="0e58849d0f027251278fee442c6ca46965131b0ceea924846e4749fd588677a7")throw Error('V165 state binding mismatch');
const s=JSON.parse(b),c=s.latest_v165;
if(s.current_checkpoint_version!==165||s.P196_status!=='UNDECIDED'||c.third.acceptance.branch_closure_count_after!==51||c.library.expected_current_version!==2||c.four_fifteenth_source.native_acceptance!==null)throw Error('V165 state contract mismatch');
process.stdout.write(JSON.stringify({status:'PASS',version:165,bytes:b.length,P196:s.P196_status,Third_admission:c.third.admission_commit,library_actual_version:2,native_candidates:[c.fourth_pruning_fifth_gate.handoff.candidate.commit,c.four_repair.gate.candidate_commit],source_candidate:c.four_fifteenth_source.candidate.commit})+'\n');
