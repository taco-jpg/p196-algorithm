'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const p=path.join(__dirname,'STATE_V164_COMPLETE.json');
const b=fs.readFileSync(p);
if(b.length!==3450520||crypto.createHash('sha256').update(b).digest('hex')!=="6080a6a1ba77c86921b1632420c042dc3db6d62ba6361fd0e1510390e09dacf1")throw Error('V164 state binding mismatch');
const s=JSON.parse(b);
if(s.current_checkpoint_version!==164||s.P196_status!=='UNDECIDED'||s.latest_v164.third.acceptance.branch_closure_count_after!==51)throw Error('V164 state contract mismatch');
process.stdout.write(JSON.stringify({status:'PASS',version:164,bytes:b.length,P196:s.P196_status,third_admission:s.latest_v164.third.admission_commit,closed_originals:s.latest_v164.closed_originals_rule})+'\n');
