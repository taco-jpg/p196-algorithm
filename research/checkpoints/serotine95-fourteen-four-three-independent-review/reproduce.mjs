import fs from 'node:fs';
import vm from 'node:vm';
const dir=new URL('./',import.meta.url);
const read=n=>fs.readFileSync(new URL(n,dir),'utf8');
const ctx={};vm.createContext(ctx);
vm.runInContext(read('evidence_utilities.js')+'\n'+read('review_source_api.js'),ctx);
const result=ctx.reviewFourteenFourThree(JSON.parse(read('REVIEW_INPUTS.json')),ctx.makeEvidenceUtilities(),ctx.defsGitBlob);
if(JSON.stringify(result,null,2)+'\n'!==read('COMBINED_REVIEW.json'))throw Error('EXACT_REPORT_REPRODUCTION_MISMATCH');
process.stdout.write(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed})+'\n');
