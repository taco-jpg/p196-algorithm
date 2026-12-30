return function reproduce(H,evidenceRaw,externalByRole){
"use strict";
const p=JSON.parse(evidenceRaw);
function equal(a,b){return a&&b&&a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;}
const support=new Map(p.support_records.map(r=>[r.role,r]));
const records=p.input_records.map(r=>{const raw=typeof r.raw==="string"?r.raw:externalByRole[r.role];if(typeof raw!=="string"||!equal(H.pin(raw),r.identity))throw Error("REQUIRED_WHOLE_RECORD:"+r.role);return{role:r.role,raw,identity:r.identity};});
const c=support.get("independent-checker");if(!c||!equal(H.pin(c.raw),c.identity))throw Error("CHECKER_IDENTITY");
const result=new Function(c.raw)()(H,{...p.input_metadata,records});
const expected=support.get("complete-check-result");if(!expected||!equal(H.pin(expected.raw),expected.identity))throw Error("EXPECTED_RESULT_IDENTITY");
const raw=JSON.stringify(result,null,2)+"\n";if(raw!==expected.raw||result.status!=="PASS"||result.count!==867)throw Error("COMPLETE_RESULT_MISMATCH");
return result;
};