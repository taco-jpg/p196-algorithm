return function(H,sourceRaw,X){
const S=JSON.parse(sourceRaw),checks=[],R={},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
function require(id,value){checks.push({id,pass:!!value});if(!value)throw Error(id);}
for(const r of S.records){require("unique/"+r.role,!(r.role in R));R[r.role]=r.delivery==="inline"?r.complete_utf8:X[r.role];require("whole/"+r.role,typeof R[r.role]==="string"&&same(H.pin(R[r.role]),r.identity));}
const selection=JSON.parse(R["current/selection"]),F=selection.fixed,P=JSON.parse(R["prior/SOURCE"]),prior=Object.fromEntries(P.records.map(r=>[r.role,r.complete_utf8])),C=JSON.parse(R.correspondence),failure=JSON.parse(R["prior/failure"]);
require("nineteen-records",S.records.length===19&&Object.keys(X).length===9);
require("original-is-already-consumed",failure.consumption.original_ZIP_requests===1&&failure.consumption.saved_artifact.consumed===0);
require("fixed-original-archive",F.original.artifact_id===18291888480&&F.original.archive.bytes===97537629&&F.original.archive.git_blob==="ae3dabb9f0ff98fe0cfc73d919405c713ed34ef2"&&F.original.archive.sha256==="6634f8be69f5615c1cbc464ca0204b9d38c28febb553b50778be840c2df82815");
require("fixed-saved-archive",F.saved.artifact_id===18294542563&&F.saved.run_id===52880402823&&F.saved.job_id===163707432528&&F.saved.archive.bytes===218715519&&F.saved.archive.sha256==="e27ea5d146a78d801c62e91809c12476808cc3943da9a56670386cc28d9e5c19");
require("fixed-original-and-saved-cardinality",F.original.file_count===498&&F.saved.file_count===339);
require("prior-failure-whole-binding",same(F.historical_files["prior-recovery-failure.json"],H.pin(R["prior/failure"]))&&same(F.historical_files["prior-recovery.LOG"],H.pin(R["prior/LOG"])));
for(const name of ["helper","tests","renderer"]){
 let forward=prior["after/"+name];require("prior-pair/"+name,same(H.pin(forward),C[name].before));
 for(const [i,e]of C[name].edits.entries()){require("forward-position/"+name+"/"+i,forward.split(e.before).length===2);forward=forward.replace(e.before,e.after);}
 require("whole-forward/"+name,forward===R["current/"+name]);let backward=forward;
 for(const[i,e]of [...C[name].edits].reverse().entries()){require("inverse-position/"+name+"/"+i,backward.split(e.after).length===2);backward=backward.replace(e.after,e.before);}
 require("whole-inverse/"+name,backward===prior["after/"+name]);
}
const functions=new Function(R["checks/functions"])(),current=functions(R["current/helper"]),old=functions(prior["after/helper"]);
for(const row of C.helper.literal_functions)require("literal-function/"+row.name,current[row.name]===old[row.name]&&same(H.pin(current[row.name]),row.identity));
require("complete-source-function-lineage",Object.keys(old).length===42&&Object.keys(current).length===48&&C.helper.literal_functions.length===27&&C.helper.changed_functions.length===15&&C.helper.added_functions.length===6&&C.helper.removed_functions.length===0);
require("all-prior-case-names",C.tests.prior_cases.length===35&&C.tests.current_cases.length===46&&C.tests.prior_cases.every(n=>C.tests.current_cases.includes(n))&&new Set(C.tests.current_cases).size===46&&C.tests.removed_case_methods.length===0);
for(const [name,fragments]of Object.entries({
"selection_scope":['"FIXED_SELECTION"','"ROOT_SOURCE_REVIEW_REQUIRED"','"refs": False','"payload_execution": False'],
"event_binding":['"GITHUB_RUN_ATTEMPT": "1"','"GITHUB_WORKFLOW_SHA": head','event.get("forced") is False','"EXACT_ONE_USE_PUSH"'],
"verify_artifact":['"SAVED_ARTIFACT_JOIN"','value.get("digest") == "sha256:" + TARGET["archive"]["sha256"]'],
"Recovery.archive":['self.once("GET", ZIP_URL, "archive_gets")','"saved-recovery.zip"','"EXACT_SAVED_ARCHIVE"','"ARCHIVE_DISK_READBACK"'],
"Recovery.inspect_saved_members":['"EXACT_NESTED_ORIGINAL_ARCHIVE"','"COMPLETE_SAVED_AND_NESTED_FILE_COUNTS"','"SAVED_ARCHIVE_AFTER_CENSUS"','self.verify_prior_evidence()'],
"Recovery.verify_prior_evidence":['"EXACT_PRIOR_RECEIPT"','"EXACT_PRIOR_TERMINAL"','"EXACT_PRIOR_SELECTION"','"EXACT_PRIOR_CASE_STREAM"'],
"Recovery.verify_saved_correspondence":['"SAVED_ORIGINAL_MEMBER_INVERSE"','"SAVED_ARCHIVE_WIRE_INVERSE"','"SAVED_MEMBER_WIRE_INVERSE"','"EXACT_PRIOR_FAILED_MEMBER_BOUNDARY"'],
"Recovery.custody":['"COMPLETE_DATA_BEFORE_CUSTODY"','"COMPLETE_TREE_READBACK"','"COMPLETE_COMMIT_READBACK"'],
"main":['"CURRENT_OWNED_CASES_REQUIRED"','"COMPLETE_CASE_STREAM"','"GENUINE_PRIOR_FAILURE_BINDING"','P196_SAVED_LEDGER_DATA_RECOVERY_TERMINAL']
}))for(const fragment of fragments)require("literal-control/"+name+"/"+fragment,current[name].includes(fragment));
const main=current.main;
require("cases-before-network",main.indexOf('"CURRENT_OWNED_CASES_REQUIRED"')<main.indexOf('recovery.get_metadata('));
require("saved-before-original-before-custody",main.indexOf("recovery.inspect_saved_members()")<main.indexOf("recovery.inspect_members()")&&main.indexOf("recovery.inspect_members()")<main.indexOf("recovery.verify_saved_correspondence()")&&main.indexOf("recovery.verify_saved_correspondence()")<main.indexOf("recovery.custody()"));
require("unchanged-diagnostic-ceilings",F.limits.diagnostic_member_bytes===33554432&&F.limits.diagnostic_total_bytes===67108864&&F.limits.member_bytes===67108864);
require("saved-specific-cap",F.limits.saved_member_bytes===F.original.archive.bytes&&F.limits.received_bytes===268435456&&F.limits.saved_metadata_files===32&&F.limits.saved_metadata_total_bytes===8388608);
require("unbound-author-source",selection.source_review===null&&selection.main_before===null&&selection.execution===null&&S.current_Python===null&&S.Root_source_adoption===null);
require("creation-only",eq(selection.permissions.writes,["POST /git/blobs","POST /git/trees","POST /git/commits"])&&selection.permissions.refs===false&&selection.permissions.cache_restore===false&&selection.permissions.payload_execution===false);
require("not-original-or-native-credit",S.current_original_ZIP_requests===0&&S.current_saved_ZIP_requests===0&&S.current_LOG_requests===0&&S.native_acceptance===false&&S.ref_writes===0);
return{schema:"p196.Root.saved498-independent-source-review.v1",status:"PASS",reviewer:"/root",source:H.pin(sourceRaw),conditions:checks.length,records:19,current_actual_Python:null,current_DATA:null,original_endpoint_reacquisition:false,checks};
};