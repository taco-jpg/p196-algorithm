return function(H,B,C,O,patterns) {
"use strict";
const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n";
const commands=raw=>raw.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
const imports=raw=>raw.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
const ns=raw=>raw.match(/^namespace ([^\r\n]+)$/m)[1];
const queries=raw=>commands(raw).map(l=>[l.startsWith("#check ")?"check":"axioms",ns(raw)+"."+l.replace(/^#check |^#print axioms /,"")]);
const target=clone(JSON.parse(B["TARGET_SPECIFICATION.json"]));
Object.assign(target,{module:C.module,source_pin:[C.source.pin.bytes,C.source.pin.sha256],source_git_sha1:C.source.pin.git_blob_sha1,source_imports:imports(C.source.raw),source_commands:commands(C.source.raw),source_queries:queries(C.source.raw),audit_pin:[C.audit.pin.bytes,C.audit.pin.sha256],audit_git_sha1:C.audit.pin.git_blob_sha1,audit_imports:imports(C.audit.raw),audit_commands:commands(C.audit.raw),audit_queries:queries(C.audit.raw),literal_declarations:C.arities.length,source_review_blob:C.peer.pin.git_blob_sha1,source_review_publication:C.peer_publication,source_review_path:null,source_review_origin:{kind:"immutable_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:C.peer.pin.git_blob_sha1},source_review_scope:"Genuine "+C.peer_reviewer+C.peer_comparisons+"/"+C.peer_assessments+" source authority is unchanged and not rerun. Earlier supplier-pending observations are historical; the current minimal closure contains only original actually admitted provider objects.",source_origin_publication:C.peer_publication,source_origin_root:C.source_origin_root,source_status:"SOURCE_ONLY_GENUINELY_REVIEWED_NATIVE_PENDING"});
if(target.source_commands.length!==2*C.arities.length||target.audit_commands.length!==2*C.arities.length)throw Error("query count");
const py=x=>x===null?"None":x===true?"True":x===false?"False":typeof x==="string"?JSON.stringify(x):typeof x==="number"?String(x):Array.isArray(x)?"["+x.map(py).join(",")+"]":"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+py(v)).join(",")+"}";
const rg=clone(patterns.runner_groups),wg=clone(patterns.workflow_groups),n=O.counts.selected,h=O.counts.historical;
const rs=[
'"""Disabled sole'+C.id+' '+C.title+';'+n+' exact admitted providers; fresh Root activation required."""',
'PACKET = "'+C.root+'"',
'PHYSICAL_CUSTODY = ('+O.identityPin.bytes+', "'+O.identityPin.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+O.identityPin.git_blob_sha1+'"',
"SELECTED_PROVIDERS = "+JSON.stringify(O.graph.topological_order),
"TARGETS = "+py([target]),
'require(len(recorded) == '+h+' and len({row["module"] for row in recorded}) == '+h+',',
'require(len(SELECTED_PROVIDERS) == '+n+' and len(set(SELECTED_PROVIDERS)) == '+n+' and',
'require(len(carriers) == '+n+' and len({row["module"] for row in carriers}) == '+n+' and',
'require(len(self.provider_paths) == '+n+', "Selected accepted providers did not all restore")',
'len(self.report["restored_accepted_objects"]) == '+n+')',
'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": '+n+',',
'ACCEPTED_OBJECT_IDENTITIES_'+h+'.json',
'"schema": "'+C.result_schema+'"',
'"'+C.pass_status+'"',
'"'+C.activation_status+'"'];
if(rs.length!==rg.length)throw Error("runner span inventory");rg.forEach((g,i)=>{g.after=rs[i];g.label=["current scope description","current packet path","exact historical identity pins","minimal provider selection","sole exact target and source authority","historical count gate","selected count gate","carrier count gate","restored count gate","final provider count gate","activation provider count","historical identity filename","current result schema","current pass label","current activation label"][i];});
function apply(raw,groups,rev){for(const g of rev?[...groups].reverse():groups){const a=rev?g.after:g.before,b=rev?g.before:g.after;if(raw.split(a).length-1!==g.occurrences)throw Error("span "+g.label);raw=raw.split(a).join(b);}return raw;}
const runner=apply(B["HOSTED_RUNNER.py"],rg,false),rp=H.fingerprint(runner);
const ws=["name: P196 sole "+C.title+" with"+n+" admitted providers",C.root,"p196-"+C.slug+"-core-single-root-custody","Verify the exact activated runner and the "+C.title+" core","p196-"+C.slug+"-core-hosted",rp.sha256,C.workflow,"ACCEPTED_OBJECT_IDENTITIES_"+h+".json",'assert len(custody)=='+O.identityPin.bytes+' and hashlib.sha256(custody).hexdigest()=="'+O.identityPin.sha256+'"',"p196-"+C.slug+"-core-native-"];
if(ws.length!==wg.length)throw Error("workflow span inventory");wg.forEach((g,i)=>{g.after=ws[i];g.label=["current workflow description","current trigger and packet","current concurrency scope","current step description","current isolated evidence root","current exact runner joins","current workflow self path","historical identity filename","exact identity byte/hash joins","current artifact scope"][i];});
const workflow=apply(B["HOSTED_WORKFLOW.yml.txt"],wg,false),wp=H.fingerprint(workflow);
if(apply(runner,rg,true)!==B["HOSTED_RUNNER.py"]||apply(workflow,wg,true)!==B["HOSTED_WORKFLOW.yml.txt"])throw Error("whole inverse");
if(!runner.includes('activation["maximum_new_targets"] == 1')||runner.split('len(admitted) == 1').length-1!==2)throw Error("single-target finalization changed");
const delta={schema:"p196-native"+C.id+"-exact-executable-delta-v1",status:"DISABLED_CURRENT_CONTROL_REVIEW_REQUIRED",baseline_head:"a3f8f5f48b821b93f422e0b7fb6698e18e2248e7",baseline_runner:H.fingerprint(B["HOSTED_RUNNER.py"]),baseline_workflow:H.fingerprint(B["HOSTED_WORKFLOW.yml.txt"]),current_runner:rp,current_workflow:wp,runner_groups:rg,workflow_groups:wg,runner_group_count:rg.length,workflow_group_count:wg.length,whole_forward:true,whole_inverse:true,single_target_activation_and_finalization_unchanged:true,all_other_engine_and_resource_logic_exact:true,no_native_execution:true};
return {target,runner,workflow,delta,python_target_literal:py([target]),files:{...O.files,"HOSTED_RUNNER.py":runner,"HOSTED_WORKFLOW.yml.txt":workflow,"TARGET_SPECIFICATION.json":j(target),"EXACT_CONTROLLER_DELTA.json":j(delta)}};
};