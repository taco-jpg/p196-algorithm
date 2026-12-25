function preparePhase55HistorySuffixRepair(input,identity){
 "use strict";
 const clone=x=>JSON.parse(JSON.stringify(x)),encode=x=>JSON.stringify(x,null,2)+"\n";
 const CP="research/checkpoints/d64b-general85-phase55-high-branch",SRC="lean/P196/N228ClosingPrefix85/Phase55HighBranchExclusions.lean";
 const FAILED="97325e97061ceef93328e00c77c6415714d23060",FTREE="729dd0bbc91419aab271dcbfcad401e06c4af912",BASE="3eee301b33595e894c9ebb76736f4eae4fd0ded2";
 const old=input.current_files,oldPath=CP+"/history/attempt01/Phase55HighBranchExclusions.lean",newPath=oldPath+".txt";
 const checks=[];function need(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const om=JSON.parse(old[CP+"/manifest.json"]),oc=JSON.parse(old[CP+"/source_closure.json"]);
 need("unchanged_active_source",identity(old[SRC]).git_blob==="53505f8ad76b72bbade5b036e71a21f6a10a270f");
 need("old_history_bytes",identity(old[oldPath]).git_blob==="46eac868d3e8b20bb0bc30a66105213f70b3097f");
 need("new_history_absent",old[newPath]===undefined);
 need("original_catalog_failure",JSON.parse(input.history_files["failure_record.json"]).status==="FAILED_BEFORE_LEAN_CATALOG_HISTORY_EXTENSION");
 need("accepted_base",om.base_commit===BASE&&oc.canonical_base===BASE);
 const files={};function add(path,body){need("text:"+path,typeof body==="string");need("unique:"+path,!(path in files));files[path]=body;}
 add(newPath,old[oldPath]);
 for(const[suffix,body]of Object.entries(input.history_files))add(CP+"/history/attempt02/"+suffix,body);
 add(CP+"/repair02/history_rename.json",input.rename_plan_text);
 add(CP+"/repair02/parent_inputs.json",input.parent_inputs_text);
 add(CP+"/repair02/workflow_isolation.json",input.workflow_isolation_text);
 add(CP+"/repair02/prepare_payload.js",input.producer_text);
 const closure=clone(oc);
 closure.status="SOURCE_UNCHANGED_METADATA_HISTORY_SUFFIX_REPAIR_CANONICAL_PENDING";
 closure.canonical_parent=FAILED;closure.canonical_parent_tree=FTREE;
 closure.immediate_parent_status="FAILED_CATALOG_BEFORE_LEAN";
 add(CP+"/source_closure.json",encode(closure));
 const m=clone(om);
 m.status="SOURCE_UNCHANGED_METADATA_HISTORY_SUFFIX_REPAIR_CANONICAL_PENDING";
 m.expected_branch_parent=FAILED;m.immediate_parent_tree=FTREE;m.immediate_parent_status="FAILED_CATALOG_BEFORE_LEAN";
 m.source_closure_bundle_sha256=identity(files[CP+"/source_closure.json"]).sha256;
 m.current_parent_inputs=identity(input.parent_inputs_text);
 m.current_workflow_isolation=identity(input.workflow_isolation_text);
 m.metadata_repair={
  previous_failed_commit:FAILED,previous_failed_tree:FTREE,accepted_changed_source_base:BASE,
  failure_record:identity(input.history_files["failure_record.json"]),
  failed_original_log:identity(input.history_files["original_job.log"]),
  failed_incomplete_receipt:identity(input.history_files["source_bound_receipt.json"]),
  prior_canonical_run_id:51832415361,prior_canonical_job_id:160244062053,
  original_log_fetches:1,original_artifact_transfers:0,
  source_files_changed:0,source_proof_peer:m.accepted_components.new_source_peer,
  exact_history_rename:{from:oldPath,to:newPath,content:identity(old[oldPath])},
  old_commit_original_path_retained:true,unique_bytes_removed:false,
  catalog_or_verifier_changes:0,failed_run_proof_acceptance:false
 };
 need("old_history_active_pin_present",m.retained_evidence[oldPath]?.git_blob===identity(old[oldPath]).git_blob);
 delete m.retained_evidence[oldPath];
 for(const[path,body]of Object.entries(files))if(path.startsWith(CP+"/"))m.retained_evidence[path]=identity(body);
 add(CP+"/manifest.json",encode(m));
 const before=identity(old[CP+"/manifest.json"]).sha256,after=identity(files[CP+"/manifest.json"]).sha256;
 need("single_preflight_manifest_pin",old[CP+"/preflight.py"].split(before).length-1===1);
 add(CP+"/preflight.py",old[CP+"/preflight.py"].replace(before,after));
 need("preflight_exact_inverse",files[CP+"/preflight.py"].replace(after,before)===old[CP+"/preflight.py"]);
 need("source_row_objects_identical",JSON.stringify(m.modules)===JSON.stringify(om.modules)&&JSON.stringify(closure.modules)===JSON.stringify(oc.modules));
 need("all89_source_rows",Object.keys(m.modules).length===89);
 for(const[name,row]of Object.entries(om.modules))need("unchanged_source:"+name,JSON.stringify(m.modules[name])===JSON.stringify(row));
 for(const key of ["topological_order","new_modules","baseline_modules","mathematically_new_modules","already_checked_selected_modules","registry_fragments","required_final_endpoints","scope","required_fresh_modules","controls_templates","accepted_components","repair"]){
  need("unchanged_manifest_field:"+key,JSON.stringify(m[key])===JSON.stringify(om[key]));
 }
 need("unchanged_workflow_pin",m.workflow_sha256===identity(old[".github/workflows/research-d64b-general85-phase55-high-branch.yml"]).sha256);
 need("unchanged_collector_pin",m.collector_sha256===identity(old[CP+"/collect.py"]).sha256);
 need("same_counts",m.selected_modules===1&&m.minimum_fresh_replays===1&&m.accepted_unchanged_replays_maximum===0&&m.endpoint_audits===8&&m.required_final_endpoints.length===2&&m.cache_key_count_including_primary===10);
 const current={...old,...files};delete current[oldPath];
 for(const[path,pin]of Object.entries(m.retained_evidence)){
  const body=current[path];need("retained_identity:"+path,typeof body==="string"&&identity(body).git_blob===pin.git_blob&&identity(body).sha256===pin.sha256&&identity(body).bytes===pin.bytes);
 }
 need("same_exact_history_blob",identity(current[newPath]).git_blob===identity(old[oldPath]).git_blob);
 need("removed_only_active_history_extension",current[oldPath]===undefined&&!newPath.endsWith(".lean"));
 need("only_lean_source_under_owned_payload_is_active",Object.keys(current).filter(x=>x.endsWith(".lean")).length===1&&Object.keys(current).filter(x=>x.endsWith(".lean"))[0]===SRC);
 const additions=Object.keys(files).filter(x=>old[x]===undefined);
 const modifications=Object.keys(files).filter(x=>old[x]!==undefined);
 need("exact17_additions",additions.length===17);
 need("exact3_modifications",JSON.stringify(modifications.slice().sort())===JSON.stringify([CP+"/source_closure.json",CP+"/manifest.json",CP+"/preflight.py"].sort()));
 need("historical_json_bytes_preserved",Object.entries(old).filter(([x])=>x.startsWith(CP+"/history/")&&x!==oldPath).every(([x,b])=>current[x]===b));
 return {
  status:"INERT_METADATA_ONLY_HISTORY_SUFFIX_REPAIR",files,pins:Object.fromEntries(Object.entries(files).map(([path,body])=>[path,{...identity(body),mode:"100644"}])),
  delete_paths:[oldPath],rename:{from:oldPath,to:newPath,pin:identity(old[oldPath])},manifest:m,closure,
  counts:{closure:89,baseline:88,selected:1,fresh:1,reuse:0,audits:8,finals:2,cache_keys:10,additions:17,modifications:3,deletions:1,delta_paths:21},
  source_pin:identity(old[SRC]),source_peer_pin:m.accepted_components.new_source_peer,
  expected_immediate_parent:FAILED,accepted_changed_source_base:BASE,
  exact_control_edits:{preflight:[{before,after,count:1}],workflow:[],collector:[],registry:[],Lean:[]},
  checks,check_count:checks.length,operations:{compiler:0,validator:0,predicate:0,model:0,query:0,artifact:0,Actions_log_fetch:0,ref_mutation:0}
 };
}
