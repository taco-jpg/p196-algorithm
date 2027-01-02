(function LiteralStage33Renderer(H) {
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), fail=m=>{throw Error(m);};
 const keys=(o,k)=>o&&typeof o==="object"&&!Array.isArray(o)&&eq(Object.keys(o).sort(),k.slice().sort());
 const int=x=>typeof x==="number"&&Number.isSafeInteger(x)&&x>0;
 const pin=x=>keys(x,["bytes","sha256","git_blob"])&&int(x.bytes)&&/^[0-9a-f]{64}$/.test(x.sha256)&&/^[0-9a-f]{40}$/.test(x.git_blob);
 const sameTyped=(a,b)=>typeof a===typeof b&&(a===null||b===null?a===b:Array.isArray(a)?Array.isArray(b)&&a.length===b.length&&a.every((v,j)=>sameTyped(v,b[j])):typeof a==="object"?keys(b,Object.keys(a))&&Object.keys(a).every(k=>sameTyped(a[k],b[k])):a===b);
 function render(x) {
  const m=JSON.parse(x.manifest_text),c=JSON.parse(x.catalog_text),p=JSON.parse(x.providers_text),v=x.live;
  if(m.status!=="ROOT_FROZEN_FOR_ONE_EXECUTION"||m.repository!=="taco-jpg/p196-algorithm"||m.branch!=="main"||m.owner_anchor!==8297535583)fail("Wrong frozen ownership");
  if(m.controller_identity.git_blob!=="19b2cbe02bc0a405d05f6fc7a526d473141b9439")fail("Wrong selected controller");
  if(!eq(H.ident(x.catalog_text),m.source_catalog)||!eq(H.ident(x.providers_text),m.provider_catalog))fail("Catalog identity mismatch");
  if(c.sources.length!==1||c.sources[0].source_identity.git_blob!=="2eda626dab8055bb183fb8c5f6c82f1e702198d6"||p.count!==4)fail("Wrong exact scope");
  if(m.unentered_original_admissions.length!==0||"zero_entry_continuation_policy" in m||"global_continuation_entry_prefix" in m)fail("Current continuation authority forbidden");
  if(!keys(v,["run_id","run_attempt","head","workflow_id","job_id","probe_artifact","initial_context_artifact"])
     ||typeof v.run_id!=="string"||!/^[1-9][0-9]*$/.test(v.run_id)||v.run_attempt!==1||typeof v.run_attempt!=="number"
     ||typeof v.head!=="string"||!/^[0-9a-f]{40}$/.test(v.head)||!["workflow_id","job_id","probe_artifact","initial_context_artifact"].every(k=>int(v[k])))fail("Typed live values differ");
  const t=c.sources[0],ps=p.accepted_pairs.concat(p.compiled_proof_providers,p.native_inline_providers),plan=[];
  for(const module of t.imports.filter(y=>y.startsWith("P196."))){const matches=ps.filter(y=>y.module===module);if(matches.length!==1)fail("Nonunique copied parent");const q=matches[0];plan.push({kind:"COPIED_EXACT_PROVIDER",module,source:q.source,object:q.object});}
  const path=m.global_source_entry_prefix+"/"+t.source_identity.git_blob+".json";
  const binding={
   schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
   repository:m.repository,branch:m.branch,run_id:v.run_id,run_attempt:1,head:v.head,workflow_id:v.workflow_id,
   workflow_path:m.workflow_path,job_id:v.job_id,job_name:m.workflow_job_name,owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,
   manifest:H.ident(x.manifest_text),controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,
   module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,
   max_original_compiler_entries:1,probe_artifact:v.probe_artifact,initial_context_artifact:v.initial_context_artifact,
   direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
   excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path
  };
  if(Object.keys(binding).length!==31||![binding.manifest,binding.controller,binding.source_catalog,binding.provider_catalog,binding.source].every(pin))fail("Invalid generated binding");
  const binding_text=JSON.stringify(binding,null,2)+"\n",binding_identity=H.ident(binding_text);
  const create_arguments={repository_full_name:m.repository,branch:m.branch,path,content:binding_text,message:"Reserve literal196 stage33 original compilation for run "+v.run_id};
  const out={binding,binding_text,binding_identity,path,create_arguments};
  if(x.creation!==undefined){
   const a=x.creation;
   if(!keys(a,["tool","arguments","response"])||a.tool!=="mcp__codex_apps__github_create_file"||!sameTyped(create_arguments,a.arguments))fail("Not the exact original create-only request");
   if(!a.response||a.response.isError===true||!keys(a.response.structuredContent,["commit_sha"])||!/^[0-9a-f]{40}$/.test(a.response.structuredContent.commit_sha))fail("No original supported create success");
   const entry={source_git_blob:t.source_identity.git_blob,tool:a.tool,
    request:{repository_full_name:m.repository,branch:m.branch,path,content_identity:binding_identity,sha_argument_supplied:false},
    response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:a.response.structuredContent.commit_sha}};
   const admission={schema:"FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1",repository:m.repository,run_id:v.run_id,run_attempt:1,head:v.head,manifest:binding.manifest,entries:[entry]};
   const text=JSON.stringify(admission,null,2)+"\n";
   out.admission=admission;out.admission_text=text;
   out.delimited_admission="<!-- FFBA_ROOT_STAGE33_LITERAL_ENTRY_REPAIR01_ONE_CURRENT4_ADMISSIONS_V1 -->\n"+text+"<!-- /FFBA_ROOT_STAGE33_LITERAL_ENTRY_REPAIR01_ONE_CURRENT4_ADMISSIONS_V1 -->";
  }
  return out;
 }
 return {render,sameTyped,validateBinding:(expected,candidate)=>sameTyped(expected,candidate),validateAdmission:(expected,candidate)=>sameTyped(expected,candidate)};
})