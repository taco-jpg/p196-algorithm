"use strict";
const copy=x=>JSON.parse(JSON.stringify(x));
const requireValue=(condition,message)=>{if(!condition)throw Error(message);};
const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
const eq=(a,b)=>canonical(a)===canonical(b);
const pinKeys=["bytes","sha256","git_blob"];
const pick=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
function buildCache(args){
 const {baseline,baselineOrigin,baselinePrefix,prefix,admissionFinal,admissionTree,newProofs,H}=args;
 requireValue(args.rootAdmissionConfirmed===true,"Actual Root138 admission is mandatory");
 requireValue(baseline.entries.length===641&&Object.keys(baseline.original_api_commits).length===164,"Exact inherited641/164 cache");
 requireValue(baseline.entries.filter(e=>e.content_kind==="opaque_binary").length===55,"Exact inherited55 opaque members");
 const manifest=copy(baseline),oldPrefix=baselinePrefix+"/origin-cache",newPrefix=prefix+"/origin-cache";
 manifest.entries=baseline.entries.map(e=>{requireValue(e.cache_path===oldPrefix+"/"+e.original_commit+"/"+e.original_path,"Inherited canonical cache address");return{...e,cache_path:newPrefix+"/"+e.original_commit+"/"+e.original_path};});
 const by=new Map(manifest.entries.map(e=>[e.original_commit+":"+e.original_path,e])),added=[];
 for(const proof of newProofs){
  const {origin,commit,original_path_chain:chain,original_leaf:leaf,content_kind,body,role,maximum_bytes}=proof;
  requireValue(commit.sha===origin.commit&&proof.original_root_tree===commit.tree.sha,"Actual original commit identity");
  requireValue(!by.has(origin.commit+":"+origin.path),"No duplicate appended origin address");
  requireValue(chain.length===origin.path.split("/").length,"Whole original path depth");
  let tree=commit.tree.sha;
  chain.forEach((p,i)=>{requireValue(p.parent_tree_sha===tree&&p.path===origin.path.split("/")[i],"Connected actual path");if(i+1<chain.length){requireValue(p.mode==="040000"&&p.type==="tree","Actual intermediate tree");tree=p.sha;}});
  requireValue(leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===origin.git_blob&&leaf.size===origin.bytes,"Actual ordinary or opaque leaf identity");
  requireValue(eq(pick(leaf,["path","mode","type","sha","size"]),pick(chain.at(-1),["path","mode","type","sha","size"])),"Path terminal and leaf");
  requireValue(content_kind==="utf8"||content_kind==="opaque_binary","Explicit representation");
  if(content_kind==="utf8")requireValue(typeof body==="string"&&eq(H(body),pick(origin,pinKeys)),"Complete ordinary body pin");
  else requireValue(body===undefined,"Opaque object bodies must remain unread");
  requireValue(Number.isSafeInteger(maximum_bytes)&&origin.bytes<=maximum_bytes,"Exact caller maximum");
  const entry={original_commit:origin.commit,original_path:origin.path,original_root_tree:commit.tree.sha,original_path_chain:chain,original_leaf:leaf,
   expected:{bytes:origin.bytes,sha256:origin.sha256,git_blob_sha1:origin.git_blob,mode:"100644",type:"blob"},
   content_kind,read_roles:[{role,maximum_bytes}],cache_path:newPrefix+"/"+origin.commit+"/"+origin.path,
   publication_method:"link_existing_git_blob_without_reencoding",
   verification_method:content_kind==="utf8"?"actual original commit and complete Git tree path plus whole UTF-8 body hash":"actual original commit and complete Git tree leaf; opaque body is linked unread",
   snapshot_author_payload_reads:content_kind==="utf8"?1:0,
   payload_read_qualification:content_kind==="utf8"?"Complete ordinary source, review or receiving metadata; no original transcript, archive or native evaluation.":"Opaque object body not fetched, decoded, evaluated or rehashed; immutable received Git leaf reused."};
  if(manifest.original_api_commits[origin.commit])requireValue(eq(manifest.original_api_commits[origin.commit],commit),"Existing original commit record unchanged");
  else manifest.original_api_commits[origin.commit]=commit;
  manifest.entries.push(entry);by.set(origin.commit+":"+origin.path,entry);added.push(entry);
 }
 requireValue(newProofs.length===42&&added.filter(e=>e.content_kind==="opaque_binary").length===5,"Two current source/review addresses plus40 admitted receiving addresses");
 const commits=Object.keys(manifest.original_api_commits),opaque=manifest.entries.filter(e=>e.content_kind==="opaque_binary").length;
 requireValue(manifest.entries.length===683&&opaque===60,"Exact683 addresses/60 opaque");
 requireValue(new Set(manifest.entries.map(e=>e.original_commit)).size===commits.length,"No unused original commit records");
 Object.assign(manifest,{snapshot_commit:null,snapshot_commit_binding:"The actual DATA commit and cache subtree are bound by ORIGIN_CACHE_BINDING.json in its executable child.",parent_commit:admissionFinal,parent_tree:admissionTree,cache_prefix:newPrefix});
 Object.assign(manifest.scope,{addresses:manifest.entries.length,original_commits:commits.length,utf8_entries:manifest.entries.length-opaque,opaque_binary_entries:opaque,
  total_bytes:manifest.entries.reduce((n,e)=>n+e.expected.bytes,0),inherited_addresses:641,new_addresses:added.length,inherited_complete_text_hash_checks:0,new_complete_text_hash_checks:added.length-5,
  unread_binary_entries:opaque,current_target_source_audit:4,current_target_reviews:2,current_reviewed_snapshot_addresses:0,selected_provider_count:138,
  current_received_return_frontier_five_addresses:40,inherited_body_reads_this_preparation:0});
 manifest.preservation={baseline_commit:baselineOrigin.commit,baseline_prefix:baselinePrefix,entry_count:641,original_commit_count:164,opaque_entry_count:55,original_address_and_hash_and_tree_proofs_literal:true,only_inherited_entry_change:"cache_path prefix",historical_body_reads:0};
 manifest.baseline_manifest=baselineOrigin;
 manifest.qualification="All641 inherited addresses,164 original commit records and55 opaque members preserve their literal identities; only the local cache prefix relocates. Two current repaired-source/review addresses and40 actually received five-provider addresses are appended. The five accepted objects are linked unread. Exactly138 import-only providers support two pending targets; historical log and opaque bodies were not opened.";
 return{manifest,text:JSON.stringify(manifest,null,2)+"\n",added};
}
function buildScope(args){
 const {base,targets,sourceIntakeFinal,dataCore,descriptorOrigin,batchFinal,admissionOrigin,admissionFinal,baselineCore,baselinePrefix,H}=args;
 requireValue(args.rootAdmissionConfirmed===true,"Actual Root138 admission is mandatory");
 requireValue(targets.length===2&&targets.flatMap(t=>t.endpoints).length===3,"Fixed NEXT2 scope");
 const scope=copy(base);
 Object.assign(scope,{schema:"p196-next-two-return-frontier-fixed-scope-v1",status:"PREPARED_CURRENT_CONTROLS_PENDING",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,
  source_api_review:"SOURCE_API_PASS_NATIVE_PENDING",targets,new_module_count:2,new_endpoint_count:3,new_native_stages:6,old_module_count:138,provider_union_count:138,portable_provider_ready_count:138,selected_retained_provider_subset:138,prospective_selected_provider_count:140,
  source_intake_final:sourceIntakeFinal,actual_data_snapshot:dataCore,actual_data_binding:dataCore,restoration_source_core:dataCore,origin_cache_snapshot_binding_pending:dataCore===null,
  provider_pool_decision_pending:false,provider_append_required:false,provider_append_binding:descriptorOrigin,
  received_return_frontier_five_restoration_binding_pending:false,received_return_frontier_five_descriptor:descriptorOrigin,received_return_frontier_five_output_final:batchFinal,pending138_dependencies:[],
  current_source_genuine_reports:targets.map(t=>t.original_source_review),root_custody_admission:admissionOrigin,root_custody_admission_final:admissionFinal,
  historical_baseline_provenance:{baseline_core:baselineCore,baseline_prefix:baselinePrefix,baseline_scope_pin:H(JSON.stringify(base,null,2)+"\n"),qualification:"The prior133 provider rows and all historical restoration authorities remain literal. The five accepted prefixes move from new compilation targets into verified import-only custody; only the remaining two targets have future native stages."},
  selected_subset_qualification:"Actual selected138 is the literal133 baseline plus five Root-admitted accepted providers. Exactly two modules, three full endpoint types and six future stages are selected. Every accepted provider is import-only; none is compiled or replayed."});
 return{scope,text:JSON.stringify(scope,null,2)+"\n"};
}
function buildContract(args){
 const {base,prefix,roles,targets,targetDescriptorSha,dataCore,intakeFinal,baselineCore}=args,contract=copy(base);
 requireValue(Object.keys(roles).length===93,"Exact93 current control roles");
 Object.assign(contract,{schema:"p196-next-two-return-frontier-review-contract-v1",required_report_schema:"p196-next-two-return-frontier-control-review-v1",
  reviewed_commit:null,source_identity_binding_pending:true,status:"CURRENT_EXECUTABLE_SOURCE_IDENTITY_PENDING",
  new_module_count:2,new_endpoint_count:3,new_native_stages:6,old_module_count:138,target_descriptor_sha256:targetDescriptorSha,roles,
  current_approval:false,future_activation_base:null,actual_data_core:dataCore,actual_installer_core:dataCore,source_intake_baseline:intakeFinal,
  current_source_genuine_reports:targets.map(t=>t.original_source_review),restoration_runtime_baseline:baselineCore,
  excluded_runtime_author_agent:"/root/verification_access",
  author_disclosure:"Serotine134 /root/verification_access authored the prior seven-target runtime and this fixed NEXT2 derivative. Root owns the five-provider receiver and admission; its separate controls remain attributed. Current target mathematical genuines are distinct source evidence. Two current non-author operational controls are required for this actual executable; historical approvals do not approve this derivative."});
 Object.assign(contract.required_literals,{base133_restoration_preserved:true,received_return_frontier_five_ready:true,accepted_return_frontier_five_import_only:true});
 contract.review_requirements=[
  "Exactly two selected modules, three full endpoint types, six strict future stages and138 accepted import-only providers; prospective140. The five accepted modules are never rebuilt or replayed.",
  "Bind current measured source51b318 and genuine9bf676 for the frontier; keep literal a324 source/audit and714f genuine for the final selector. All three full/raw types and caller vectors retain their actual origins.",
  "All133 inherited provider rows and111 physical destinations retain literal authority. Append only the five Root-admitted source/object pairs,38 original members and15 original PASS receipts.",
  "Check complete forward/inverse controller and installer frames;23/28 top-level blocks and5/7 NativeGate methods remain literal. Preserve the5290-byte strict stage,14690-byte validator and every previous restorer.",
  "All641 historical cache addresses,164 original commit records and55 opaque objects retain identities;42 actual addresses are appended with complete path proofs. Five new opaque objects are linked unread.",
  "Verify adapter/controller/allowlist schema equality; current metadata statuses; exact seven-field project old-provider projection;140 nodes/274 edges;90 input pins and93 current control roles.",
  "Preserve fixed CPU/memory/wall limits, strict warning and axiom checks, all receiving latches, no overwrite and zero accepted proof processes.",
  "Two distinct non-author operational controls must bind the actual executable core. All five activation fields remain prepared/null until Root freezes them.",
  "No historical proof/scalar/author suite, actual or synthetic transcript parser, original/archive/opaque body, native process or ref mutation occurs in preparation."
 ];
 return{contract,text:JSON.stringify(contract,null,2)+"\n"};
}
module.exports={buildCache,buildScope,buildContract};
