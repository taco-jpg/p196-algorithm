"use strict";
function buildFivePreparation(input,H,R) {
  const J=x=>JSON.stringify(x,null,2)+"\n", clone=x=>JSON.parse(JSON.stringify(x));
  const checks=[];
  function ck(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
  const prefix=input.prefix, baseline=input.baseline, files={...baseline.support};
  const oldScope=JSON.parse(baseline.scope), oldCache=JSON.parse(baseline.cache_manifest);
  const targets=clone(input.targets), names=targets.map(t=>t.module);
  const expected=[
    "P196.Actual196NongrowthAdjacency.FourteenThreeNineIncomingProfile",
    "P196.Actual196NongrowthAdjacency.FourteenTwelveEighteenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.SevenSixNineIncomingProfile",
    "P196.Actual196NongrowthAdjacency.EightThirteenFiveIncomingProfile",
    "P196.Actual196NongrowthAdjacency.EightThirteenFiveExteriorSelectedGrowth"];
  ck("fixed original remaining five order",R.same(names,expected));
  ck("actual measured repair is sole completed retirement child",
    input.repair_source.metadata.parents.length===1 &&
    input.repair_source.metadata.parents[0].sha===input.retirement.sha);
  ck("actual review follows source repair",
    input.review_metadata.sha===targets[0].original_source_review.commit &&
    input.parent.sha===input.review_final.sha);
  ck("no activation or current approval",input.activation_base===null&&input.current_controls===null);
  ck("actual completed EIGHT outcome",input.retirement.sha==="f8ac0c32ca2881306cddde512a300860a71b674c" &&
    input.outcome.commit===input.retirement.sha);
  const partial=JSON.parse(input.outcome.text);
  ck("saved original result is valid partial",partial.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT" &&
    partial.checks_passed===403&&partial.checks_failed===0);
  const scope={...oldScope,schema:"p196-five-exterior-union93-fixed-scope-v1",status:"PREPARED_INACTIVE",
    source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,
    targets,new_module_count:5,new_endpoint_count:5,new_native_stages:15};
  const fullTypes={},inventory=[],schemas={};
  for(let i=0;i<5;i++){
    const t=targets[i],before=oldScope.targets[i+3],source=input.records["source:"+i],
      audit=input.records["audit:"+i],review=input.records["review:"+i];
    const sr=source.text,ar=audit.text,rr=review.text,r=JSON.parse(rr);
    ck("selected module "+i,t.module===before.module);
    ck("one full endpoint "+i,t.endpoints.length===1&&t.explicit_imported_types===1);
    for(const [role,body,rec]of [["source",sr,source],["audit",ar,audit]]){
      const p=H(body);
      ck(role+" complete source pin "+i,p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"]);
      ck(role+" published authority "+i,rec.original_commit===t[role+"_origin_commit"]&&rec.original_path===t[role+"_origin_path"]);
      ck(role+" local prefix "+i,t[role+"_path"].startsWith(prefix+"/"));
      files[t[role+"_path"].slice(prefix.length+1)]=body;
    }
    ck("literal unchanged audit "+i,t.audit_bytes===before.audit_bytes&&t.audit_sha256===before.audit_sha256&&t.audit_git_blob===before.audit_git_blob);
    if(i>0)ck("four unchanged source identities "+i,t.source_origin_commit===before.source_origin_commit&&
      t.source_origin_path===before.source_origin_path&&t.source_bytes===before.source_bytes&&
      t.source_sha256===before.source_sha256&&t.source_git_blob===before.source_git_blob);
    else ck("exact two-byte local-let repair",baseline.first_source.replace("simp only [hl0,hl1,hl2]","simp only [hl0,hl1,hl2,a]")===sr&&
      H(sr).bytes===H(baseline.first_source).bytes+2);
    const rp=H(rr),binding=t.original_source_review;
    ck("review full pin "+i,rp.bytes===binding.bytes&&rp.sha256===binding.sha256&&rp.git_blob===binding.git_blob);
    ck("review source status "+i,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_origin_commit&&
      r.module===t.module&&R.same(r.endpoints,t.endpoints)&&r.native_acceptance===false);
    ck("review zero blockers "+i,Array.isArray(r.blockers)&&r.blockers.length===0&&r.checks_failed===0&&r.checks_passed>0);
    ck("review immutable schema "+i,r.schema===t.source_review_schema&&input.allowed_source_schemas.includes(r.schema));
    for(const role of ["source","audit"]){
      const e=r[role];
      ck("review "+role+" authority "+i,e.commit===t[role+"_origin_commit"]&&e.path===t[role+"_origin_path"]&&
        e.bytes===t[role+"_bytes"]&&e.sha256===t[role+"_sha256"]&&e.git_blob_sha1===t[role+"_git_blob"]);
    }
    ck("complete public/audit equality "+i,r.full_expanded_audit_matches_public_type_byte_for_byte===true&&
      R.same(r.full_public_types,r.full_expanded_types)&&R.same(Object.keys(r.full_public_types),t.endpoints));
    for(const endpoint of t.endpoints)fullTypes[endpoint]=r.full_public_types[endpoint];
    files[binding.local_file]=rr;schemas[t.module]=r.schema;
    inventory.push({module:t.module,imports:t.imports,endpoints:t.endpoints,
      full_public_types:r.full_public_types,explicit_argument_counts:r.explicit_argument_counts});
  }
  const base=JSON.parse(files["PROVIDER_UNION.json"]),union=JSON.parse(files["PROVIDER_UNION93.json"]);
  ck("base91 remains exact",R.same(base,JSON.parse(baseline.support["PROVIDER_UNION.json"]))&&base.provider_count===91);
  ck("union93 remains exact",R.same(union,JSON.parse(baseline.support["PROVIDER_UNION93.json"]))&&union.provider_count===93&&
    union.providers.length===93&&union.order.length===93);
  ck("original restoration rows remain exact",R.same(union.providers.slice(0,91),base.providers));
  ck("no accepted EIGHT3 is selected",oldScope.targets.slice(0,3).every(t=>!names.includes(t.module)));
  ck("no accepted EIGHT3 is added as provider",oldScope.targets.slice(0,3).every(t=>!union.order.includes(t.module)));
  const beforeProject=JSON.parse(baseline.project), oldRows=union.providers.map(row=>Object.fromEntries(
    ["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,row[k]])));
  const newRows=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})),seen=new Set(),edges={},standard=new Set();
  for(const node of [...oldRows,...newRows]){
    const deps=node.imports.filter(x=>x.startsWith("P196."));
    ck("closed topological dependency "+node.module,deps.every(d=>seen.has(d))&&!seen.has(node.module));
    edges[node.module]=deps;node.imports.filter(x=>!x.startsWith("P196.")).forEach(x=>standard.add(x));seen.add(node.module);
  }
  ck("exact98 DAG nodes",seen.size===98);
  files["scope.json"]=J(scope);
  files["TARGETS.json"]=J(targets);
  files["FULL_PUBLIC_TYPES.json"]=J(fullTypes);
  files["FULL_TYPE_INVENTORY.json"]=J({schema:"p196-five-exterior-full-type-inventory-v1",modules:inventory,full_endpoint_count:5});
  files["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]=J({schema:"p196-five-source-review-schema-allowlist-v1",
    allowed:input.allowed_source_schemas,per_module:schemas,qualification:"Exact immutable source-review schemas, fixed per selected module."});
  files["PROJECT_CLOSURE.json"]=J({schema:"p196-five-exterior-union93-project-closure-v1",status:"PREPARED_INACTIVE",
    old_module_count:93,new_module_count:5,new_endpoint_count:5,new_native_stages:15,legacy_module_count:6,legacy_graft_count:111,
    legacy_modules:beforeProject.legacy_modules,old_modules:oldRows,new_modules:newRows,project_order:[...union.order,...names],
    project_edges:edges,standard_modules:[...standard].sort(),unselected_dependencies:[],native_reexecution_of_old:0});
  const cache=clone(oldCache),cachePrefix=prefix+"/origin-cache";
  cache.status="PREPARED_EXACT_ORIGIN_CACHE_CURRENT_FIVE";
  cache.snapshot_commit=null;cache.snapshot_commit_binding="The actual publication is bound externally after metadata and readbacks.";
  cache.parent_commit=input.parent.sha;cache.parent_tree=input.parent.tree.sha;cache.cache_prefix=cachePrefix;
  for(const e of cache.entries)e.cache_path=cachePrefix+"/"+e.original_commit+"/"+e.original_path;
  const added=[];
  for(let i=0;i<5;i++)for(const role of ["source","audit","review"]){
    const rec=input.records[role+":"+i],commit=rec.original_commit,path=rec.original_path;
    let e=cache.entries.find(e=>e.original_commit===commit&&e.original_path===path);
    const p=H(rec.text);
    if(e){ck("retained exact original map "+role+i,e.expected.bytes===p.bytes&&e.expected.sha256===p.sha256&&e.expected.git_blob_sha1===p.git_blob);continue;}
    ck("new origin has actual metadata "+role+i,rec.metadata.sha===commit&&rec.binding.entry.type==="blob"&&
      rec.binding.entry.mode==="100644"&&rec.binding.entry.sha===p.git_blob&&rec.binding.entry.size===p.bytes);
    cache.original_api_commits[commit]=rec.metadata;
    e={original_commit:commit,original_path:path,original_root_tree:rec.metadata.tree.sha,
      original_path_chain:rec.binding.chain.map(x=>{const {tree,...rest}=x;return {parent_tree_sha:tree,...rest};}),
      original_leaf:rec.binding.entry,expected:{bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob,mode:"100644",type:"blob"},
      content_kind:"utf8",read_roles:[{role:role+":"+targets[i].module,maximum_bytes:p.bytes}],
      cache_path:cachePrefix+"/"+commit+"/"+path,publication_method:"exact authenticated existing UTF-8 blob link",
      verification_method:"Complete body and original API path/leaf binding",
      snapshot_author_payload_reads:0,payload_read_qualification:"Source/review text only; no original log, object or proof execution."};
    cache.entries.push(e);added.push({commit,path,pin:p});
  }
  cache.entries.sort((a,b)=>(a.original_commit+"\0"+a.original_path).localeCompare(b.original_commit+"\0"+b.original_path));
  const opaque=cache.entries.filter(e=>e.content_kind==="opaque_binary").length;
  ck("original16 opaque members retained",opaque===16);
  ck("all197 historical addresses retained",oldCache.entries.every(e=>cache.entries.some(x=>
    x.original_commit===e.original_commit&&x.original_path===e.original_path&&R.same(x.expected,e.expected)&&
    R.same(x.original_path_chain,e.original_path_chain))));
  cache.scope={...oldCache.scope,addresses:cache.entries.length,original_commits:Object.keys(cache.original_api_commits).length,
    utf8_entries:cache.entries.length-opaque,opaque_binary_entries:opaque,unread_saved_log_entries:16,unread_binary_entries:16,
    total_bytes:cache.entries.reduce((s,e)=>s+e.expected.bytes,0),base_eight_addresses:197,
    new_measured_repair_addresses:added.length,current_selected_modules:5,current_source_audit_review_addresses:15};
  cache.scope.target_source_audit=oldCache.scope.target_source_audit+2;
  cache.scope.target_reviews=oldCache.scope.target_reviews+1;
  cache.scope.complete_text_hash_checks=oldCache.scope.complete_text_hash_checks+added.length;
  ck("current source-audit summary36",cache.scope.target_source_audit===36);
  ck("current review summary18",cache.scope.target_reviews===18);
  ck("current complete-text summary168",cache.scope.complete_text_hash_checks===168);
  cache.preservation={...cache.preservation,base197_addresses_retained:true,current_sources_only:5,
    old93_provider_rows_unchanged:true,no_original_log_or_object_acquisition:true};
  files["GIT_ORIGIN_CACHE_MANIFEST.json"]=J(cache);
  files["PRECEDING_EIGHT_PARTIAL_ACCEPTANCES.json"]=input.outcome.text;
  files["PRECEDING_EIGHT_ACCESS_METADATA.json"]=input.access.text;
  files["PRECEDING_OUTCOME_BINDING.json"]=J({schema:"p196-five-preceding-eight-outcome-v1",
    actual_retirement:input.retirement,acceptances:{commit:input.outcome.commit,path:input.outcome.path,...H(input.outcome.text)},
    access_metadata:{commit:input.access.commit,path:input.access.path,...H(input.access.text)},
    accepted_three_not_rebuilt:oldScope.targets.slice(0,3).map(t=>t.module),fixed_provider_union_count:93,activation_base:null});
  const sourceDelta={schema:"p196-five-source-scope-delta-v1",baseline_core:baseline.source_core,
    baseline_read_at:input.retirement.sha,original_indices:[3,4,5,6,7],current_indices:[0,1,2,3,4],
    exact_repaired_source:clone(input.repair_source),source_repair_bytes_added:2,other_source_changes:0,audit_changes:0,
    source_api_authorities:targets.map(t=>({module:t.module,source_commit:t.source_origin_commit,source_path:t.source_origin_path,
      audit_commit:t.audit_origin_commit,audit_path:t.audit_origin_path,review:t.original_source_review})),
    full_endpoints:5,new_stages:15,providers:93,project_nodes:98,
    accepted_eight_three_imports_or_replays:0,added_cache_addresses:added};
  delete sourceDelta.exact_repaired_source.text;
  files["SOURCE_SCOPE_DELTA.json"]=J(sourceDelta);
  files["SOURCE_PREPARATION_READINESS.json"]=J({schema:"p196-five-source-data-readiness-v1",
    status:"SOURCES_AND_CACHE_PREPARED_RUNTIME_PENDING",actual_retirement:input.retirement.sha,
    actual_source_review_final:input.parent.sha,current_runtime_core:null,activation_base:null,
    selected_modules:5,full_endpoints:5,new_stages:15,providers:93,source_api_reviews_complete:true,
    source_review_schema_allowlist:input.allowed_source_schemas,opaque_payload_reads:0,original_log_reads:0});
  files["SOURCE_AUTHOR_CHECKS.json"]=J({schema:"p196-five-source-data-static-checks-v1",status:"PASS_STATIC_SOURCE_DATA_ONLY",
    checks_passed:checks.length,checks_failed:0,checks,new_lean_or_python_executions:0,original_log_or_object_reads:0,ref_mutations:0});
  const grafts=JSON.parse(files["ORIGINAL_GIT_BINDINGS.json"]).grafts.map(x=>({path:prefix+"/"+x.path,mode:"100644",type:"blob",sha:x.git_blob}));
  return {files,scope,cache,added_cache_addresses:added,grafts,cache_elements:cache.entries.map(e=>({
    path:e.cache_path,mode:e.expected.mode,type:e.expected.type,sha:e.expected.git_blob_sha1})),checks};
}
