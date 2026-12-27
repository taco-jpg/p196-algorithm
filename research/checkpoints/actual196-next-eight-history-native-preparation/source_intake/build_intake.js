function buildNextHistoryIntake(input, H) {
  const require=(v,m)=>{if(!v)throw new Error(m);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const clean=(v)=>JSON.parse(JSON.stringify(v));
  const pin=(r)=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
  const origin=(r)=>({commit:r.commit,path:r.path,...pin(r)});
  const json=(v)=>JSON.stringify(v,null,2)+"\n";
  const imports=(s)=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
  const map=(v,names,label)=>{
    if(Array.isArray(v)){require(v.length===names.length,label+" array length");return Object.fromEntries(names.map((n,i)=>[n,v[i]]));}
    require(v&&typeof v==="object"&&same(Object.keys(v).sort(),[...names].sort()),label+" endpoint keys");
    return clean(v);
  };
  const types=(s,ns,kind)=>{
    const r={}; const matches=[...s.matchAll(kind==="source"?/^theorem ([A-Za-z0-9_]+)\b/gm:/^example\b/gm)];
    for(let i=0;i<matches.length;i++){
      const m=matches[i],end=s.indexOf(":=",m.index+m[0].length);
      require(end>=0,"type terminator"); const name=kind==="source"?ns+"."+m[1]:String(i);
      require(!(name in r),"duplicate public endpoint");r[name]=s.slice(m.index+m[0].length,end);
    } return r;
  };
  const inherited=JSON.parse(input.intake["CANDIDATES.json"].text).targets;
  const v0r=JSON.parse(input.sources["v0:review"].text), or=JSON.parse(input.sources["oldest:review"].text);
  const appendBinding=JSON.parse(input.extension.v0_binding.text);
  const oldestAPI=JSON.parse(input.extension.oldest_api.text);
  const v0source={commit:input.added_source_paths.v0_current_source_origin.commit,path:appendBinding.original_source_path,...pin(input.extension.v0_current)};
  const added=[
    {role:"zero-branch-fourth-selection",module:v0r.module,endpoints:v0r.endpoints,source:v0source,audit:v0r.audit,
     genuine_review:{...origin(input.sources["v0:review"]),schema:v0r.schema,reviewer:v0r.reviewer,checks_passed:v0r.checks_passed,checks_failed:v0r.checks_failed,receipt_final:input.added_metadata[2].sha,receipt_final_tree:input.added_metadata[2].tree.sha},
     source_record:input.extension.v0_current,audit_record:input.sources["v0:audit"],review_record:input.sources["v0:review"],
     review_source:v0r.source,print_correction:{origin:origin(input.extension.v0_binding),file:"source-corrections/v0/CURRENT_SOURCE_BINDING.json",...appendBinding}},
    {role:"oldest-forward-fourths",module:or.module,endpoints:or.endpoints,source:{commit:or.source_origin,...or.source},audit:{commit:or.audit_origin,...or.audit},
     genuine_review:{...origin(input.sources["oldest:review"]),schema:or.schema,reviewer:or.reviewer,checks_passed:or.checks_passed,checks_failed:or.checks_failed,receipt_final:"6e00a50264d5fe5caacc2262ad2002f14c7b4bfb"},
     source_record:input.sources["oldest:source"],audit_record:input.extension.oldest_audit,review_record:input.sources["oldest:review"],review_source:{commit:or.source_origin,...or.source}}
  ];
  const all=inherited.map(t=>({...clean(t),source_record:input.sources["six:"+t.module+":source"],audit_record:input.sources["six:"+t.module+":audit"],review_record:input.sources["six:"+t.module+":review"],review_source:clean(t.source)}));
  all.splice(4,0,added[0]);all.push(added[1]);
  const files={},targets=[],inventories=[],reviews=[];
  for(const [index,t] of all.entries()){
    const r=JSON.parse(t.review_record.text),names=t.endpoints,short=t.module.split(".").at(-1);
    const source=t.source_record.text,audit=t.audit_record.text;
    const custom=r.schema==="p196-root95-oldest-forward-r1-genuine-review-v1";
    require(custom||r.schema==="p196-independent-source-api-review-v1","explicit source review schema");
    require(r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.checks_passed>0&&r.native_acceptance===false,"source review status");
    require(r.module===t.module&&same(r.endpoints,names),"source review selection");
    const rawPublic=map(r.raw_public_types,names,"raw public"),rawExpanded=map(r.raw_expanded_types,names,"raw audit");
    const orderedStandard=!custom&&Array.isArray(r.full_public_types);
    const declaredPublic=custom?null:map(r.full_public_types,names,"full public");
    const declaredExpanded=custom?null:map(r.full_expanded_types,names,"full audit");
    for(const n of names)if(!custom)require(declaredPublic[n]===(orderedStandard?rawPublic[n]:rawPublic[n].trim())&&declaredExpanded[n]===(orderedStandard?rawExpanded[n]:rawExpanded[n].trim()),"exact declared full-type representation");
    const publicTypes=Object.fromEntries(names.map(n=>[n,rawPublic[n].trim()]));
    const expandedTypes=Object.fromEntries(names.map(n=>[n,rawExpanded[n].trim()]));
    const rawSource=types(source,t.module,"source"),rawAudit0=types(audit,t.module,"audit");
    const rawAudit=Object.fromEntries(names.map((n,i)=>[n,rawAudit0[String(i)]]));
    require(Object.keys(rawSource).length===names.length&&Object.keys(rawAudit0).length===names.length,"complete public/audit counts");
    for(const name of names){
      require(rawPublic[name]===rawSource[name]&&rawExpanded[name]===rawAudit[name],"exact source/audit raw type");
      require(rawPublic[name]===rawExpanded[name]&&publicTypes[name]===rawSource[name].trim()&&expandedTypes[name]===rawAudit[name].trim(),"complete expanded type equality");
    }
    const args=custom?Object.fromEntries(oldestAPI.endpoints.map(e=>[e.name,e.caller_order])):map(r.argument_order,names,"argument order");
    for(const n of names) if(typeof args[n]==="string")args[n]=args[n].trim().split(/\s+/);
    const counts=map(r.explicit_argument_counts,names,"explicit counts");
    for(const n of names) require(Array.isArray(args[n])&&args[n].length===counts[n],"caller count");
    const sourceCommands=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
    const auditCommands=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
    require(sourceCommands.length===names.length&&same(auditCommands,names),"complete source/audit axiom commands");
    require(same(imports(audit),[t.module]),"audit only imports target");
    const ns=[...source.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),ends=[...source.matchAll(/^end (.+)$/gm)].map(m=>m[1]);
    require(same(ns,[t.module])&&same(ends,[t.module]),"single exact source namespace");
    const start=source.indexOf("namespace "+t.module+"\n"),end=source.lastIndexOf("end "+t.module);
    const resolved=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>{
      if(names.includes(m[1]))return m[1];
      require(/^[A-Za-z_][A-Za-z0-9_]*$/.test(m[1])&&start<m.index&&m.index<end,"bare command namespace");
      return t.module+"."+m[1];
    });
    require(same(resolved,names),"resolved commands equal endpoints");
    const currentSource=t.source, currentAudit=t.audit;
    for(const [role,record,expected] of [["source",t.source_record,currentSource],["audit",t.audit_record,currentAudit],["review",t.review_record,t.genuine_review]]){
      require(same(H(record.text),pin(expected)),"complete "+role+" body pin");
    }
    const reviewSource=clean(t.review_source),reviewAudit=clean(currentAudit);
    for(const [role,expected] of [["source",reviewSource],["audit",reviewAudit]]){
      const entry=r[role];require(entry.path===expected.path&&entry.bytes===expected.bytes&&entry.sha256===expected.sha256,"review "+role+" pin");
      const aliases=["git_blob","git_blob_sha1"].filter(k=>k in entry);
      require(aliases.length>0&&aliases.every(k=>entry[k]===expected.git_blob),"all declared Git aliases");
      if("commit" in entry)require(entry.commit===expected.commit,"entry origin");
      for(const key of [role+"_origin",role+"_origin_commit"]){if(key in r)require(r[key]===expected.commit,"top-level origin alias");}
    }
    if("reviewed_commit" in r)require(r.reviewed_commit===reviewSource.commit,"reviewed origin");
    if("source_snapshot" in r)require(r.source_snapshot===reviewSource.commit,"source snapshot alias");
    if(!custom){require(same(r.blockers,[])&&r.full_expanded_audit_matches_public_type_byte_for_byte===true,"standard genuine contract");}
    if(t.print_correction){
      const p=t.print_correction;
      require(p.original_source_commit===reviewSource.commit&&same(p.original_source_pin,pin(reviewSource))&&same(p.current_source_pin,pin(currentSource)),"print source pins");
      require(source===input.sources["v0:source"].text+p.appended_literal_text,"exact append inverse");
      require(same(H(input.sources["v0:source"].text),pin(reviewSource)),"entire original source preserved");
      require(p.appended_literal_text==="\n"+names.map(n=>"#print axioms "+n+"\n").join(""),"only two selected print commands");
    }
    const sourceFile="sources/"+short+".lean.txt",auditFile="sources/ImportedAudit"+(index+1)+".lean.txt",reviewFile="source-reviews/"+short+"/COMBINED_REVIEW.json";
    files[sourceFile]=source;files[auditFile]=audit;files[reviewFile]=t.review_record.text;
    const target={index,role:t.role,module:t.module,endpoints:clean(names),source:clean(currentSource),audit:clean(currentAudit),
      original_audit_authority:clean(t.original_audit_authority??currentAudit),source_file:sourceFile,audit_file:auditFile,review_file:reviewFile,
      genuine_review:clean(t.genuine_review),reviewed_source:reviewSource,source_print_correction:t.print_correction??null,
      imports:imports(source),full_type_count:names.length,argument_order:args,explicit_argument_counts:counts,
      source_axiom_commands:sourceCommands,audit_axiom_commands:auditCommands,source_axiom_namespace:t.module,
      source_axiom_resolved_endpoints:resolved,source_native_status:"UNCOMPILED_CURRENT_SOURCE",native_acceptance:false};
    targets.push(target);
    inventories.push({module:t.module,endpoints:clean(names),full_public_types:publicTypes,full_expanded_types:expandedTypes,
      raw_public_types:rawPublic,raw_expanded_types:rawExpanded,argument_order:args,explicit_argument_counts:counts});
    reviews.push({module:t.module,schema:r.schema,representation:custom?"root95-ordered-raw-arrays":Array.isArray(r.full_public_types)?"standard-ordered-arrays-raw":"standard-endpoint-maps-trimmed",
      report_origin:origin(t.review_record),reviewed_source:reviewSource,reviewed_audit:reviewAudit,
      current_source:clean(currentSource),current_audit:clean(currentAudit),print_correction:t.print_correction??null,
      source_origin_aliases:Object.fromEntries(["source_origin","source_origin_commit","source_snapshot","reviewed_commit"].filter(k=>k in r).map(k=>[k,r[k]])),
      audit_origin_aliases:Object.fromEntries(["audit_origin","audit_origin_commit"].filter(k=>k in r).map(k=>[k,r[k]])),
      custom_qualification:custom?"Current genuine report binds source022d and auditad5; the retained author API has historical ad5 source_origin and is used only for the exact caller vector, checked against current type/audit.":null,
      original_checks_passed:r.checks_passed,original_checks_failed:r.checks_failed,current_native_approval:false});
  }
  const unionText=input.intake["PROSPECTIVE_PROVIDER_UNION.json"].text,union=JSON.parse(unionText);
  const providers=union.providers,providerNames=providers.map(p=>p.module);
  require(providers.length===114&&new Set(providerNames).size===114,"114 exact accepted providers");
  require(targets.length===8&&targets.reduce((n,t)=>n+t.endpoints.length,0)===11,"8 modules and11 endpoints");
  const seen=new Set(),edges={},missing=[];
  for(const p of providers.concat(targets)){
    const deps=p.imports.filter(s=>s.startsWith("P196."));edges[p.module]=deps;
    for(const dep of deps)if(!seen.has(dep))missing.push({module:p.module,dependency:dep});
    require(!seen.has(p.module),"duplicate old/new module");seen.add(p.module);
  }
  require(missing.length===0&&seen.size===122,"complete ordered122 DAG");
  require(providerNames.every(p=>!targets.some(t=>t.module===p)),"accepted providers never selected for rebuild");
  files["CANDIDATES.json"]=json({schema:"p196-next-eight-source-intake-v1",status:"FIXED_SOURCES_RECEIVING_PENDING",
    inherited_six_final:input.publication_parent.sha,targets,source_module_count:8,full_endpoint_count:11,new_native_stages:24,
    old_provider_count:114,total_project_count:122,activation_base:null,runtime_source_commit:null,current_control_reviews:null,native_acceptance:false});
  files["FULL_TYPE_INVENTORY.json"]=json({schema:"p196-next-eight-full-type-inventory-v1",new_module_count:8,new_endpoint_count:11,modules:inventories});
  files["SOURCE_REVIEW_BINDINGS.json"]=json({schema:"p196-next-eight-source-review-bindings-v1",rows:reviews,
    current_control_approval:false,mathematical_reviews_reexecuted:false,oldest_author_api_origin_qualification:reviews.at(-1).custom_qualification});
  files["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]=json({schema:"p196-next-eight-source-review-schema-allowlist-v1",
    allowed:["p196-independent-source-api-review-v1","p196-root95-oldest-forward-r1-genuine-review-v1"],
    per_module:Object.fromEntries(reviews.map(r=>[r.module,r.schema])),representation_per_module:Object.fromEntries(reviews.map(r=>[r.module,r.representation]))});
  files["PROSPECTIVE_PROVIDER_UNION.json"]=unionText;
  const pending=JSON.parse(input.intake["PROSPECTIVE_CLOSURE.json"].text).pending_received_object_transports;
  files["PROSPECTIVE_CLOSURE.json"]=json({schema:"p196-next-eight-prospective-project-closure-v1",status:"SOURCE_CLOSURE_COMPLETE_TRANSPORT_PENDING",
    base104_count:104,additional_accepted_count:10,computed_provider_count:114,computed_provider_source_object_files:228,
    proposed_module_count:8,proposed_full_endpoint_count:11,proposed_native_stage_count:24,computed_project_node_count:122,
    standard_modules:union.standard_modules,project_order:providerNames.concat(targets.map(t=>t.module)),project_edges:edges,
    pending_received_object_transports:pending,unresolved_imports:missing,frozen_native_scope:null,activation_base:null});
  files["RECEIVING_REQUIREMENTS.json"]=input.intake["RECEIVING_REQUIREMENTS.json"].text;
  files["ACCEPTED_PROVIDER_EXTENSION.json"]=input.intake["ACCEPTED_PROVIDER_EXTENSION.json"].text;
  files["EXISTING_THREE_TRANSPORT_MAP.json"]=input.extension.existing3_map.text;
  files["source-corrections/v0/CURRENT_SOURCE_BINDING.json"]=input.extension.v0_binding.text;
  files["source-corrections/v0/PUBLICATION_READBACK.json"]=input.extension.v0_receipt.text;
  files["source-corrections/v0/ORIGINAL_SOURCE.lean.txt"]=input.sources["v0:source"].text;
  files["source-corrections/oldest-forward/AUTHOR_API_HISTORICAL_ORIGIN.json"]=input.extension.oldest_api.text;
  files["RECEIVER_INTERFACE.json"]=json({schema:"p196-next-eight-receiver-interface-v1",core:input.receiver.core,author_final:input.receiver.final,
    prefix:input.receiver.prefix,output_prefix:input.receiver.output_prefix,workflow_path:input.receiver.workflow_path,
    fixed_bundles:2,fixed_providers:6,original_full_endpoints:8,original_members:48,descriptor_schema:"p196-verified-original-modules-receiving-v2",
    expected_cache_addresses:50,actual_group_descriptors:null,actual_member_origins:null,original_requests_authorized_here:0,
    original_terminal_or_parser_requests:0,archive_or_object_body_reads:0,current_runtime_approval:false});
  files["RESTORATION_DESIGN.json"]=json({schema:"p196-next-eight-restoration-design-v1",
    baseline:{commit:"fee4c03eaaafd5f37adf4ff46402364a8a9239e5",prefix:"research/checkpoints/actual196-five-composition-union104-native-preparation"},
    literal_base_pipeline:[91,94,98,104],new_context_counts:[110,111,114],provider_order:providerNames,
    new_six:{installer:"restore_received_history6.py",plan:"EXTRA_RECEIVED_HISTORY6_PLAN.json",base104:104,complete:110,actual_transport:null},
    received174:{installer:"restore_received_git1.py",plan:"EXTRA_RECEIVED_GIT1_PLAN.json",literal_local_boundary:[94,95],current_context_after_merge:111,
      qualification:"The unchanged installer consumes the exact already verified94 subset. Its one returned row is merged into the complete110 context;95 is its local certificate only."},
    existing_three:{installer:"restore_existing_history3.py",plan:"EXTRA_EXISTING_HISTORY3_PLAN.json",before:111,after:114,
      exact_routes:JSON.parse(input.extension.existing3_map.text).modules.map(m=>({module:m.module,transport_kind:m.transport_kind,source:m.source,object:m.object,trace:m.trace,accepted_key:m.accepted_key}))},
    proof_resource_limits_unchanged:true,actual_native_preparation_complete:false,original_requests:0,accepted_proof_replays:0});
  files["READINESS.json"]=json({schema:"p196-next-eight-readiness-v1",status:"SOURCE_FROZEN_RECEIVING_AND_RUNTIME_PENDING",
    source_module_count:8,full_endpoint_count:11,stage_count:24,provider_count:114,project_count:122,
    source_api_authorities_exact:true,v0_print_only_delta_exact:true,source_intake_parent:input.publication_parent.sha,
    actual_receiver_carriers:null,current_runtime_core:null,root_control_review:null,independent_control_review:null,
    activation_base:null,activation_commit:null,workflow_installed:false,native_processes:0,original_requests:0,accepted_proof_replays:0,ref_mutations:0});
  return {files,targets,types:inventories,source_reviews:reviews,provider_order:providerNames};
}
