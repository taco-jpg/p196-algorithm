"use strict";
function checkCurrentSevenParserSource(I,H){
  "use strict";
  const checks=[],memo=new Map(),hash=s=>{if(!memo.has(s))memo.set(s,H(s));return memo.get(s);};
  const normalize=v=>Array.isArray(v)?v.map(normalize):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,normalize(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
  const ok=(name,pass,detail)=>{const r={name,pass:pass===true};if(detail!==undefined)r.detail=detail;checks.push(r);return r.pass;};
  const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const refs=Object.fromEntries(I.references.map(r=>[r.id,r]));
  const text=id=>{if(!refs[id]||typeof refs[id].text!=="string")throw Error("Missing complete reference "+id);return refs[id].text;};
  const json=id=>JSON.parse(text(id)),file=p=>text(I.file_references[p]),jfile=p=>JSON.parse(file(p)),bound=p=>json(I.binding_references[p]);
  const positions=(s,q)=>{const a=[];for(let i=0;(i=s.indexOf(q,i))!==-1;i+=q.length)a.push(i);return a;};
  const source="d30dc91c6c7aeb4673cbb50009b01240cf5202a0",binding="ce38492c09bf832b37e467fd0fc3d40fdedb9d7f",runtime="eeb7d60a4e71490993578d32ebf95154a8841953",runtimeBinding="f8a5d024c967c0714ab4e01d6f359b2b9b2da455";
  const genericPin={bytes:25151,sha256:"5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5",git_blob:"30c6a501955854458c77529902222c84b7fa877c"};
  const counts={modules:7,endpoints:16,native_stages:21,retained_providers:133,prospective_modules:140};
  ok("complete_reference_ids_unique",new Set(I.references.map(r=>r.id)).size===I.references.length);
  for(const r of I.references)ok("whole_reference_pin:"+r.id,eq(hash(r.text),pin(r))&&r.whole_read===true);
  ok("source_and_binding_identity",I.source_core===source&&I.binding_core===binding);
  const b=bound("ACTUAL_PARSER_BINDING.json"),c=bound("PARSER_CONTRACT.json"),api=bound("API_BINDINGS.json"),s=file("native_transcript_parser.cjs"),baseline=text("baseline_parser"),delta=jfile("PROGRAM_DELTA.json"),fixed=jfile("STATIC_INPUTS.json"),oldFixed=json("baseline_static");
  ok("actual_source_commit_tree_parent",I.actual_source_commit.sha===source&&I.actual_source_commit.tree.sha==="bb9023ea07666fa4920877e1891baa78f04595e2"&&eq(I.actual_source_commit.parents.map(x=>x.sha),[runtimeBinding]));
  ok("actual_binding_sole_parent",I.actual_binding_commit.sha===binding&&eq(I.actual_binding_commit.parents.map(x=>x.sha),[source]));
  ok("binding_source_identity",b.source_commit===source&&b.source_tree===I.actual_source_commit.tree.sha&&b.source_parent===runtimeBinding&&b.source_prefix===I.prefix&&b.runtime_core===runtime&&b.runtime_binding===runtimeBinding);
  for(let n=0;n<3;n++)ok("actual_source_path_tree:"+n,eq(json("actual_core_path_"+n),b.actual_path_chain[n]));
  const pathParts=I.prefix.split("/");
  ok("source_path_root",b.actual_path_chain[0].sha===I.actual_source_commit.tree.sha);
  for(let n=0;n<3;n++){const tree=b.actual_path_chain[n],entry=tree.tree.find(x=>x.path===pathParts[n]);ok("source_path_link:"+pathParts[n],!!entry&&entry.type==="tree"&&entry.sha===(n===2?b.source_preparation_tree:b.actual_path_chain[n+1].sha));}
  ok("actual_source_preparation_tree",eq(I.actual_source_tree,b.actual_subtree)&&I.actual_source_tree.sha===b.source_preparation_tree&&I.actual_source_tree.truncated===false);
  for(const [p,r]of Object.entries(b.core_files)){const leaf=I.actual_source_tree.tree.find(x=>x.path===p);ok("current_core_leaf_and_whole_text:"+p,!!leaf&&leaf.type==="blob"&&leaf.sha===r.git_blob&&leaf.size===r.bytes&&eq(hash(file(p)),pin(r))&&r.path===I.prefix+"/"+p);}
  ok("exact_eleven_core_files",Object.keys(b.core_files).length===11&&Object.keys(I.file_references).length===11);
  const finalCommit=json("author_final_commit"),authorCommit=json("actual_author_commit"),authorReceipt=json("author_receipt"),authorReport=json("author_report"),finalTree=json("author_prep_tree");
  ok("actual_author_lineage",finalCommit.sha===I.author_final&&eq(finalCommit.parents.map(x=>x.sha),[authorCommit.sha])&&eq(authorCommit.parents.map(x=>x.sha),[binding]));
  ok("author_final_tree_identity",finalCommit.tree.sha==="6a260cfb909e665ee14d80352dc47c899924db28"&&finalTree.sha==="31ee31b114e3742be7902c2d00f697e284072718"&&finalTree.truncated===false);
  for(const p of Object.keys(I.file_references)){const leaf=finalTree.tree.find(x=>x.path===p);ok("current_source_unchanged_in_author_final:"+p,!!leaf&&leaf.sha===hash(file(p)).git_blob&&leaf.size===hash(file(p)).bytes);}
  for(const p of Object.keys(I.binding_references)){const leaf=finalTree.tree.find(x=>x.path==="binding/"+p);ok("binding_unchanged_in_author_final:"+p,!!leaf&&leaf.sha===hash(text(I.binding_references[p])).git_blob);}
  for(const [id,p]of [["author_report","author_checks/AUTHOR_REPORT.json"],["author_receipt","author_checks/PUBLICATION_READBACK.json"],["author_manifest","author_checks/INPUTS_MANIFEST.json"]]){const leaf=finalTree.tree.find(x=>x.path===p);ok("author_document_actual_leaf:"+id,!!leaf&&leaf.sha===hash(text(id)).git_blob&&leaf.size===hash(text(id)).bytes);}
  ok("author_source_count_attributed_only",authorReport.source_core===source&&authorReport.binding===binding&&authorReport.source_checks_passed===428&&authorReport.source_checks_failed===0&&authorReport.parser_function_evaluations===0&&authorReceipt.source_changed_after_d30===false);
  ok("bound_contract_source_and_runtime",c.parser_core===source&&c.runtime_core===runtime&&c.runtime_binding===runtimeBinding&&c.source_identity_binding_pending===false);
  const unbound=jfile("PARSER_CONTRACT.json"),expectedContract=JSON.parse(JSON.stringify(unbound));expectedContract.status="CURRENT_PARSER_SOURCE_BOUND_INDEPENDENT_REVIEW_PENDING";expectedContract.parser_core=source;expectedContract.source_identity_binding_pending=false;
  ok("contract_binding_exact_documentary_fields",eq(c,expectedContract));
  const unboundApi=jfile("API_BINDINGS.json"),expectedApi=JSON.parse(JSON.stringify(unboundApi));expectedApi.status="CURRENT_PARSER_AND_NATIVE_SOURCE_IDENTITIES_BOUND";expectedApi.source_core=source;
  ok("api_binding_exact_documentary_fields",eq(api,expectedApi));
  ok("binding_does_not_evaluate_or_change_source",b.source_changed_by_binding===false&&b.parser_function_evaluations===0&&b.actual_original_identity===null&&b.independent_parser_approval===false);
  ok("program_frame_count",delta.frames.length===10&&delta.frames.reduce((n,r)=>n+r.count,0)===20);
  let forward=baseline;
  for(let n=0;n<delta.frames.length;n++){const r=delta.frames[n],at=positions(forward,r.before);ok("program_frame_positions:"+n,eq(at,r.positions_before)&&at.length===r.count);forward=forward.split(r.before).join(r.after);}
  ok("whole_program_forward_exact",forward===s);
  let inverse=s;
  for(let n=delta.frames.length-1;n>=0;n--){const r=delta.frames[n],at=positions(inverse,r.after);ok("program_frame_inverse_count:"+n,at.length===r.count);inverse=inverse.split(r.after).join(r.before);}
  ok("whole_program_inverse_exact",inverse===baseline);
  const start=s.indexOf("/* Fixed seven remaining return-frontier modules"),oldStart=baseline.indexOf("/* Fixed upper867/b30f/c1");
  const generic=s.slice(0,start-2),oldGeneric=baseline.slice(0,oldStart-2);
  ok("generic_25151_complete_literal",generic===oldGeneric&&eq(hash(generic),genericPin));
  ok("generic_two_lf_separators_literal",s.slice(start-2,start)==="\n\n"&&baseline.slice(oldStart-2,oldStart)==="\n\n");
  ok("generic_pin_all_contracts",eq(c.baseline.generic_pin,genericPin)&&eq(api.generic_pin,genericPin)&&eq(b.generic_pin,genericPin)&&eq(delta.generic_prefix_pin,genericPin));
  ok("parser_and_static_full_pins",eq(hash(s),c.current_parser_pin)&&eq(hash(file("STATIC_INPUTS.json")),c.current_static_pin)&&eq(pin(b.parser),hash(s))&&eq(pin(b.static_packet),hash(file("STATIC_INPUTS.json"))));
  ok("ten_frames_do_not_touch_generic",delta.frames.every(r=>r.positions_before.every(i=>i>=25153)));
  const wrapper=s.slice(start);
  const staticPinMatch=wrapper.match(/const NEXT_SEVEN_RETURN_FRONTIER_STATIC_PIN = (\{[^\n]+\});/);
  const basePinMatch=wrapper.match(/const NEXT_SEVEN_RETURN_FRONTIER_BASELINE_PIN = (\{[^\n]+\});/);
  ok("compiled_static_pin",!!staticPinMatch&&eq(JSON.parse(staticPinMatch[1]),hash(file("STATIC_INPUTS.json"))));
  ok("compiled_generic_pin",!!basePinMatch&&eq(JSON.parse(basePinMatch[1]),genericPin));
  ok("exact_eleven_static_replacements",delta.static_property_replacements.length===11&&new Set(delta.static_property_replacements.map(x=>x.property)).size===11);
  const sf=JSON.parse(JSON.stringify(oldFixed));
  for(const r of delta.static_property_replacements){ok("static_property_before:"+r.property,eq(sf[r.property],r.before));sf[r.property]=r.after;}
  ok("whole_static_forward_exact",JSON.stringify(sf,null,2)+"\n"===file("STATIC_INPUTS.json"));
  const si=JSON.parse(JSON.stringify(fixed));
  for(const r of [...delta.static_property_replacements].reverse()){ok("static_property_after:"+r.property,eq(si[r.property],r.after));si[r.property]=r.before;}
  ok("whole_static_inverse_exact",JSON.stringify(si,null,2)+"\n"===text("baseline_static"));
  const unchangedStatic=Object.keys(oldFixed).filter(k=>!delta.static_property_replacements.some(r=>r.property===k));
  for(const key of unchangedStatic)ok("unchanged_static_property:"+key,eq(fixed[key],oldFixed[key]));
  ok("fixed_scope_and_schemas",eq(fixed.fixed_counts,counts)&&eq(c.scope,counts)&&eq(api.scope,counts)&&eq(b.fixed_scope,counts)&&fixed.source_core===runtime&&fixed.source_prefix===I.runtime_prefix&&fixed.schema===c.static_schema);
  ok("current_runtime_controller_pin",eq(fixed.controller_pin,hash(text("runtime_controller"))));
  ok("current_runtime_scope_complete",eq(fixed.scope_template,json("runtime_scope")));
  ok("current_runtime_type_inventory_complete",eq(fixed.fullTypes,json("runtime_types"))&&eq(api.full_type_inventory,fixed.fullTypes));
  ok("current_provider_union_pin",eq(fixed.provider_union_pin,hash(text("runtime_union")))&&eq(pin(c.current_received_provider_union),hash(text("runtime_union"))));
  const scope=fixed.scope_template;
  ok("seven_sixteen_twentyone_actual133",scope.targets.length===7&&scope.new_module_count===7&&scope.new_endpoint_count===16&&scope.new_native_stages===21&&scope.provider_union_count===133&&scope.portable_provider_ready_count===133);
  ok("all_selected_source_authorities_exact",eq(api.source_authorities,jfile("SOURCE_AUTHORITY.json").targets));
  ok("new_admitted_provider_not_a_target",scope.targets.every(t=>!t.module.endsWith(".ZeroArmIncomingObstructions")));
  ok("seven_modules_type_order",eq(scope.targets.map(t=>t.module),fixed.fullTypes.modules.map(t=>t.module)));
  ok("all_endpoint_count16",fixed.fullTypes.modules.reduce((n,t)=>n+t.endpoints.length,0)===16&&fixed.fullTypes.new_endpoint_count===16);
  const union=json("runtime_union"),oldUnion=json("baseline_union"),admission=json("custody_admission"),descriptor=json("custody_descriptor"),batch=json("custody_batch");
  ok("actual133_union_counts",union.provider_count===133&&union.ready_provider_count===133&&union.providers.length===133&&union.root_custody_admission_confirmed===true);
  ok("all132_provider_rows_literal",eq(union.providers.slice(0,132),oldUnion.providers)&&eq(union.order.slice(0,132),oldUnion.order));
  const expectedObjects=Object.fromEntries(union.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]));
  ok("all133_complete_object_map",eq(fixed.expectedOldObjects,expectedObjects)&&Object.keys(fixed.expectedOldObjects).length===133);
  for(const p of oldUnion.providers)ok("retained_object_literal:"+p.module,eq(fixed.expectedOldObjects[p.module],oldFixed.expectedOldObjects[p.module]));
  const last=union.providers[132],newModule="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions";
  ok("provider133_exact_module",last.module===newModule&&union.order[132]===newModule&&last.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
  ok("provider133_actual_object",eq(last.object,admission.object_origin)&&last.object.bytes===1370544&&last.object.git_blob==="d6786e2d724606d29b80e77a796549531caa4359"&&last.object.sha256==="988ebf0efa866bf4b5ea5918a54901139142c9c0cdb68eba4aa6a044d7a36148");
  ok("provider133_admission_counts",admission.status==="ROOT_ADMITTED_RECEIVED_PROVIDER133"&&admission.previous_provider_count===132&&admission.retained_provider_count===133&&admission.new_provider_count===1&&admission.admitted_module===newModule);
  ok("provider133_actual_descriptor",eq(pin(last.descriptor_origin),hash(text("custody_descriptor")))&&last.descriptor_origin.commit===refs.custody_descriptor.commit&&descriptor.status==="VERIFIED"&&descriptor.historical_context_provider_count===132);
  ok("provider133_batch",batch.status==="VERIFIED"&&batch.selected_module_count===1&&batch.full_endpoint_count===5&&batch.selected_member_count===10&&eq(batch.module_order,[newModule]));
  ok("provider133_explicit_import_only",last.accepted_proof_replay_allowed===false&&union.accepted_module_rebuilds===0&&union.accepted_module_replays===0&&union.restoration_executed===false);
  ok("full_api_four_maps_per_module",fixed.fullTypes.modules.every(m=>["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>eq(Object.keys(m[k]),m.endpoints))));
  for(let n=0;n<scope.targets.length;n++){
    const t=scope.targets[n],short=t.module.split(".").pop(),typ=fixed.fullTypes.modules[n],authority=api.source_authorities[n];
    const srcPath="sources/"+short+".lean.txt",auditPath="sources/ImportedAudit"+(n+1)+".lean.txt",reportPath="source-reviews/"+short+"/COMBINED_REVIEW.json",apiPath="source-api/"+short+"/API_BINDINGS.json";
    const src=text(I.target_file_references[srcPath]),audit=text(I.target_file_references[auditPath]),g=json(I.target_file_references[reportPath]),ta=json(I.target_file_references[apiPath]);
    for(const [p,body]of [[srcPath,src],[auditPath,audit],[reportPath,text(I.target_file_references[reportPath])],[apiPath,text(I.target_file_references[apiPath])]]){const leaf=I.actual_runtime_source_tree.tree.find(x=>x.path===p);ok("actual_runtime_target_leaf:"+p,!!leaf&&leaf.sha===hash(body).git_blob&&leaf.size===hash(body).bytes);}
    ok("module_source_origin:"+short,authority.source.commit===t.source_origin_commit&&authority.source.path===t.source_origin_path&&eq(pin(authority.source),hash(src))&&t.source_git_blob===hash(src).git_blob);
    ok("module_audit_origin:"+short,authority.audit.commit===t.audit_origin_commit&&authority.audit.path===t.audit_origin_path&&eq(pin(authority.audit),hash(audit))&&t.audit_git_blob===hash(audit).git_blob);
    ok("module_genuine_origin:"+short,authority.genuine.commit===t.original_source_review.commit&&authority.genuine.path===t.original_source_review.path&&eq(pin(authority.genuine),hash(text(I.target_file_references[reportPath]))));
    ok("module_source_review_native_pending:"+short,g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.checks_failed===0&&g.source_origin===t.source_origin_commit&&g.audit_origin===t.audit_origin_commit);
    ok("module_api_counts:"+short,t.explicit_imported_types===t.endpoints.length&&ta.explicit_imported_types===t.endpoints.length&&g.explicit_imported_types===t.endpoints.length&&eq(t.endpoints,typ.endpoints));
    const examples=[...audit.matchAll(/^example\b/gm)].map((m,i,a)=>{const begin=m.index+m[0].length,end=audit.indexOf(":=",begin),stop=i+1<a.length?a[i+1].index:audit.length;return{raw:audit.slice(begin,end),body:audit.slice(end+2,stop).split(/\n(?:end |#print )/)[0].trim()};});
    ok("all_expanded_audit_examples:"+short,examples.length===t.endpoints.length);
    for(let q=0;q<t.endpoints.length;q++){
      const ep=t.endpoints[q],name=ep.split(".").pop(),match=new RegExp("^theorem "+name+"(?=\\\\s|:)","m");
      const decl=new RegExp("^theorem "+name+"(?=\\s|:)","m").exec(src);
      const raw=decl?src.slice(decl.index+decl[0].length,src.indexOf(":=",decl.index+decl[0].length)):null;
      ok("literal_public_type:"+ep,raw===typ.raw_public_types[ep]&&raw?.trim()===typ.full_public_types[ep]);
      ok("literal_expanded_audit_type:"+ep,examples[q]?.raw===typ.raw_expanded_types[ep]&&examples[q]?.raw.trim()===typ.full_expanded_types[ep]&&typ.full_public_types[ep]===typ.full_expanded_types[ep]);
      for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ok("genuine_and_api_"+k+":"+ep,typ[k][ep]===g[k]?.[ep]&&typ[k][ep]===ta[k]?.[ep]);
      const caller=examples[q]?.body.replace(/^by\s+exact\s+/, "").split(/\s+/);
      ok("complete_caller_order:"+ep,caller?.[0]===ep&&eq(caller.slice(1),typ.argument_order[ep])&&caller.length-1===typ.explicit_argument_counts[ep]&&eq(typ.argument_order[ep],t.argument_order[ep]));
      ok("complete_source_audit_prints:"+ep,authority.source_axiom_commands.includes(ep)&&authority.audit_axiom_commands.includes(ep)&&audit.includes("#print axioms "+ep));
    }
    const imports=[...src.matchAll(/^import ([^\n\r]+)/gm)].map(x=>x[1]);
    ok("module_imports_exact:"+short,eq(imports,t.imports)&&eq(imports,authority.imports));
  }
  const workflow=text("runtime_workflow");
  ok("workflow_name_exact",workflow.includes("name: "+fixed.expected_workflow_name+"\n"));
  ok("workflow_path_and_job",fixed.expected_workflow_path===".github/workflows/research-serotine95-next-history.yml"&&fixed.expected_job_name==="standalone"&&workflow.includes("  standalone:"));
  for(const [role,name]of Object.entries(fixed.expected_step_names))ok("workflow_current_step:"+role,workflow.includes("name: "+name+"\n")&&positions(workflow,"name: "+name+"\n").length===1);
  const ctl=text("runtime_controller"),stageAt=ctl.indexOf("    def stage("),nextMethod=ctl.slice(stageAt+1).search(/\n    def /),stage=ctl.slice(stageAt,nextMethod<0?ctl.length:stageAt+1+nextMethod+1);
  ok("strict_stage_complete5290",eq(hash(stage),fixed.native_stage_pin));
  ok("five_freeze_fields_literal",eq(fixed.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&eq(c.freeze_fields,fixed.freeze_fields));
  ok("bounded_original_and_marker_limits",eq(fixed.parser_limits,{max_log_bytes:33554432,max_marker_bytes:1048576})&&eq(c.limits,fixed.parser_limits));
  const futureTemplate=jfile("ORIGINAL_INPUT_TEMPLATE.json");
  ok("future_input_identity_unset",c.actual_future_identity===null&&api.actual_future_identity===null&&futureTemplate.schema===c.input_schema&&["log","terminalPin","terminalOrigin","terminalCommit","originalMetadata","scope"].every(k=>futureTemplate[k]===null)&&eq(futureTemplate.identity,{head:null,run_id:null,job_id:null,run_attempt:null}));
  const guards=[
    ["static_hash_precedes_parse",'!H.eq(pin(staticText), NEXT_SEVEN_RETURN_FRONTIER_STATIC_PIN)','fixed = H.parseRecord(staticText).value'],
    ["fail_closed_before_generic",'if (checks.some(row => !row.pass)) throw Error("Current static/original binding checks failed")','base = verifyNativeTranscript({'],
    ["global_validation_before_authority",'const valid = failures.length === 0 && base?.transcript_valid === true','const verifiedNames = valid ? base.verified_accepted_modules : []'],
    ["authoritative_acceptance_gate",'const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : []','const authority = accepted.map(record =>'],
    ["native_events_require_preflight_restore",'nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare))','base = verifyNativeTranscript({']
  ];
  for(const [name,a,z]of guards)ok("ordered_guard:"+name,wrapper.includes(a)&&wrapper.includes(z)&&wrapper.indexOf(a)<wrapper.indexOf(z));
  const literalGuards={
    terminal_pin_exact:'{bytes:terminal.bytes,sha256:terminal.sha256}',
    terminal_origin_blob:'suppliedOrigin.git_blob === terminal.git_blob',
    terminal_commit_tree:'suppliedCommit.tree.sha === suppliedOrigin?.tree',
    frozen_scope:'scope.source_commit === fixed.source_core && H.hex(scope.activation_base,40)',
    scope_full_inverse:'H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template))',
    distinct_controls:'scope.root_control_review.path !== scope.independent_control_review.path',
    workflow_order:'native.number < collect.number',
    native_marker_bound:'U.utf8encode(line).length <= fixed.parser_limits.max_marker_bytes',
    bundle_unique:'bundleLines.length <= 1',
    bundle_fields:'H.eq(H.keys(value), ["bytes","mode","sha256"])',
    native_success_count:'base.verified_accepted_modules.length === 7 && base.native_stage_count === 21',
    failed_stage_native_step:'["failure","cancelled","timed_out"].includes(native.conclusion)',
    complete_success:'cleanStep(collect) && bundle !== null',
    catch_reject:'check("current_parser_rejected_input", false, String(error?.message || error))',
    accepted_count_current:'all_selected_modules_admitted:valid && accepted.length === 7',
    partial_qualified:'partial_acceptance_verified:valid && accepted.length > 0 && !full',
    rejected_partition:'partition:valid ? base.partition : null',
    historical_markers_diagnostic:'reported_accepted_markers:base?.accepted || []',
    received_carrier_pending:'terminal_origin:suppliedOrigin, received_carrier:null',
    no_custody_promotion:'retained_provider_count:133, provider_retention_performed:false',
    no_native_actions:'native_processes:0, accepted_proof_replays:0, ref_mutations:0',
    no_p196_claim:'original196_status:"UNRESOLVED; this parser does not prove or disprove P196."'
  };
  for(const [name,fragment]of Object.entries(literalGuards))ok("literal_current_guard:"+name,wrapper.includes(fragment));
  ok("one_generic_callsite",positions(wrapper,"base = verifyNativeTranscript(").length===1);
  ok("wrapper_purity",!/\brequire\s*\(|\beval\s*\(|\bnew\s+Function\b|\bfetch\s*\(|child_process|readFileSync|writeFileSync|execSync|spawnSync/.test(wrapper));
  ok("current_export_only",wrapper.trim().endsWith("module.exports = {\n  verifyNextSevenReturnFrontierNativeTranscript,\n  NEXT_SEVEN_RETURN_FRONTIER_STATIC_PIN,\n  NEXT_SEVEN_RETURN_FRONTIER_BASELINE_PIN\n};"));
  ok("exact_current_schema_tokens",wrapper.includes(c.input_schema)&&wrapper.includes(c.result_schema)&&wrapper.includes(c.wrapper_schema)&&wrapper.includes(c.static_schema));
  ok("terminal_pin_contract_excludes_git_blob",eq(c.input_fields.terminalPin.exact_keys,["bytes","sha256"])&&c.input_fields.terminalPin.git_blob_permitted===false);
  ok("external_original_latch_disclosed",c.one_shot_authority.includes("external one-shot latch")&&wrapper.includes("This pure function cannot independently enforce"));
  ok("prior_review_reused_without_execution",json("baseline_genuine").schema==="p196-independent-original-parser-source-review-v1"&&json("baseline_genuine").status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&json("baseline_genuine").source_commit==="d84b9de05a0011d6d9d7dc1f219fe4dffea0e44d");
  ok("actual_d84b_author_corrected",json("baseline_author").author==="Serotine95 /root"&&jfile("PROVENANCE_CORRECTION.json").actual_author==="Serotine95 /root");
  ok("current_parser_author_distinct",c.parser_author==="Native117 /root/native117_retry"&&c.runtime_author==="Serotine134 /root/verification_access");
  ok("zero_action_boundary",Object.values(I.zero_actions).every(x=>x===0));
  return{schema:"p196-serotine134-seven-parser-independent-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",source_core:source,binding_core:binding,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,parser_function_evaluations:0,actual_parser_invocations:0,synthetic_parser_invocations:0,original_requests:0,archive_requests:0,native_invocations:0,opaque_body_reads:0,qualification:"Current source, metadata and complete API comparisons only; no candidate parser or prior suite executed."};
}
module.exports={checkCurrentSevenParserSource};
