function reviewZeroTenFourth212(I,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),copy=x=>JSON.parse(JSON.stringify(x));
 const ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const obj=k=>JSON.parse(I[k].raw),T=obj("template"),M=obj("manifest"),IDs=obj("identities"),C=obj("closure"),D=obj("delta"),A=obj("admission"),P=obj("addon"),Inst=obj("installation"),Specs=obj("inputs");
 const oldM=obj("old_manifest"),oldIDs=obj("old_identities"),oldC=obj("old_closure"),oldT=obj("old_template");
 const parseLoad=(raw,name)=>{const line=raw.split("\n").find(x=>x.startsWith(name+" = json.loads("));if(!line)throw Error("Missing JSON constant "+name);return JSON.parse(JSON.parse(line.slice((name+" = json.loads(").length,-1)));};
 const targets=parseLoad(I.runner.raw,"TARGETS"),target=targets[0];
 const selection=raw=>JSON.parse(raw.split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = ")).slice(21));
 const select=selection(I.runner.raw),oldSelect=selection(I.old_runner.raw);
 for(const [name,v]of Object.entries(I))if(v&&typeof v.raw==="string"&&v.pin)ck("whole_pin:"+name,eq(H.fingerprint(v.raw),v.pin));
 const applyText=(text,groups,reverse=false)=>{for(const g of reverse?[...groups].reverse():groups){const from=reverse?g.after:g.before,to=reverse?g.before:g.after;if(text.split(from).length!==2)throw Error("Nonunique text span "+g.label);text=text.replace(from,to);}return text;};
 ck("runner_context_inventory_18",D.runner.groups.length===18);
 ck("workflow_context_inventory_10",D.workflow.groups.length===10);
 for(const kind of ["runner","workflow"]){
  const before=I["old_"+kind],after=I[kind],d=D[kind];
  ck(kind+"_delta_exact_endpoints",eq(d.before,before.pin)&&eq(d.after,after.pin));
  for(const g of d.groups)ck(kind+"_unique_context:"+g.label,before.raw.split(g.before).length===2&&after.raw.split(g.after).length===2);
  ck(kind+"_whole_forward",applyText(before.raw,d.groups)===after.raw);
  ck(kind+"_whole_inverse",applyText(after.raw,d.groups,true)===before.raw);
 }
 function meta(raw,ops,reverse=false){
  const out=JSON.parse(raw);
  for(const original of reverse?[...ops].reverse():ops){
   const op=reverse?{...original,op:original.op==="add"?"remove":original.op==="remove"?"add":"replace",before:original.after,after:original.before}:original;
   if(!op.path.length)throw Error("Whole-root metadata replacement");
   let parent=out;for(const part of op.path.slice(0,-1)){if(!Object.hasOwn(parent,part))throw Error("Missing parent");parent=parent[part];}
   const key=op.path.at(-1),exists=Object.hasOwn(parent,key);
   if(op.op==="add"){
    if(Array.isArray(parent)){if(key!==op.insert_at)throw Error("Array insertion index");parent.splice(op.insert_at,0,copy(op.after));}
    else{if(exists)throw Error("Duplicate object add");const entries=Object.entries(parent);entries.splice(op.insert_at,0,[key,copy(op.after)]);for(const k of Object.keys(parent))delete parent[k];for(const[k,v]of entries)parent[k]=v;}
   }else{
    if(!exists||!eq(parent[key],op.before))throw Error("Metadata preimage "+JSON.stringify(op.path));
    if(op.op==="replace")parent[key]=copy(op.after);
    else if(op.op==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
    else throw Error("Unsupported metadata operation");
   }
  }return JSON.stringify(out,null,2)+"\n";
 }
 ck("metadata_four_files",eq(D.metadata.map(x=>x.name),["identities","manifest","template","closure"]));
 ck("metadata_481_operations_zero_orders",D.metadata.reduce((n,x)=>n+x.operations.length,0)===481&&D.metadata.every(x=>x.property_order_operations===0&&x.root_value_replacements===0));
 for(const d of D.metadata){
  ck("metadata_exact_endpoints:"+d.name,eq(d.before,I["old_"+d.name].pin)&&eq(d.after,I[d.name].pin));
  ck("metadata_whole_forward:"+d.name,meta(I["old_"+d.name].raw,d.operations)===I[d.name].raw);
  ck("metadata_whole_inverse:"+d.name,meta(I[d.name].raw,d.operations,true)===I["old_"+d.name].raw);
 }

 const pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1});
 const sourceModule="OneEightLow111FirstHitHeadElevenZeroTenFourthCore",parent="OneEightLow111FirstHitHeadElevenZeroSecondBoundaryCore";
 const sourceRoot="research/checkpoints/first-hit-head-eleven-zero-ten-fourth-source";
 const packet="research/checkpoints/first-hit-head-eleven-zero-ten-fourth-owner-verification";
 const sourceCommit="2608ad4db2b47f283819b7921f9a329a3f1fd79e",peerCommit="3e8e243905dfd07decb62811424b1d98c79fe6dc";
 ck("single_exact_current_target",targets.length===1&&target.module===sourceModule&&eq(target,Specs.target));
 ck("current_source_exact_pin",target.source_git_sha1===I.source.pin.git_blob_sha1&&eq(target.source_pin,[I.source.pin.bytes,I.source.pin.sha256]));
 ck("current_complete_literal_exact_pin",target.audit_git_sha1===I.audit.pin.git_blob_sha1&&eq(target.audit_pin,[I.audit.pin.bytes,I.audit.pin.sha256]));
 ck("genuine_current_source_peer_bound",target.source_review_blob===I.source_peer.pin.git_blob_sha1&&eq(C.source_peer,I.source_peer.pin));
 ck("sole_admitted_direct_import",eq(target.source_imports,[parent])&&eq(C.direct_imports,[parent])&&eq(target.audit_imports,[sourceModule]));
 const sourceImports=I.source.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
 const auditImports=I.audit.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
 ck("whole_source_and_audit_import_inventory",eq(sourceImports,target.source_imports)&&eq(auditImports,target.audit_imports));
 const commands=raw=>raw.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
 ck("six_exact_source_outputs",target.source_commands.length===6&&eq(commands(I.source.raw),target.source_commands));
 ck("six_exact_complete_literal_outputs",target.audit_commands.length===6&&eq(commands(I.audit.raw),target.audit_commands));
 const queryRows=lines=>lines.map(x=>x.startsWith("#check ")?["check",x.slice(7)]:["axioms",x.slice(14)]);
 ck("query_pairs_and_order",eq(queryRows(target.source_commands),target.source_queries)&&eq(queryRows(target.audit_commands),target.audit_queries));
 ck("three_public_three_complete_literals",target.public_theorem_declarations===3&&target.literal_declarations===3&&I.source.raw.match(/^theorem /gm).length===3&&I.audit.raw.match(/^theorem /gm).length===3);
 ck("three_new_predicate_declarations",target.predicate_declarations===3&&target.definition_declarations===3&&I.source.raw.match(/^def /gm).length===3);
 ck("strict_three_stage_inventory",eq(target.required_leaf_stage_order,["compile","default_replay","full_literal_audit"])&&target.required_leaf_stage_count===3);
 for(const[k,o,c,p]of[
  ["source",target.source_origin,sourceCommit,sourceRoot+"/source/"+sourceModule+".lean.txt"],
  ["audit",target.audit_origin,sourceCommit,sourceRoot+"/source/"+sourceModule+"LiteralAudit.lean.txt"],
  ["source_peer",target.source_review_origin,peerCommit,sourceRoot+"/CURRENT_SOURCE_REVIEW.json"]]){
   ck("immutable_physical_origin:"+k,o.commit===c&&o.path===p&&o.blob_sha===I[k].pin.git_blob_sha1&&eq(o,I[k].origin));
 }
 ck("audit_alias_exact_body_qualification",target.audit_relative_path===sourceModule+"Audit.lean"&&target.audit_archive_path==="source/"+sourceModule+"Audit.lean.txt"&&target.canonical_literal_audit_filename===sourceModule+"LiteralAudit.lean.txt");
 ck("source_authority_stays_native_pending",target.enabled===false&&target.source_status==="GENUINE_CURRENT_SOURCE_REVIEW_PASSED_NATIVE_PENDING"&&target.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY");
 const oldPeer=obj("old_control_peer");
 ck("accepted_current_donor_control_lineage",["runner","workflow","template","manifest","identities","closure"].every(k=>eq(oldPeer[k],I["old_"+k].pin))&&oldPeer.reviewer==="/root"&&oldPeer.author==="/root/uniform_gluing");
 ck("actual_parent_module_and_success",A.module===parent&&A.status==="ROOT_ADMITTED_STRICT_COMPILE_DEFAULT_KERNEL_REPLAY_COMPLETE_LITERAL_AUDIT"&&A.actual.conclusion==="success"&&A.actual.run_attempt===1);
 ck("actual_parent_exact_run_head",A.actual.run_id===52907835442&&A.actual.job_id===163797826872&&A.actual.head==="39d0a4b0a5fb0f5b95d9d2f4aa4c6593eb4369ef"&&A.actual.preparation==="05621001b108e0e7edb6dc28457ef68bb0a28959");
 ck("addon_current_admission_source_and_audit",P.module===parent&&P.complete===true&&eq(pin3(P.admission),pin3(I.admission.pin))&&eq(P.source,A.source)&&eq(P.full_literal_audit,A.full_literal_audit));
 ck("actual_unchanged_object_identity",eq(pin3(P.expected_object),pin3(A.object))&&P.expected_object.bytes===1087400&&P.expected_object.git_blob_sha1==="731ec432310917f07e2dd82c1f60a788d00c256b"&&A.object.permissions===420);
 const added=M.objects.at(-1),addedID=IDs.objects.at(-1);
 ck("added_provider_is_exact_actual_parent",added.module===parent&&eq(pin3(added.expected_object),pin3(P.expected_object))&&added.expected_object.permissions===420&&eq(added.original_source,P.source)&&eq(added.admission,P.admission));
 ck("added_identity_preserves_actual_permission",addedID.module===parent&&eq(pin3(addedID),pin3(P.expected_object))&&addedID.permissions===420&&addedID.original_native_permissions===420&&addedID.symlink===false&&addedID.current_destination_written===false);
 ck("six_original_parts_reused_exactly",P.parts.length===6&&eq(added.parts.map(({commit,...x})=>x),P.parts)&&added.parts.every(x=>x.commit===P.admission.commit));
 ck("exact_encoded_and_decoded_lengths",P.parts.reduce((n,x)=>n+x.bytes,0)===4*Math.ceil(P.expected_object.bytes/3)&&P.parts.every((x,i)=>x.order===i+1&&x.bytes===(i<5?262144:139148)));
 const partMeta=obj("parts_metadata"),directory=JSON.parse(partMeta.whole_directory_response);
 ck("six_immutable_directory_entries",directory.length===6&&P.parts.every(p=>directory.some(d=>d.path===p.path&&d.sha===p.git_blob_sha1&&d.size===p.bytes&&d.type==="file")));
 ck("part_directory_current_admission_commit",partMeta.commit===P.admission.commit&&P.admission.commit==="f8a35daf70d800a75016a49246ab890ee2f52ccc");
 ck("provider_execution_disallowed",P.provider_execution_permitted===false&&added.provenance.provider_compile===0&&added.provenance.provider_replay===0&&added.provenance.payload_read_here===false);
 ck("whole_old_211_carrier_records_literal",M.objects.length===212&&oldM.objects.length===211&&eq(M.objects.slice(0,211),oldM.objects));
 ck("whole_old_228_identity_records_literal",IDs.objects.length===229&&oldIDs.objects.length===228&&eq(IDs.objects.slice(0,228),oldIDs.objects));
 ck("selected_provider_order_appends_only_parent",select.length===212&&eq(select.slice(0,-1),oldSelect)&&select.at(-1)===parent&&new Set(select).size===212);
 ck("selected_historical_identity_join",IDs.current_selected_count===212&&IDs.current_historical_count===229&&eq(IDs.current_selected_providers,select)&&select.every(n=>IDs.objects.filter(x=>x.module===n).length===1));
 ck("all_five_archive_specs_literal",eq(M.archives,oldM.archives)&&Object.keys(M.archives).length===5&&Object.values(M.archives).reduce((n,x)=>n+x.bytes,0)===30136147);
 ck("exact_transport_totals",M.objects.filter(x=>x.encoding==="archive-member").length===157&&M.objects.reduce((n,x)=>n+x.parts.length,0)===151&&M.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===164037120);
 const counts={providers:212,historical_identities:229,git_carrier_parts:151,archive_object_members:157,archives:5,archive_download_bytes:30136147,decoded_object_bytes:164037120};
 ck("counts_consistent_in_current_maps",eq(C.counts,counts)&&eq(M.selected_provider_counts,counts)&&eq(Inst.counts,counts));
 ck("graph_preserves_old_exact_edges",Object.entries(oldC.graph).every(([k,v])=>eq(C.graph[k],v))&&Object.keys(C.graph).length===213);
 ck("current_provider_graph_and_new_target",Object.keys(M.accepted_imports).length===212&&select.every(n=>eq(C.graph[n],M.accepted_imports[n]))&&eq(C.graph[sourceModule],[parent])&&eq(M.accepted_imports[parent],P.imports));
 const seen=new Set(),active=new Set();let cyclic=false,missing=false;
 function walk(n){if(n==="Std")return;if(active.has(n)){cyclic=true;return;}if(seen.has(n))return;if(!Object.hasOwn(C.graph,n)){missing=true;return;}active.add(n);for(const q of C.graph[n])walk(q);active.delete(n);seen.add(n);}
 walk(sourceModule);
 ck("exact_reachable_cone_no_redundant_provider",!cyclic&&!missing&&seen.size===213&&select.every(n=>seen.has(n))&&!select.includes(sourceModule)&&eq(C.external,["Std"]));
 const position=new Map(select.map((n,i)=>[n,i]));
 ck("topological_provider_order",eq(C.topological_order,select)&&select.every(n=>C.graph[n].every(q=>q==="Std"||position.get(q)<position.get(n))));
 ck("closure_exact_pins",eq(C.manifest,I.manifest.pin)&&eq(C.identities,I.identities.pin)&&eq(C.baseline_closure,I.old_closure.pin)&&eq(C.donor_actual_admission,I.admission.pin)&&eq(C.added_admitted_provider_addon,I.addon.pin)&&eq(C.source,I.source.pin)&&eq(C.full_audit,I.audit.pin));
 ck("closure_no_execution_authority",C.provider_compile===0&&C.provider_replay===0&&C.object_payload_reads===0&&C.native===0&&C.current_authority===null);

 const raw=I.runner.raw,wf=I.workflow.raw;
 ck("template_current_runner_workflow_hashes",T.approved_runner_sha256===I.runner.pin.sha256&&T.approved_workflow_sha256===I.workflow.pin.sha256);
 ck("template_current_custody_and_standard",T.physical_custody_sha256===I.identities.pin.sha256&&T.standard_pins_sha256===I.standard.pin.sha256&&eq(T.closed_manifest_pin,[I.manifest.pin.bytes,I.manifest.pin.sha256]));
 ck("template_single_source_scope",eq(T.target_order,[sourceModule])&&T.maximum_new_targets===1&&T.scope_id==="first-hit-head-eleven-zero-ten-fourth-owner");
 const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
 ck("resource_envelope_unchanged",eq(T.limits,limits)&&eq(T.limits,oldT.limits)&&T.runner_budget_seconds===750&&oldT.runner_budget_seconds===750);
 ck("three_native_gates_unchanged",eq(T.required_leaf_actions,["compile","default_replay","full_literal_audit"])&&eq(T.required_leaf_actions,oldT.required_leaf_actions));
 ck("restoration_only_212_zero_provider_execution",eq(T.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:212,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 ck("fresh_disabled_authority",T.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","prior_accounting","owner_authorization","current_root_ledger","current_genuine_control_review","source_consumption_record"].every(k=>T[k]===null));
 ck("fresh_unasserted_runtime_dedup",T.deduplication.selected_target_scope_checked===false&&T.deduplication.no_other_selected_target_launch_active===false&&T.deduplication.no_observed_selected_target_acceptance===false&&T.deduplication.old70705_unknown_not_reinterpreted===true);
 ck("historical_cost_unknown_and_once_only_donor",T.accounting_prerequisites.prior_accounting===null&&T.accounting_prerequisites.historical_all_time_totals===null&&T.accounting_prerequisites.unknown_historical_remainder==="UNQUANTIFIED"&&T.accounting_prerequisites.target_new_charge_here==="0"&&T.accounting_prerequisites.donor_whole_seconds_already_counted_once===A.whole_runner_seconds);
 const actPath=packet+"/activations/"+I.source.pin.sha256+".json";
 const claimPath="research/checkpoints/owner-native-verification/claims/"+I.source.pin.sha256+".json";
 ck("source_keyed_actual_activation_and_global_claim",T.activation_path===actPath&&T.claim_path===claimPath&&wf.includes("      - "+actPath+"\n")&&wf.includes('activation_raw=fetch(packet+"/activations/'+I.source.pin.sha256+'.json",262144)'));
 ck("current_operative_workflow_identity",T.workflow_path===Inst.workflow_path&&wf.includes('workflow=fetch("'+T.workflow_path+'",100000)')&&raw.includes('"/'+T.workflow_path+'@refs/heads/main"'));
 ck("current_required_activation_status",raw.includes('"'+T.required_activation_status+'"')&&T.required_activation_status==="OWNER_APPROVED_FIRST_HIT_HEAD_ELEVEN_ZERO_TEN_FOURTH_THREE_GATES");
 ck("no_legacy_selected_status_runtime_predicate",!raw.includes('prior.get("selected_target_status")')&&!raw.includes('prior["selected_target_status"]'));
 ck("single_main_push_read_only_workflow",wf.includes("  push:\n    branches:\n      - main\n    paths:\n")&&wf.includes("permissions:\n  actions: read\n  contents: read\n")&&!wf.includes("workflow_dispatch:")&&!wf.includes("pull_request:"));
 ck("single_global_concurrency_no_cancel",wf.includes("  group: p196-owner-native-verification-v1\n  cancel-in-progress: false\n"));
 ck("bounded_workflow_and_bootstrap",wf.includes("timeout-minutes: 14")&&wf.includes("timeout-minutes: 13")&&wf.includes("started+120*10**9")&&wf.includes("range(1,5)")&&wf.includes('assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"'));
 ck("pinned_evidence_upload_always",wf.includes("if: always()")&&wf.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&wf.includes("compression-level: 0")&&wf.includes("retention-days: 90"));
 ck("bootstrap_current_runner_hash_twice",wf.split(I.runner.pin.sha256).length===3&&wf.includes('custody=fetch(packet+"/ACCEPTED_OBJECT_IDENTITIES_229.json",1048576)')&&wf.includes(I.identities.pin.sha256));
 ck("runtime_and_default_checker_pins",raw.includes('LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"')&&raw.includes('CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"')&&I.standard.pin.git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6");
 ck("strict_single_thread_compile_flags",raw.includes('common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]')&&raw.includes('strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]'));
 ck("compile_replay_complete_literal_stage_sites",raw.includes('self.stage(base + "_compile", "leaf", "compile"')&&raw.includes('self.stage(base + "_default_same_object_replay", "leaf", "default_replay"')&&raw.includes('self.stage(base + "_full_literal_audit", "leaf", "full_literal_audit"'));
 ck("owner_two_additions_and_claim_absence_guards",raw.includes('len(files) == 2')&&raw.includes('{act_path, claim_path}')&&raw.includes('raw_base + prep + "/" + claim_path, 65536, absent=True')&&raw.includes('Only the reviewed push route is allowed')&&raw.includes('Automatic reruns are not authorized'));
 ck("owner_deadline_guard_retained",raw.includes('authority_deadline = time.monotonic() + 80')&&raw.includes('self.check_authorization_deadline()')&&raw.includes('Repository authority cannot impersonate Serotine or refund an attempt'));
 ck("ten_exact_physical_installations",Inst.files.length===10&&new Set(Inst.files.map(x=>x.path)).size===10&&Inst.files.every(x=>I[x.kind]&&eq(x.pin,I[x.kind].pin)&&x.required===true));
 ck("physical_packet_and_audit_alias",Inst.root===packet&&Inst.files.find(x=>x.kind==="source").path===packet+"/"+target.source_archive_path&&Inst.files.find(x=>x.kind==="audit").path===packet+"/"+target.audit_archive_path);
 ck("installation_exact_current_source_origins",eq(Inst.source_origin,target.source_origin)&&eq(Inst.audit_origin,target.audit_origin)&&eq(Inst.source_peer_origin,target.source_review_origin)&&eq(Inst.current_source_review,I.source_peer.pin));
 ck("installation_fresh_authority_absent",["preparation_commit","actual_head","owner_authorization","activation","ledger","current_review_body"].every(k=>Inst[k]===null)&&Inst.native_calls===0&&Inst.provider_calls===0&&Inst.ref_mutations===0);
 ck("qualified_nonoperative_root_ACT_planning_alias",Inst.required_fresh_files.some(x=>x.path===packet+"/ACTIVATION.json"&&x.pin===null)&&T.activation_path!==packet+"/ACTIVATION.json"&&!wf.includes('activation_raw=fetch(packet+"/ACTIVATION.json"'));
 ck("qualified_control_reviewer_label_not_runtime_gate",T.current_source_authority.current_control_reviewer_required.includes("Root")&&!raw.includes("current_control_reviewer_required"));
 return {schema:"p196-independent-zero-ten-fourth212-current-control-evidence-v1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",control_author:"/root/uniform_gluing",reviewer:"/root/cap_continuation",checks,current_comparisons:checks.length,targets:targets.map(x=>({module:x.module,source:I.source.pin,full_literal_audit:I.audit.pin,source_peer:I.source_peer.pin,provider_count:212,source_outputs:6,audit_outputs:6,literal_declarations:3})),counts,runner_contexts:D.runner.groups.length,workflow_contexts:D.workflow.groups.length,metadata_operations:D.metadata.reduce((n,x)=>n+x.operations.length,0),metadata_property_orders:D.metadata.reduce((n,x)=>n+x.property_order_operations,0),operative_activation_path:actPath,canonical_claim_path:claimPath,candidate_changes:0,author_suites_rerun:false,source_suites_rerun:false,provider_execution:0,native_execution:0,ref_mutations:0};
}
