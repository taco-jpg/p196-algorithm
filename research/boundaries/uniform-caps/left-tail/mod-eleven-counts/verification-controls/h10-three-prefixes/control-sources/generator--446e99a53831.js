function prefixMetadata(inputs,H){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), clone=x=>JSON.parse(JSON.stringify(x));
 const ok=(b,m)=>{if(!b)throw Error(m);};
 const split=JSON.parse(inputs.splitCatalog),types=JSON.parse(inputs.types),api=JSON.parse(inputs.sourceAPI),base=JSON.parse(inputs.catalog);
 const selected=split.sources.slice(0,3),drivers=types.drivers.slice(0,3);
 const scope="FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX";
 const receipt=JSON.parse(api.measured_consumed_receipt.full_text);
 ok(receipt.source.git_blob==="7a6c51b38ea907c087e0b225400186ec61bffb79"&&receipt.invocations===1&&receipt.stages.compile.wall_timeout&&receipt.stages.compile.stdout===""&&receipt.stages.compile.stderr==="","consumed timeout");
 const predecessor={source:receipt.source,receipt:api.measured_consumed_receipt.identity,disposition:"CONSUMED_ORIGINAL_COMPILE_WALL_TIMEOUT_EMPTY_STREAMS_NO_OBJECT_NO_RETRY",elapsed_seconds:receipt.stages.compile.elapsed_seconds,measured_site:null,structural_split_delta:api.mandatory_complete_components.find(x=>x.role==="DELTA").identity,mathematical_body_changes:0};
 const sourcePacket={status:"EXACT_SOURCE_PACKET_DISTINCT_ROOT_REVIEW_REQUIRED_IN_MANIFEST_NATIVE_PENDING",AUTHOR:api.AUTHOR.identity,complete_API:H.ident(inputs.sourceAPI),INDEX:{bytes:38617,sha256:"41189420cff753eb13894bd7f2fdc61fa4cd1e7125d69c9a96bac2d0788cad68",git_blob:"72997b44eb575dc52167adb082f61a583ff8190a"}};
 const specs=selected.map((s,i)=>{
  const d=drivers[i];ok(eq(H.ident(inputs.sources[i]),s.source)&&eq(H.ident(d.text),d.identity)&&d.module===s.module,"source/driver");
  const p=d.text.slice(0,d.text.indexOf("example : ")),q="end "+split.namespace+"\n";
  const bs=d.examples.map(x=>({qualified_name:x.name,complete_type:x.type,command:"example : "+x.type+" := @"+x.name}));
  ok(p+bs.map(x=>x.command).join("\n\n")+"\n\n"+q===d.text,"exact driver construction");
  ok(s.expected_public_audits.length===0&&s.literal_audit_directives.length===0&&s.ordered_diagnostics.length===60,"prefix scope");
  return{module:s.module,source:s.source,imports:s.imports,audits:[],type_checks:d.examples.map(x=>x.name),verification_scope:scope,proof_claim:"Exact structural H10 proof prefix "+String(i+1).padStart(2,"0")+"; unchanged original bodies and public types. No final aggregate audit or whole-H10 result is claimed by this selected prefix.",predecessor,imported_driver:d.identity,imported_type_bindings:bs,driver_prefix:p,driver_suffix:q,diagnostic_directives:s.ordered_diagnostics.map(x=>x.directive),diagnostic_names:s.ordered_diagnostics.map(x=>x.name)};
 });
 const rows=specs.map((s,i)=>({module:s.module,source_identity:s.source,relative_source:selected[i].path,full_source_utf8:inputs.sources[i],imports:s.imports,exact_ordered_audit_names:[],exact_ordered_imported_audit_names:[],expected_audit_count:0,expected_imported_audit_count:0,audit_bindings:[],literal_audit_directives:[],imported_api_bindings:[],imported_type_check_names:s.type_checks,imported_type_bindings:s.imported_type_bindings,imported_audit_source_utf8:drivers[i].text,imported_audit_source_identity:drivers[i].identity,literal_diagnostic_directives:s.diagnostic_directives,ordered_diagnostic_names:s.diagnostic_names,verification_scope:s.verification_scope,proof_claim:s.proof_claim,predecessor,original_catalog_sequence:null,full_topological_sequence:i+1,native_entries_at_preparation:0,entry_kind:"FRESH_ORIGINAL_FIRST_COMPILATION",source_review:sourcePacket,author_imported_audit_identity:drivers[i].identity}));
 const edges=rows.slice(1).map((r,i)=>({consumer_index:i+2,provider_index:i+1,module:rows[i].module,source:rows[i].source_identity,required_status:"REQUIRE_FULL_PASS"}));
 const catalogue=clone(base);
 Object.assign(catalogue,{status:"PREPARED_THREE_EXACT_STRUCTURAL_PREFIXES_ROOT_REVIEW_REQUIRED_NATIVE_PENDING",source_count:3,sources:rows,total_union_after_all_selected_PASS:16,audit_vector:[0,0,0],ordered_inline_audits:[],ordered_imported_audits:[],imported_full_type_vector:[63,42,60],selected_target_dependencies:edges,exact_project_imports:rows.map(r=>({module:r.module,imports:r.imports})),original_measured_failures:[...(base.original_measured_failures||[]),{source:receipt.source,receipt:api.measured_consumed_receipt.identity,status:receipt.status,elapsed_seconds:receipt.stages.compile.elapsed_seconds,wall_timeout:true,stdout_bytes:0,stderr_bytes:0,located_proof_site:false}],unselected_structural_sources:split.sources.slice(3).map(s=>({module:s.module,source:s.source,native_entry_authority:false,source_claim_authority:false})),reserved_aggregate_audits:{aggregate:split.sources[16].source,names:api.aggregate_audit_bindings.map(x=>x.name),selected:false,executed:false},qualification:"Only exact Part01 to Part03 are selected, with zero inline/imported axiom reports and 165 complete imported type assertions. The original 22 audits remain reserved for the unselected aggregate. All 13 copied source/object and qualification bytes are unchanged. Same-run FULL PASS precedes each fresh dependent entry."});
 return{scope,specs,catalogue,edges,predecessor,sourcePacket};
}

function prefixController(old,oldM,split,specs,H){
 const assert=(b,m)=>{if(!b)throw Error(m);};
 const slug="original196-h10-prefix-three-current13-artifact-only",prefix="research/checkpoints/"+slug;
 const claim="ORIGINAL196_H10_PREFIX_THREE_CURRENT13_ARTIFACT_ONLY_HOSTED_RESERVED",admission="FFBA_ROOT_H10_PREFIX_THREE13_FIRST_ENTRY_ADMISSIONS_V1";
 const ids=specs.map(s=>s.source.git_blob),edits=[];
 function once(before,after,label){const at=old.indexOf(before);assert(at>=0&&old.indexOf(before,at+1)<0,"unique "+label);edits.push({label,start:at,end:at+before.length,before,after});}
 function fn(name){const m=new RegExp("^def "+name+"\\(","m").exec(old);assert(m,"function "+name);const start=m.index,ls=old.slice(start).split("\n");let n=ls[0].length+1;for(let j=1;j<ls.length;j++){if(ls[j]&&!/^[ \t#]/.test(ls[j]))break;n+=ls[j].length+1;}return old.slice(start,start+Math.min(n,old.length-start));}
 function change(name,changes){const before=fn(name);let after=before;for(const [a,b]of changes){assert(after.includes(a),"missing "+name+" "+a.slice(0,70));after=after.replace(a,b);}once(before,after,"function "+name);}
 const docStart=old.indexOf('"""'),docEnd=old.indexOf('"""',docStart+3)+3;
 once(old.slice(docStart,docEnd),'"""Three exact H10 structural prefixes over the literal accepted thirteen-copy context.\nRoot alone reviews, freezes, activates and creates the original bindings.\nAll proof bytes and native/resource/provider guards remain fixed.\nZero axiom-audit counts are paired with exact complete imported type examples.\nThe original final twenty-two audits and later fourteen sources are unselected.\n"""',"scope docstring");
 for(const[name,value]of [["PREFIX",JSON.stringify(prefix)],["ROOT",'Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(slug+"-")+' + RUN)'],["OWNER_ANCHOR","8297535583"],["CLAIM_MARKER",JSON.stringify(claim)],["TARGET_SOURCES","("+ids.map(x=>JSON.stringify(x)).join(", ")+",)"],["ROOT_ADMISSION_BEGIN",JSON.stringify("<!-- "+admission+" -->")],["ROOT_ADMISSION_END",JSON.stringify("<!-- /"+admission+" -->")]]){
  const line=old.split("\n").find(x=>x.startsWith(name+" = "));assert(line,"constant "+name);once(line,name+" = "+value,"constant "+name);
 }
 const excluded=oldM.excluded_prior_source_ids.concat(["7a6c51b38ea907c087e0b225400186ec61bffb79"],split.sources.slice(3).map(s=>s.source.git_blob));
 assert(new Set(excluded).size===excluded.length,"exclusion uniqueness");
 once(old.split("\n").find(x=>x.startsWith("EXCLUDED_PRIOR_SOURCES = ")),"EXCLUDED_PRIOR_SOURCES = ("+excluded.map(x=>JSON.stringify(x)).join(", ")+")","append consumed7a6 and unselected14");
 once(old.slice(old.indexOf("TARGET_SPECS ="),old.indexOf("PROVIDER_SPECS =")),"TARGET_SPECS = json.loads(r'''"+JSON.stringify(specs,null,2)+"''')\n\n","three exact source/type/diagnostic specifications");
 const branch=String.raw`    if target["verification_scope"] == "FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX":
        matches = [s for s in TARGET_SPECS
                   if s["module"] == target["module"] and s["source"] == target["source_identity"]]
        if len(matches) != 1:
            raise RuntimeError("Structural prefix source/module is not exactly selected")
        specification = matches[0]
        if (target["expected_audit_count"] != 0 or target["expected_imported_audit_count"] != 0
                or target["exact_ordered_audit_names"] != [] or target["exact_ordered_imported_audit_names"] != []
                or target["audit_bindings"] != [] or target["literal_audit_directives"] != []
                or target["imported_api_bindings"] != []
                or target["imported_type_check_names"] != specification["type_checks"]
                or target["imported_type_bindings"] != specification["imported_type_bindings"]
                or target["imported_audit_source_identity"] != specification["imported_driver"]):
            raise RuntimeError("Structural prefix requires exact zero audits and complete imported type bindings")
        text = (specification["driver_prefix"]
                + "\n\n".join(b["command"] for b in specification["imported_type_bindings"])
                + "\n\n" + specification["driver_suffix"])
        if text != target["imported_audit_source_utf8"]:
            raise RuntimeError("Structural prefix complete type driver differs")
        checked(text.encode(), specification["imported_driver"], "Exact structural prefix imported types")
        return text
`;
 change("build_imported_audit",[["def build_imported_audit(target):\n","def build_imported_audit(target):\n"+branch]]);
 const diagnostics=String.raw`        if re.search(r"^\s*#(?:eval|reduce)\b", target["full_source_utf8"], re.M):
            raise RuntimeError("Unplanned evaluation command")
        diagnostic_lines = re.findall(r"^[ \t]*(#check[^\r\n]*)$", target["full_source_utf8"], re.M)
        if (diagnostic_lines != specification["diagnostic_directives"]
                or target["literal_diagnostic_directives"] != specification["diagnostic_directives"]
                or target["ordered_diagnostic_names"] != specification["diagnostic_names"]):
            raise RuntimeError("Structural prefix diagnostic whitelist differs")`;
 const gate=String.raw`    source_review = M["review_evidence"]["source_review"]
    if (source_review["status"] != "CLOSED_DISTINCT_ROOT_STRUCTURAL_SOURCE_REVIEW"
            or source_review["reviewer"] != "Root"
            or source_review["selected_source_ids"] != list(TARGET_SOURCES)
            or not isinstance(source_review["peer"], dict)
            or set(source_review["peer"]) != {"bytes", "sha256", "git_blob"}
            or source_review["peer"]["bytes"] <= 0
            or not re.fullmatch(r"[0-9a-f]{40}", source_review["peer"]["git_blob"])
            or not re.fullmatch(r"[0-9a-f]{64}", source_review["peer"]["sha256"])):
        raise RuntimeError("Exact distinct Root structural source review is still required")
`;
 change("preflight",[
 ['"ONE_FRESH_H10_KERNEL_REPAIR_CANONICAL12_PLUS_D434_COPY_NO_REPLAY"','"THREE_FRESH_H10_STRUCTURAL_PREFIXES_CANONICAL12_PLUS_D434_NO_REPLAY"'],
 ['    checked(Path(__file__).read_bytes(), M["controller_identity"], "Reviewed controller")',gate+'    checked(Path(__file__).read_bytes(), M["controller_identity"], "Reviewed controller")'],
 ['"Exact single reviewed H10 kernel-repair source catalog"','"Exact three reviewed H10 structural-prefix source catalog"'],
 ['len(TARGETS) != 1 or len(TARGET_SPECS) != 1','len(TARGETS) != 3 or len(TARGET_SPECS) != 3'],
 ['"Exactly the one fresh reviewed H10 kernel-repair source is selected"','"Exactly Part01, Part02 and Part03 are selected"'],
 ['        if re.search(r"^\\s*#(?:eval|reduce|check)\\b", target["full_source_utf8"], re.M):\n            raise RuntimeError("Unplanned evaluation/checking command")',diagnostics],
 ['CATALOG["audit_vector"] != [22]','CATALOG["audit_vector"] != [0, 0, 0]\n            or CATALOG["imported_full_type_vector"] != [63, 42, 60]'],
 ['"Exact empty selected-edge policy or ordered audit vector differs"','"Exact two-edge structural-prefix policy or zero audit vector differs"'],
 ['"source_commit": HEAD, "targets": 1, "inline_audits": 22, "imported_audits": 22,','"source_commit": HEAD, "targets": 3, "inline_audits": 0, "imported_audits": 0,\n        "imported_full_type_assertions": 165, "source_diagnostic_lines": 180,']
 ]);
 change("check_target",[['"command_template": "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS",','"command_template": ("LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_ZERO_AXIOM_REPORTS"\n                                     if target["verification_scope"] == "FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX"\n                                     else "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"),']]);
 change("root_file_creation_authority",[['"FFBA_ROOT_H10_KERNEL_REPAIR13_FIRST_ENTRY_ADMISSIONS_V1"',JSON.stringify(admission)],['if len(ids) > 1 or len(ids) != len(set(ids))','if len(ids) > 3 or len(ids) != len(set(ids))']]);
 edits.sort((a,b)=>a.start-b.start);for(let i=1;i<edits.length;i++)assert(edits[i-1].end<=edits[i].start,"overlapping delta");
 let selected="",cursor=0;for(const e of edits){selected+=old.slice(cursor,e.start)+e.after;cursor=e.end;}selected+=old.slice(cursor);
 let back=selected;for(let i=edits.length-1;i>=0;i--){const e=edits[i],at=e.start+edits.slice(0,i).reduce((a,x)=>a+x.after.length-x.before.length,0);assert(back.slice(at,at+e.after.length)===e.after,"inverse span");back=back.slice(0,at)+e.before+back.slice(at+e.after.length);}assert(back===old,"inverse whole");
 return{slug,prefix,claim,admission,excluded,controller:selected,delta:{schema:"B581_H10_PREFIX_THREE_EXACT_CONTROLLER_DELTA_V1",basis:H.ident(old),selected:H.ident(selected),spans:edits,forward_inverse:true}};
}

function prefixAux(d,I,H){
 const J=x=>JSON.parse(x),C=x=>JSON.parse(JSON.stringify(x)),id=x=>H.ident(typeof x==="string"?x:JSON.stringify(x,null,2)+"\n");
 const oldslug="original196-h10-kernel-repair-one-source-current13-artifact-only";
 let workflow=I.workflow.split(oldslug).join(d.slug).split("Original196 H10 kernel repair one source current13 artifact-only").join("Original196 H10 first three prefixes current13 artifact-only").replace("one-fresh-once:","three-prefixes-once:").replace("Wait for one exact Root binding then verify the H10 kernel repair once","Wait for three exact Root bindings then verify the H10 prefixes once");
 const action="name: Original196 H10 first three prefixes current13 artifact-only\ndescription: Three exact structural prefixes; 165 imported full-type examples, zero axiom audits; literal thirteen accepted copies.\nruns:\n  using: node24\n  main: entry.js\n";
 let renderer=I.renderer.replace("renderH10KernelRepairOneAuthority","renderH10PrefixThreeAuthority").replace("m.owner_anchor===8211901373","m.owner_anchor===8297535583").split(oldslug).join(d.slug).replace("catalog.sources.length===1","catalog.sources.length===3").replace("H10 one-subject/thirteen-copy cardinality differs","H10 three-prefix/thirteen-copy cardinality differs").replace('const ordered=["7a6c51b38ea907c087e0b225400186ec61bffb79"];',"const ordered="+JSON.stringify(d.specs.map(x=>x.source.git_blob))+";").replace("input.original_successes.length===1","input.original_successes.length===3").replace("Exactly one supported original create-file success required","Exactly three supported original create-file successes required").split("FFBA_ROOT_H10_KERNEL_REPAIR13_FIRST_ENTRY_ADMISSIONS_V1").join(d.admission);
 renderer=renderer.replace('ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");','ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");\n const sr=m.review_evidence.source_review;\n ensure(sr.status==="CLOSED_DISTINCT_ROOT_STRUCTURAL_SOURCE_REVIEW"&&sr.reviewer==="Root"&&eq(sr.selected_source_ids,ordered)&&sr.peer&&Number.isSafeInteger(sr.peer.bytes)&&sr.peer.bytes>0&&/^[0-9a-f]{40}$/.test(sr.peer.git_blob)&&/^[0-9a-f]{64}$/.test(sr.peer.sha256),"Exact distinct structural source review is required");');
 const stat=n=>({entries:n,project_native_processes_maximum:3*n,controller_artifacts_maximum:3+2*n,normal_GETs:80+5*n,conservative_GETs:162+9*n});
 const budget=J(I.budget);Object.assign(budget,{schema:"B581_H10_PREFIX_THREE_CURRENT13_FINITE_BUDGET_V1",controller:id(d.controller),source_count:3,selected_edges:d.edges,
 binding_wait_GETs:{normal_owner:1,normal_contents:3,normal_creation_commits:3,normal_total:7,maximum_owner:20,maximum_contents:60,maximum_creation_commits:3,maximum_total:83},
 entered_target_GETs:{per_target_live_owner:1,per_target_binding_contents:1,per_target_creation_commit:1,maximum_total:9},
 artifacts:{probe:1,context:1,compile_per_target:1,result_per_target:1,final:1,controller_maximum:9,fallback:1,total_maximum:10,normal_metadata_GETs:9,maximum_metadata_GETs:27,upload_retries:0},
 normal_all_PASS_GETs:95,conservative_all_entered_GETs:189,maximum_project_processes:9,
 outcome_masks:Array.from({length:8},(_,mask)=>{const choices=[0,1,2].map(i=>Boolean(mask&(1<<i)));let allow=true;const entered=[],passes=[];for(const p of choices){entered.push(allow);passes.push(allow&&p);allow=allow&&p;}return{mask,pass_choices:choices,entered,effective_passes:passes,...stat(entered.filter(Boolean).length)};}),
 stage_patterns:Array.from({length:64},(_,n)=>{const stages=[n%4,Math.floor(n/4)%4,Math.floor(n/16)%4];let allow=true,processes=0;const statuses=[],entered=[];for(const s of stages){entered.push(allow);if(allow){processes+=Math.min(s+1,3);statuses.push(["COMPILE_REJECTED","CHECKER_REJECTED","IMPORTED_TYPES_REJECTED","FULL_PASS"][s]);allow=s===3;}else statuses.push("UNENTERED_BLOCKED");}return{pattern:n,stages,entered,effective_status:statuses,...stat(entered.filter(Boolean).length),project_processes:processes};}),
 cutoff_prefixes:Array.from({length:4},(_,n)=>({entered:n,unentered:3-n,...stat(n)})),
 qualification:"Exactly three fresh dependency-ordered prefixes over the unchanged13-copy context. Eight pass-choice masks,64 stage patterns and4 cutoff prefixes are modeled. At most95 normal/189 conservative GETs,9 controller artifacts plus1 fallback,9 target processes and2 existing nonproject probe processes. The750/150 request guards,15/16 artifact caps and1200s/8GiB/one-thread process limits remain literal. Each entry retains the existing5260-second reserve plus1010-second final reserve. Remaining targets can stop unentered at the13530-second cutoff; completion or runtime improvement is not guaranteed."});
 const providers=J(I.providers),ps=[...providers.accepted_pairs,...providers.compiled_proof_providers];
 const graph={schema:"B581_H10_PREFIX_THREE_EXACT_DAG_V1",copied_count:13,fresh_selected:3,total_nodes:16,
 copied_nodes:ps.map((p,i)=>({index:i+1,module:p.module,source:p.source,object:p.object,imports:p.imports,transport:p.transport,qualification:p.qualification??null,kind:"EXACT_ACCEPTED_COPY_NO_REPLAY"})),
 selected_nodes:d.catalogue.sources.map((p,i)=>({index:14+i,module:p.module,source:p.source_identity,imports:p.imports,kind:"FRESH_STRUCTURAL_PREFIX_NATIVE_PENDING",entry_authority:"ROOT_ONLY",ordered_inline_audits:[],ordered_imported_audits:[],full_type_assertions:p.imported_type_check_names.length})),
 selected_edges:d.edges,unselected:d.catalogue.unselected_structural_sources,provider_catalog:id(I.providers),source_packet:d.sourcePacket};
 const nodes=graph.copied_nodes.concat(graph.selected_nodes),index=new Map(nodes.map(n=>[n.module,n.index])),required=new Set();
 for(const n of nodes)for(const p of n.imports.filter(x=>x.startsWith("P196.")))if(!index.has(p)||index.get(p)>=n.index)throw Error("provider order");
 function visit(m){if(required.has(m))return;required.add(m);for(const p of nodes.find(x=>x.module===m).imports.filter(x=>x.startsWith("P196.")))visit(p);}
 d.specs.forEach(s=>visit(s.module));if(required.size!==16)throw Error("closure");graph.required_union=Array.from(required).sort();graph.unused_copies=[];
 const m=J(I.manifest);
 Object.assign(m,{status:"PREPARED_FOR_DISTINCT_ROOT_REVIEW_NOT_AUTHORIZED",owner_anchor:8297535583,prefix:d.prefix,claim_marker:d.claim,workflow_path:".github/workflows/"+d.slug+".yml",workflow_job_name:"Original196 H10 first three prefixes current13 artifact-only",controller_identity:id(d.controller),launcher_identity:id(I.launcher),action_identity:id(action),workflow_identity:id(workflow),source_catalog:id(d.catalogue),provider_catalog:id(I.providers),excluded_prior_source_ids:d.excluded,never_enter_source_ids:Array.from(new Set(m.never_enter_source_ids.concat(["7a6c51b38ea907c087e0b225400186ec61bffb79"],graph.unselected.map(x=>x.source.git_blob)))),prior_source_current_disposition:"THREE_FRESH_H10_STRUCTURAL_PREFIXES_CANONICAL12_PLUS_D434_NO_REPLAY",
 source_selection:{schema:"B581_H10_PREFIX_THREE_CURRENT13_SELECTION_V1",source_count:3,source_order:d.catalogue.sources.map((s,i)=>({target_index:i+1,module:s.module,source:s.source_identity,imports:s.imports,ordered_audits:[],imported_full_type_names:s.imported_type_check_names,imported_full_type_count:s.imported_type_check_names.length,imported_full_type_driver:s.imported_audit_source_identity,ordered_diagnostics:s.literal_diagnostic_directives,entry_kind:s.entry_kind,consumed_predecessor:d.predecessor})),inline_audit_vector:[0,0,0],imported_audit_vector:[0,0,0],imported_full_type_vector:[63,42,60],selected_target_dependencies:d.edges,native_entries_at_preparation:0,unselected_count:14,reserved_final_aggregate_audits:22,scope:"Only exact Part01/02/03. Later14 modules and the original22 final aggregate audits remain unselected and unclaimed."},
 artifact_accounting:{probe:1,initial_context_metadata:1,per_entered_target_compile:1,per_entered_target_final_result:1,all3_target_artifacts:6,cohort_final:1,maximum_modeled_controller_artifacts:9,separate_workflow_fallback:1,maximum_modeled_total_artifacts:10,maximum_controller_artifacts:15,maximum_including_fallback:16,overwrite:false,denial_stops_fallback:true},
 preparation:{object_payloads_acquired:0,accepted_provider_compiles:0,accepted_provider_replays:0,native_processes:0,source_entry_claims:0,ref_mutations:0,source_text_readbacks:3,copied_source_text_identities_bound:13,source_status:"PREPARED_THREE_STRUCTURAL_PREFIXES_DISTINCT_ROOT_SOURCE_REVIEW_PENDING_NATIVE_PENDING",exclusion_scope:"Consumed7a6/4bc0/4b576 and later14 split sources are protected; only Part01/02/03 selected.",distinct_source_native_entries:0}});
 m.provider_policy.full_union_after_all_selected_PASS=16;
 Object.assign(m.read_only_route,{normal_all_PASS_GETs:95,conservative_ungated_GET_bound:189,qualification:"Same66 immutable GETs and4 actual metadata GETs. Three-source binding wait7 normal/83 maximum; before-entry9; artifact metadata9 normal/27 maximum. No endpoint replay or repository mutation."});
 m.execution_budget={model:id(budget),bounded:true,maximum_native_processes:9,source_count:3,stages_per_entered_target:3,maximum_target_reserve_seconds:5260,final_reserve_seconds:1010,entry_cutoff_after_actual_job_start:13530,qualification:budget.qualification};
 Object.assign(m.root_binding_details,{source_binding_count:3,current_admission_schema:d.admission,admission_delimiters:["<!-- "+d.admission+" -->","<!-- /"+d.admission+" -->"],typed_renderer:id(renderer),creation:"Root supported create_file without SHA for exactly three selected fresh global source paths after the actual original run, qualified probe and exact13 copied context. Preserve each complete original success, readback and sole-added commit. Later14 split sources remain unclaimed.",stage_witness:"Part01 uses exact copied d434; Part02 requires Part01 same-run FULL PASS; Part03 requires Part02 same-run FULL PASS. The existing resolver revalidates all three stages, both artifacts, exact type driver and captured object before dependent local entry."});
 m.activation_policy.sole_added_activation_file=d.prefix+"/ACTIVATE.json";
 m.review_evidence={executed_base_controller:id(I.controller),executed_base_prepared_manifest:id(I.manifest),executed_base_frozen_manifest:{bytes:65636,sha256:"e9a387d4a9ccd06e1648a965e4c2a144723f6059812ab13d91ff2c290ca70aeb",git_blob:"e2fd23399fa29aaf6e16b5a5bb4e60172ca4df75"},executed_base_CONTROL:J(I.control),mandatory_inherited_base_API:J(I.control).complete_API,mandatory_inherited_base_route:J(I.control).mandatory_route,exact_delta:id(d.delta),dependency_graph:id(graph),source_review:{status:"PENDING_DISTINCT_ROOT_STRUCTURAL_SOURCE_REVIEW",reviewer:"Root",selected_source_ids:d.specs.map(x=>x.source.git_blob),peer:null,source_packet:d.sourcePacket},current_distinct_control_review:{status:"PENDING_DISTINCT_ROOT_CONTROL",identity:null},author_checks:"BOUND_ADDITIVELY_IN_FINAL_INDEX_TO_AVOID_IDENTITY_CYCLE",qualification:"All original13-copy validators and embedded authority policies remain literal. Exact full types and diagnostic whitelist only; no aggregate audits represented as local declarations."};
 return{workflow,action,launcher:I.launcher,renderer,budget,graph,manifest:m};
}
