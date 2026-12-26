// Independent metadata/control review only; no Python, Lean, original endpoint, or binary operation.
function pythonRegions(text){
 const lines=text.match(/[^\n]*\n|[^\n]+$/g)||[],starts=[];let p=0;
 for(let i=0;i<lines.length;i++){const line=lines[i],m=/^( *)(def|class) ([A-Za-z_]\w*)\b/.exec(line);if(m)starts.push({line:i,offset:p,indent:m[1].length,kind:m[2],short:m[3]});p+=line.length;}
 const offsets=[];p=0;for(const line of lines){offsets.push(p);p+=line.length;}offsets.push(p);
 return starts.map(x=>{
 let end=x.line+1;
 while(end<lines.length){const line=lines[end];if(line.trim()!==""&&!/^\s*#/.test(line)){const ind=/^ */.exec(line)[0].length;if(ind<=x.indent)break;}end++;}
 const parents=starts.filter(y=>y.line<x.line&&y.indent<x.indent).filter(y=>{for(let i=y.line+1;i<x.line;i++){if(lines[i].trim()&&!/^\s*#/.test(lines[i])&&/^ */.exec(lines[i])[0].length<=y.indent)return false;}return true;});
 return {name:[...parents.map(y=>y.short),x.short].join("."),kind:x.kind,body:text.slice(x.offset,offsets[end]),line:x.line+1};
 });
}


function reviewControls(I,H,pythonRegions){
 const out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,ceq=(a,b)=>eq(canon(a),canon(b));
 const test=(id,ok,detail)=>out.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const F=n=>I.files[n],T=n=>F(n).content,J=n=>JSON.parse(T(n)),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob??b.git_blob_sha1);
 const core=I.core,final=I.final,prefix=I.prefix;
 for(const [name,f] of Object.entries(I.files)) test("text_pin:"+name,pin(H(f.content),f.pin),{commit:f.commit,path:f.path,...f.pin});
 const ctl=T("controller"),wf=T("workflow"),oldCtl=T("baseline_controller"),oldWf=T("baseline_workflow"),delta=J("CONTROL_DELTA.json"),scope=J("final_scope.json"),contract=J("final_CONTROL_REVIEW_CONTRACT.json"),project=J("PROJECT_CLOSURE.json"),inventory=J("FULL_TYPE_INVENTORY.json"),manifest=J("final_INPUT_MANIFEST.json"),baseline=J("BASELINE_BINDINGS.json");
 test("reviewed_core",core==="5013c843838d9a8b2751680a2c8b3457dae4abe7"&&contract.reviewed_commit===core&&contract.source_snapshot===core&&scope.source_commit===core);
 test("final_packet",final==="d0e596c26cf735262d1eb1fe5dce58f33c0f42f1");
 test("baseline_review",J("baseline_peer").reviewed_commit==="dea6823fada2a5d7a924c3279170566499622669"&&J("baseline_peer").status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&J("baseline_peer").checks_failed===0&&eq(J("baseline_peer").blockers,[]));
 test("baseline_controller_binding",pin(H(oldCtl),baseline.controller)&&pin(H(oldCtl),delta.controller.baseline));
 test("baseline_workflow_binding",pin(H(oldWf),baseline.workflow)&&pin(H(oldWf),delta.workflow.baseline));
 test("genuine_baseline_report_binding",pin(H(T("baseline_peer")),baseline.genuine_control_baseline));
 for(const [kind,before,after,count] of [["controller",oldCtl,ctl,10],["workflow",oldWf,wf,3]]){
  const patches=delta[kind].ordered_substitutions;test(kind+"_patch_count",patches.length===count);
  let x=before;for(const p of patches){const n=x.split(p.before).length-1;test(kind+"_forward_occurrences:"+p.id,n===p.occurrences&&n>0,{actual:n,expected:p.occurrences});x=x.split(p.before).join(p.after);}
  test(kind+"_whole_forward",x===after&&pin(H(after),delta[kind].current));
  for(const p of [...patches].reverse()){const n=x.split(p.after).length-1;test(kind+"_inverse_occurrences:"+p.id,n===p.occurrences,{actual:n,expected:p.occurrences});x=x.split(p.after).join(p.before);}
  test(kind+"_whole_inverse",x===before);
 }
 const beforeRegions=pythonRegions(oldCtl),afterRegions=pythonRegions(ctl),bindings=J("FUNCTION_BINDINGS.json");
 test("all_region_names",eq(beforeRegions.map(x=>[x.name,x.kind]),afterRegions.map(x=>[x.name,x.kind]))&&beforeRegions.length===35&&bindings.regions.length===35);
 const region=n=>afterRegions.find(x=>x.name===n)?.body;
 for(const b of bindings.regions){const a=beforeRegions.find(x=>x.name===b.name),z=afterRegions.find(x=>x.name===b.name);test("region:"+b.name,!!a&&!!z&&pin(H(a.body),b.before)&&pin(H(z.body),b.after)&&(a.body===z.body)===b.byte_identical);}
 const changed=afterRegions.filter(x=>x.kind==="def"&&!x.name.startsWith("NativeGate.stage.")&&x.body!==beforeRegions.find(y=>y.name===x.name).body).map(x=>x.name);
 test("only_four_callable_changes",eq(changed,["load_scope","bind_control_review","preflight","collect"]));
 test("32_callables_28_exact",afterRegions.filter(x=>x.kind==="def"&&!x.name.startsWith("NativeGate.stage.")).length===32&&32-changed.length===28);
 test("whole_native_class_exact",region("NativeGate")===beforeRegions.find(x=>x.name==="NativeGate").body);
 test("all_seven_native_methods_exact",afterRegions.filter(x=>/^NativeGate\.[^.]+$/.test(x.name)).length===7&&afterRegions.filter(x=>/^NativeGate\.[^.]+$/.test(x.name)).every(x=>x.body===beforeRegions.find(y=>x.name===y.name).body));
 test("two_closures_exact",["NativeGate.stage.kill_group","NativeGate.stage.interrupt"].every(n=>region(n)===beforeRegions.find(x=>x.name===n).body));
 const mods=scope.targets.map(t=>t.module),endpoints=scope.targets.flatMap(t=>t.endpoints),expectedMods=["P196.Actual196NongrowthAdjacency.NineFourteenOneElevenIncomingProfile","P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint","P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile"];
 test("exact_selected_modules",eq(mods,expectedMods));
 test("endpoint_partition_1_2_1",eq(scope.targets.map(t=>t.endpoints.length),[1,2,1])&&endpoints.length===4&&new Set(endpoints).size===4);
 test("accepted_eighteen_excluded",!mods.includes("P196.Actual196NongrowthAdjacency.EighteenAffineIncomingProfile")&&!mods.some(m=>J("saved_partial").accepted_modules.includes(m)));
 test("dependency_blocked_targets_excluded",!mods.some(m=>m.includes("TenTwelveElevenNine")||m.includes("NineFourteenTenTwo")));
 test("controller_module_literals",eq(JSON.parse(/EXPECTED_MODULES=(\[[\s\S]*?\n\])/.exec(ctl)[1]),mods));
 test("controller_endpoint_literals",eq(JSON.parse(/EXPECTED_ENDPOINTS=(\[[\s\S]*?\n\])/.exec(ctl)[1]),endpoints));
 const descriptor=H(JSON.stringify(canon(scope.targets))).sha256;
 test("target_descriptor_full",descriptor===contract.target_descriptor_sha256&&descriptor===/TARGET_DESCRIPTOR_SHA="([0-9a-f]{64})"/.exec(ctl)[1]&&descriptor===I.descriptor);
 for(const [name,obj] of [["scope",scope],["contract",contract],["project",project]])test(name+"_counts",[obj.new_module_count,obj.new_endpoint_count,obj.new_native_stages,obj.old_module_count].join("/")==="3/4/9/1");
 test("scope_unfrozen",scope.status==="UNFROZEN"&&["activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 test("scope_no_old_native",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 test("project_only_foundation",eq(project.old_modules.map(x=>x.module),["P196.Foundations.LychrelDigitSums"])&&project.native_reexecution_of_old===0&&eq(project.unselected_dependencies,[]));
 test("project_topology",eq(project.project_order,["P196.Foundations.LychrelDigitSums",...mods])&&ceq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})))&&scope.targets.every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"])));
 test("foundation_identity_preserved",ceq(project.old_modules,J("baseline_PROJECT_CLOSURE.json").old_modules));
 const roles={controller:"controller",original_provider:"original_provider",workflow:"workflow",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json"};
 test("exact_six_role_names",eq(Object.keys(contract.roles),Object.keys(roles)));
 for(const [r,n] of Object.entries(roles))test("role:"+r,contract.roles[r].path===F(n).path&&pin(H(T(n)),contract.roles[r])&&ceq(contract.roles[r],manifest.roles[r]));
 test("input_manifest_target_origins",ceq(manifest.targets,J("SOURCE_API_BINDINGS.json").targets));
 const declaredPins=JSON.parse(/INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS=/.exec(ctl)[1]);
 for(const [n,p] of Object.entries(declaredPins))test("controller_input_pin:"+n,H(T(n)).bytes===p.bytes&&H(T(n)).sha256===p.sha256);
 for(let i=0;i<3;i++){
  const t=scope.targets[i],src=T("target"+i+"_source"),aud=T("target"+i+"_audit"),review=J("target"+i+"_review"),origin=manifest.targets[i],inv=inventory.modules[i],tag="target"+i;
  test(tag+"_source_audit_origin_pair",t.source_origin_commit===origin.source.commit&&t.audit_origin_commit===origin.audit.commit&&t.source_origin_commit===t.audit_origin_commit);
  for(const role of ["source","audit"]){
   const f=F(tag+"_"+role),p=H(f.content),r=review[role],o=origin[role];
   test(tag+"_"+role+"_full_origin",pin(p,o)&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"]&&o.path===t[role+"_origin_path"]&&f.path===t[role+"_path"]);
   test(tag+"_"+role+"_genuine_review_binding",r.commit===o.commit&&r.path===o.path&&pin(p,r));
   test(tag+"_"+role+"_cached_origin_bytes",f.content===I.origins[i][role].content&&pin(p,I.origins[i][role].pin));
  }
  test(tag+"_genuine_review_file",pin(H(T(tag+"_review")),origin.source_api_review)&&ceq(t.original_source_review,origin.source_api_review)&&ceq(review,I.origin_reports[i]));
  test(tag+"_review_schema_status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===t.source_origin_commit&&review.module===t.module&&eq(review.endpoints,t.endpoints));
  test(tag+"_review_no_blockers",review.checks_failed===0&&eq(review.blockers,[])&&review.native_acceptance===false&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const imports=s=>Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1].trim()),prints=s=>Array.from(s.matchAll(/^#print axioms (.+)$/gm),m=>({name:m[1],index:m.index}));
  test(tag+"_direct_imports",eq(imports(src),t.imports)&&eq(imports(aud),[t.module]));
  const sp=prints(src),ap=prints(aud);
  test(tag+"_axiom_literal_commands",eq(sp.map(x=>x.name),t.source_axiom_commands)&&eq(ap.map(x=>x.name),t.audit_axiom_commands)&&eq(ap.map(x=>x.name),t.endpoints));
  test(tag+"_axiom_namespace_resolution",eq(Array.from(src.matchAll(/^namespace (.+)$/gm),m=>m[1]),[t.module])&&eq(Array.from(src.matchAll(/^end (.+)$/gm),m=>m[1]),[t.module])&&sp.every(x=>src.indexOf("namespace "+t.module+"\n")<x.index&&x.index<src.lastIndexOf("end "+t.module))&&eq(sp.map(x=>x.name.includes(".")?x.name:t.module+"."+x.name),t.endpoints));
  const pub={},rawPub={};for(const m of src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const key=t.module+"."+m[1],end=src.indexOf(":=",m.index+m[0].length);rawPub[key]=src.slice(m.index+m[0].length,end);pub[key]=rawPub[key].trim();}
  const ex={},rawEx={},examples=Array.from(aud.matchAll(/^example\b/gm));
  test(tag+"_all_publics_examples",eq(Object.keys(pub),t.endpoints)&&examples.length===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
  examples.forEach((m,j)=>{rawEx[t.endpoints[j]]=aud.slice(m.index+m[0].length,aud.indexOf(":=",m.index+m[0].length));ex[t.endpoints[j]]=rawEx[t.endpoints[j]].trim();});
  test(tag+"_full_type_maps",ceq(pub,ex)&&ceq(pub,review.full_public_types)&&ceq(ex,review.full_expanded_types)&&ceq(pub,inv.full_public_types)&&ceq(ex,inv.full_expanded_types));
  test(tag+"_raw_type_maps_preserved",ceq(rawPub,inv.raw_public_types)&&ceq(rawEx,inv.raw_expanded_types));
  for(const name of t.endpoints)test(tag+"_complete_type:"+name,pub[name]===ex[name]&&pub[name]===review.full_public_types[name],{bytes:H(pub[name]).bytes,sha256:H(pub[name]).sha256,raw_layout_equal:rawPub[name]===rawEx[name]});
  test(tag+"_no_source_edit",t.source_or_audit_edited===false&&origin.source.commit===review.reviewed_commit);
 }
 const frames=J("METADATA_DELTA.json").whole_frames;
 test("four_metadata_frames",frames.length===4);
 for(const f of frames)test("whole_metadata_frame:"+f.name,f.before===T("baseline_"+f.name)&&f.after===T(f.name)&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin));
 const finalDelta=J("final_FINAL_BINDING_DELTA.json");
 test("final_five_files_seven_fields",finalDelta.changes.length===5&&finalDelta.changes.reduce((n,f)=>n+f.changes.length,0)===7);
 const assign=(o,path,val)=>{let t=o;for(const k of path.slice(0,-1))t=t[k];t[path.at(-1)]=val;};
 for(const f of finalDelta.changes){
  let a=JSON.parse(f.before);for(const c of f.changes)assign(a,c.path,c.after);
  let b=JSON.parse(f.after);for(const c of [...f.changes].reverse())assign(b,c.path,c.before);
  test("final_frame:"+f.name,f.before_origin.commit===core&&f.before_origin.path===prefix+"/"+f.name&&f.before===T(f.name)&&f.after===T("final_"+f.name)&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin)&&ceq(a,JSON.parse(f.after))&&ceq(b,JSON.parse(f.before)));
 }
 const actualFiles=I.final_compare.files.map(f=>f.filename.slice(prefix.length+1)).sort(),expectedFinalFiles=["CONTROL_REVIEW_CONTRACT.json","FINAL_BINDING_DELTA.json","INPUT_MANIFEST.json","PREPARATION_MANIFEST.json","PUBLICATION_READBACK.json","READINESS.json","CORE_READBACK_RECEIPT.json","scope.json"].sort();
 test("actual_final_only_eight_documentary_paths",I.final_compare.status==="ahead"&&I.final_compare.total_commits===2&&eq(actualFiles,expectedFinalFiles));
 for(const n of ["controller","workflow","target0_source","target0_audit","target0_review","target1_source","target1_audit","target1_review","target2_source","target2_audit","target2_review"])test("final_preserves:"+n,!I.final_compare.files.some(x=>x.filename===F(n).path));
 const grafts=J("ORIGINAL_GIT_BINDINGS.json").grafts;
 test("four_original_graft_metadata",grafts.length===4&&J("ORIGINAL_GIT_BINDINGS.json").original_payload_downloads===0);
 for(const g of grafts){const actual=I.directory.find(x=>x.path===prefix+"/"+g.path);test("original_graft_metadata:"+g.path,!!actual&&actual.sha===g.git_blob&&actual.size===g.bytes&&actual.type==="file");}
 test("provider_unchanged_graft",F("original_provider").pin.git_blob==="e969a2dce43251a5076fdee82d5aaaca212e3c95"&&ctl.includes('PROVIDER_SHA="'+F("original_provider").pin.sha256+'"'));
 test("foundation_closure_pin",F("minimal-dependency-closure.json").pin.git_blob==="972c878632bfa1c254125b0b30098a9bd23f99af"&&ctl.includes('CLOSURE_SHA="'+F("minimal-dependency-closure.json").pin.sha256+'"'));
 test("resource_caps",ctl.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&ctl.includes("CAP=8*1024**3")&&ctl.includes("BUDGET=1200"));
 test("complete_three_stage_sequence",/self\.stage\(index,"compile",target\)[\s\S]*self\.stage\(index,"replay",target\)[\s\S]*self\.stage\(index,"audit",target\)/.test(region("NativeGate.execute")));
 test("matching_summary_3_3_9_4",region("NativeGate.execute").includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9')&&region("NativeGate.execute").includes('"endpoint_count":4,"explicit_imported_types":4'));
 test("nine_receipts_three_targets",region("NativeGate.execute").includes("assert len(self.receipts)==9 and len(self.accepted)==3"));
 test("same_object_axiom_checks_retained",region("NativeGate.execute").includes("assert audit_axioms==compile_axioms")&&region("NativeGate.execute").includes("self.require_integrity()"));
 test("armed_root_review_required",region("load_scope").includes('scope["status"]=="FROZEN"')&&region("load_scope").includes('isinstance(scope["root_control_review"],dict)'));
 test("immutable_missing_commit_depth1",region("preflight").includes('"fetch","--no-tags","--depth=1","origin",commit'));
 test("ancestry_and_lean_tools_preserved",region("preflight").includes('"merge-base","--is-ancestor",base,"HEAD"')&&region("preflight").includes('"diff","--exit-code",base,"--","lean","tools"'));
 test("source_frozen_view_preserved",region("preflight").includes('if k not in FREEZE_FIELDS')&&region("preflight").includes('git("show",scope["source_commit"]+":"+SOURCE_PACKET+"/"+name)==path.read_bytes()'));
 test("all_three_peers_checked_even_outside_executable_list",region("preflight").includes('for index,target in enumerate(scope["targets"]):')&&region("preflight").includes('reviewed=json.loads(review_bytes(target["original_source_review"]))')&&region("preflight").includes("assert index in (0,1,2)"));
 test("review_origin_body_enforced",region("review_bytes").includes('origin=pin["commit"]+":"+str(relative(pin["path"]))')&&region("review_bytes").includes('raw=git("show",origin)')&&region("review_bytes").includes('assert path.read_bytes()==raw'));
 test("type_parser_unchanged",region("preflight").includes('end=body.index(":=",match.end())')&&region("preflight").includes('end=audit.index(":=",match.end())')&&region("preflight").includes("assert public==expanded"));
 test("workflow_depth2_permissions_no_cancel",wf.includes("fetch-depth: 2")&&wf.includes("contents: read")&&wf.includes("cancel-in-progress: false")&&wf.includes("timeout-minutes: 40"));
 test("workflow_branch_and_controller",wf.includes("research/serotine95-nine-one-fifth-nine-two-native-20261224")&&wf.includes("prepare_nine_one_fifth_nine_two_gate.py"));
 test("original_restore_only_foundation",region("restore_original_imports").includes("FOUNDATION")&&region("restore_original_imports")===beforeRegions.find(x=>x.name==="restore_original_imports").body);
 test("source35_draft_origin_explicit",scope.targets[1].source_origin_path.endsWith("/draft/Source35FifthColumnConstraint.lean.draft.txt")&&scope.targets[1].audit_origin_path.endsWith("/draft/ImportedAudit.lean.draft.txt"));
 test("source35_conditional_attachment_preserved",T("target1_audit").includes("(hxy : nextColumns x W 4=y 4)")&&T("target1_audit").includes("(hwh : w=1 → H=1)")&&J("target1_review").native_acceptance===false);
 test("workflow_stale_count_labels_display_only",wf.includes("Check three reviewed modules, five endpoints")&&wf.includes("five-type imported audits")&&region("load_scope").includes('scope["new_endpoint_count"]==4'));
 test("contract_schema_status",contract.required_schema==="p196-r95-nine-one-fifth-nine-two-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&eq(contract.blockers,[]));
 const lineage=J("NATIVE_ATTEMPT_LINEAGE.json"),partial=J("saved_partial");
 test("saved_partial_status",partial.status==="PARTIAL_FULL1_STANDALONE_ACCEPTED_SECOND_COMPILE_FAILED"&&partial.native_conclusion==="failure");
 test("saved_partial_binding",pin(H(T("saved_partial")),lineage.saved_partial_receipt)&&F("saved_partial").commit===lineage.saved_partial_receipt.commit&&F("saved_partial").path===lineage.saved_partial_receipt.path);
 test("accepted_exclusion_matches_saved_record",eq(lineage.accepted_modules_excluded,partial.accepted_modules)&&lineage.accepted_module_reexecution===0);
 test("unattempted_fifth_matches_saved_record",eq(lineage.unattempted_modules,partial.unattempted_modules)&&eq(partial.unattempted_modules,[mods[1]]));
 test("selected_current_lineage",eq(lineage.selected_current.map(x=>x.module),mods)&&eq(lineage.selected_current.map(x=>x.source_origin),scope.targets.map(t=>t.source_origin_commit))&&eq(lineage.selected_current.map(x=>x.role),["REPAIRED_UNACCEPTED_MODULE","PREVIOUSLY_UNATTEMPTED_UNCHANGED_SOURCE","FIRST_NATIVE_ATTEMPT"]));
 test("repair_source_current",scope.targets[0].source_origin_commit==="275ece5b1321712ced5423e0890ada1672836d01"&&scope.targets[0].original_source_review.commit==="0c9adb05e3fba2bcad3a1046090769ea63d10c3a");
 test("unchanged_unattempted_fifth_origins",["source","audit"].every(r=>["origin_commit","origin_path","bytes","sha256","git_blob"].every(s=>scope.targets[1][r+"_"+s]===J("baseline_scope.json").targets[2][r+"_"+s])));
 test("new_nine_two_origin",scope.targets[2].source_origin_commit==="9dde8a3f5430bfec3ef185a7390c5499d4ff3e5b"&&scope.targets[2].original_source_review.commit==="6deab423cf1f787fbccb3cdf7af049047591e1d8");
 test("first_parent_saved_partial",J("ANCESTRY.json").first_parent===F("saved_partial").commit&&J("final_PREPARATION_MANIFEST.json").parent_commit===F("saved_partial").commit);
 test("no_post_core_executable_edits",I.final_compare.files.every(f=>!f.filename.endsWith(".py")&&!f.filename.includes("/sources/")&&!f.filename.includes("/reviews/")&&!f.filename.endsWith(".yml.txt")));
 test("genuine_original_review_records",I.origin_report_records.every((r,i)=>r.content===T("target"+i+"_review")&&pin(H(r.content),scope.targets[i].original_source_review)));
 return {schema:"p196-r134-nine-one-fifth-nine-two-independent-checks-v1",reviewed_commit:core,final_packet:final,checks_passed:out.filter(x=>x.status==="PASS").length,checks_failed:out.filter(x=>x.status==="FAIL").length,checks:out,actual_changed_callables:changed,full_public_type_count:endpoints.length,operations:{python_executions:0,lean_executions:0,native_calls:0,original_endpoints:0,binary_reads:0,validators:0,ref_mutations:0}};
}


function runAll(I){const D=Function(I.digest_support.streaming_digests+';return makeStreamingDigests();')();const H=Function('D',I.digest_support.hash_text+';return hashText;')(D);return reviewControls(I,H,pythonRegions);}
