export function verifyFamilyOnly(input,pin){
 const checks=[],add=(name,ok,detail=null)=>checks.push({name,status:ok?"PASS":"FAIL",detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parse=JSON.parse;
 const canonical=x=>JSON.stringify((function f(v){return Array.isArray(v)?v.map(f):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,f(v[k])])):v;})(x));
 const files=input.files,old=input.baseline,c=files["prepare_head749_filter_arithmetic_gate.py"],w=files["research-serotine95-head749-filter-arithmetic.yml.txt"];
 function delta(label,before,after,ps){let x=before;for(let i=0;i<ps.length;i++){const p=ps[i],n=x.split(p.before).length-1;add(label+"_forward_"+(i+1),n===1,p.name);if(n!==1)return;x=x.replace(p.before,p.after);}add(label+"_whole_forward",x===after);for(let i=ps.length-1;i>=0;i--){const p=ps[i],n=x.split(p.after).length-1;add(label+"_inverse_"+(i+1),n===1,p.name);if(n!==1)return;x=x.replace(p.after,p.before);}add(label+"_whole_inverse",x===before);}
 delta("controller",old.controller,c,input.controllerPatches);delta("workflow",old.workflow,w,input.workflowPatches);
 function regions(text){const ms=[...text.matchAll(/^( *)(def ([A-Za-z_][A-Za-z0-9_]*)\([^\n]*|class ([A-Za-z_][A-Za-z0-9_]*):|if __name__==[^\n]*)/gm)].filter(m=>m[1].length===0||m[1].length===4),out={};let cls="";for(let i=0;i<ms.length;i++){const m=ms[i];if(m[4]){cls=m[4];continue;}if(!m[3])continue;const ind=m[1].length,name=ind===4?cls+"."+m[3]:m[3];let end=text.length;for(let j=i+1;j<ms.length;j++)if(ms[j][1].length<=ind){end=ms[j].index;break;}if(Object.hasOwn(out,name))throw Error("duplicate "+name);out[name]=text.slice(m.index,end);}return out;}
 const br=regions(old.controller),nr=regions(c),changed=[],unchanged=[];
 for(const [name,body]of Object.entries(br)){add("callable_present_"+name,Object.hasOwn(nr,name));(nr[name]===body?unchanged:changed).push(name);}
 add("exact_changed_callable_set",same(changed.slice().sort(),["load_scope","bind_control_review","preflight","prepare","NativeGate.__init__","NativeGate.execute","collect"].sort()),changed);
 add("only_new_copy_reader_loader",same(Object.keys(nr).filter(k=>!Object.hasOwn(br,k)),["finite_copy_reader_module"]));
 for(const name of ["restore_original_imports","seven_reader_module","provider_module","native_limits","child_limits","observed_axioms","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","execute","main"])add("protected_exact_"+name,br[name]===nr[name]);
 const scope=parse(files["scope.json"]),project=parse(files["PROJECT_CLOSURE.json"]),ctx=parse(files["FINITE_COPY_ORIGINAL_CONTEXT.json"]),inv=parse(files["FULL_TYPE_INVENTORY.json"]),peer=parse(files["reviews/UnboundedFamily.COMBINED_REVIEW.json"]),target=scope.targets[0];
 add("scope_1_1_3_3",scope.new_module_count===1&&scope.new_endpoint_count===1&&scope.new_native_stages===3&&scope.old_module_count===3&&scope.targets.length===1);
 add("inactive_approvals",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 add("copy_readiness_false",scope.finite_copy_original_bytes_ready===false&&scope.finite_copy_reader_ready===false&&scope.authentic_original_receipt_binding===false);
 add("seven_readiness_preserved",scope.seven_ancestor_original_bytes_ready===true&&files["SEVEN_ANCESTOR_INTAKE.json"]===old.sevenIntake);
 add("no_old_native_calls",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 add("four_consistent_blockers",scope.custody_blockers.length===4&&same(scope.custody_blockers,ctx.blockers)&&same(scope.custody_blockers,project.blockers));
 add("pending_context_not_descriptor",ctx.record_kind==="PREPARATION_CONTEXT_NOT_INTAKE_DESCRIPTOR"&&ctx.status==="ORIGINAL_NATIVE_ACCEPTED_CUSTODY_PENDING");
 add("no_fabricated_bindings",Object.values(ctx.bindings).every(v=>v===null)&&ctx.object.git_blob===null);
 add("unknown_acquisition_count",["prior","current","total"].every(k=>ctx.original_artifact_acquisitions[k]===null));
 add("no_original_receipt_read_or_validation_claim",ctx.acceptance_evidence.read_in_this_preparation===false&&ctx.original_bytes_verified_in_this_preparation===false&&ctx.failed_custody_attempt.failure_receipt_decoded===false);
 add("correct_copy_artifact",ctx.original.artifact_id===17888585074&&ctx.original.artifact_bytes===6840518&&ctx.original.artifact_sha256==="062d06213dc06936aaaf9f306181e20635fc85786550aaea4f7999e9097d55ef");
 add("original_partial_partition",ctx.original.conclusion==="failure"&&ctx.original_native_partition.whole_cohort==="PARTIAL_ACCEPTANCE"&&ctx.original_native_partition.accepted_modules.length===1&&ctx.original_native_partition.failed_module===target.module);
 add("accepted_copy_object",ctx.object.bytes===659896&&ctx.object.sha256==="aba5727beacb6d1ccab140b9366dea53e3f252fffcd09f80425993932153acd8");
 add("accepted_copy_source",ctx.source.commit==="cad713745c725bdb7f5cc025505ba4210a4bb8bf"&&ctx.source.bytes===12168&&ctx.source.sha256==="88d26ef81502ba5441215b5f442b893f4de6285a4226c7486423ce2814748806");
 add("copy_audit_origin_preserved",ctx.audit.commit==="90c07af04949d1f9283fc5f08260e393c5472244"&&ctx.audit.sha256==="936ef2827dd2ff849c432e7e8e241bdbc1e11bd774938c1095b11c152d0ba8ac");
 add("no_copy_rebuild_fallback",ctx.no_build_fallback===true&&ctx.old_module_builds===0&&ctx.old_module_replays===0);
 add("family_origin_both_4de6",target.source_origin_commit==="4de6c89fa4d430bde6b928f5674e8028eb4710b5"&&target.audit_origin_commit===target.source_origin_commit);
 add("genuine_peer_origin",target.original_source_review.commit==="1f42387600d47f382b78414004997112bf356b36"&&files["reviews/UnboundedFamily.COMBINED_REVIEW.json"]===input.familyPeer);
 add("genuine_peer_status",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===target.source_origin_commit&&peer.native_acceptance===false&&peer.checks_failed===0&&peer.blockers.length===0&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
 const source=files["sources/SevenAncestorUnboundedCentralFamily.lean.txt"],audit=files["sources/UnboundedFamilyImportedAudit.lean.txt"],pm=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],am=[...audit.matchAll(/^example\b/gm)],pub={},exp={};
 add("single_public_full_example",pm.length===1&&am.length===1);
 if(pm.length===1&&am.length===1){const m=pm[0],a=am[0],name=target.module+"."+m[1],t=source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length)),u=audit.slice(a.index+a[0].length,audit.indexOf(":=",a.index+a[0].length));pub[name]=t.trim();exp[name]=u.trim();add("raw_full_type_equals_example",t===u);}
 add("full_type_maps_exact",same(pub,exp)&&same(pub,peer.full_public_types)&&same(exp,peer.full_expanded_types)&&same(pub,inv.modules[0].full_public_types)&&same(exp,inv.modules[0].full_expanded_types));
 add("endpoint_order",same(target.endpoints,Object.keys(pub))&&same(peer.endpoints,target.endpoints));
 for(const role of ["source","audit"]){const p=pin(role==="source"?source:audit),r=peer[role];add(role+"_original_pair_exact",p.bytes===target[role+"_bytes"]&&p.sha256===target[role+"_sha256"]&&p.git_blob_sha1===target[role+"_git_blob"]&&p.git_blob_sha1===r.git_blob_sha1&&r.commit===target[role+"_origin_commit"]&&r.path===target[role+"_origin_path"]);}
 add("source_imports",same([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),target.imports));
 add("audit_import",same([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[target.module]));
 add("source_axiom_resolution",same([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),target.source_axiom_commands)&&same(target.source_axiom_commands.map(s=>s.includes(".")?s:target.module+"."+s),target.endpoints));
 add("audit_axiom_order",same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),target.endpoints));
 add("source_namespace",same([...source.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[target.module])&&same([...source.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[target.module]));
 add("target_descriptor_digest",pin(canonical(scope.targets)).sha256===input.descriptor&&c.includes('TARGET_DESCRIPTOR_SHA="'+input.descriptor+'"'));
 const modules=parse(c.match(/EXPECTED_MODULES=(\[[\s\S]*?\])\n/)[1]),endpoints=parse(c.match(/EXPECTED_ENDPOINTS=(\[[\s\S]*?\])\n/)[1]);
 add("only_family_native_selection",same(modules,[target.module])&&same(endpoints,target.endpoints)&&!modules.includes(ctx.module));
 add("project_order_and_counts",same(project.project_order,project.old_modules.map(x=>x.module).concat(modules))&&project.old_module_count===3&&project.new_module_count===1&&project.new_endpoint_count===1&&project.new_native_stages===3);
 add("old_two_records_exact",same(project.old_modules.slice(0,2),parse(old.project).old_modules));
 const seen=new Set();for(const m of project.old_modules.concat(project.new_modules)){const d=m.imports.filter(x=>x.startsWith("P196."));add("edge_"+m.module,same(d,project.project_edges[m.module])&&d.every(x=>seen.has(x)));seen.add(m.module);}
 const ips=parse(c.slice(c.indexOf("INPUT_PINS=")+11,c.indexOf("\nCONTROL_PATHS=")));
 for(const [name,p]of Object.entries(ips)){const q=files[name]===undefined?null:pin(files[name]);add("input_pin_"+name,!!q&&q.bytes===p.bytes&&q.sha256===p.sha256);}
 add("seven_reader_exact",files["restore_seven_ancestor_original.py"]===old.sevenAdapter&&pin(old.sevenAdapter).git_blob_sha1==="ca9f667e82a601737d5aee015b7236499a9e83c2");
 const reader=files["restore_finite_copy_original.py"],rp=pin(reader),cp=pin(files["FINITE_COPY_ORIGINAL_CONTEXT.json"]);
 add("pending_reader_fixed_pin",c.includes('COPY_ADAPTER_SHA="'+rp.sha256+'"')&&c.includes("COPY_ADAPTER_BYTES="+rp.bytes));
 add("pending_context_fixed_pin",reader.includes('CONTEXT_SHA="'+cp.sha256+'"')&&reader.includes("CONTEXT_BYTES="+cp.bytes));
 add("pending_reader_unconditional_block",/def validated_specs\(scope\):\n    pending_context\(\)\n    raise RuntimeError\("BLOCKED: accepted FiniteCopy/.test(reader));
 add("pending_reader_no_network_or_process",!/\b(?:subprocess|requests|urllib|socket|urlopen|Popen|exec|eval)\b/.test(reader));
 add("pending_reader_no_original_payload_path",!/\.(?:zip|tar|olean|lean)["']/.test(reader));
 add("armed_scope_custody_guards",c.includes('assert scope["finite_copy_original_bytes_ready"] is True')&&c.includes('assert scope["finite_copy_reader_ready"] is True')&&c.includes('assert scope["custody_blockers"]==[]'));
 add("preflight_before_restoration",nr.prepare.startsWith("def prepare():\n    scope=preflight()")&&nr.preflight.startsWith("def preflight():\n    scope=load_scope()"));
 add("copy_before_runtime",nr.prepare.indexOf("copy_adapter.restore(")>nr.prepare.indexOf("adapter.restore(")&&nr.prepare.indexOf("copy_adapter.restore(")<nr.prepare.indexOf("provider.restore_runtime("));
 add("copy_identity_after_restore",["source_sha256","source_bytes","object_sha256","object_bytes"].every(k=>nr.prepare.includes('copied[COPY]["'+k+'"]')));
 add("resources_exact",c.includes("CAP=8*1024**3")&&c.includes("BUDGET=1200")&&c.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 add("native_receipt_counts",nr["NativeGate.execute"].includes("assert len(self.receipts)==3 and len(self.accepted)==1")&&nr["NativeGate.execute"].includes('"endpoint_count":1,"explicit_imported_types":1')&&nr["NativeGate.execute"].includes('"strict_compilations":1,"official_same_object_replays":1,"native_processes":3')&&nr["NativeGate.execute"].includes('"old_source_object_files_unchanged":6'));
 add("dependency_counts",nr.prepare.includes('"old_module_count":3')&&nr.prepare.includes('"source_object_files":6')&&nr["NativeGate.__init__"].includes('self.bound["old_module_count"]==3 and len(self.bound["dependencies"])==3'));
 add("collector_one_audit",nr.collect.includes("for index in range(1,2):"));
 add("workflow_commands_preserved",input.workflowPatches.every(p=>!p.before.includes("python3")&&!p.after.includes("python3")&&!p.before.includes("ulimit")&&!p.after.includes("ulimit")));
 add("retired_baseline_family_workflow_absent",!input.baseWorkflowNames.includes("research-serotine95-head749-filter-arithmetic.yml"));
 add("no_active_workflow_created",Object.keys(files).every(p=>!p.startsWith(".github/")));
 add("distinct_preparation_branch",w.includes("branches: ["+scope.activation_branch+"]")&&c.includes('BRANCH="'+scope.activation_branch+'"')&&scope.activation_branch!==input.preparationBranch);
 const failed=checks.filter(x=>x.status==="FAIL");
 return {schema:"p196-r126-family-only-preparation-static-checks-v1",status:failed.length?"FAIL":"PASS_WITH_EXPLICIT_CUSTODY_BLOCKERS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,unchanged_callables:unchanged,changed_callables:changed,callable_bindings:Object.keys(nr).map(name=>({name,before:br[name]===undefined?null:pin(br[name]),after:pin(nr[name]),unchanged:br[name]===nr[name]})),limitations:{python_or_native_execution:false,original_payload_reads:false,artifact_requests:false,restoration_or_intake_validator_invoked:false},blockers:scope.custody_blockers};
}
