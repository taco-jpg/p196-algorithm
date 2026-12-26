export function verifyEightPreparation(input,pin){
 const checks=[],add=(name,ok,detail=null)=>checks.push({name,status:ok?"PASS":"FAIL",detail});
 const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const equal=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const f=input.files,b=input.baseline,c=f["prepare_head749_filter_arithmetic_gate.py"],w=f["research-serotine95-head749-filter-arithmetic.yml.txt"];
 function inverse(label,old,now,patches){let t=old;for(let i=0;i<patches.length;i++){const p=patches[i];add(label+"_unique_forward_"+i,t.split(p.before).length-1===1,p.name);t=t.replace(p.before,p.after);}add(label+"_whole_forward",t===now);for(let i=patches.length-1;i>=0;i--){const p=patches[i];add(label+"_unique_inverse_"+i,t.split(p.after).length-1===1,p.name);t=t.replace(p.after,p.before);}add(label+"_whole_inverse",t===old);}
 inverse("controller",b.controller,c,input.controllerPatches);inverse("workflow",b.workflow,w,input.workflowPatches);
 function regions(s){const marks=[...s.matchAll(/^( *)(def ([A-Za-z_][A-Za-z0-9_]*)\([^\n]*|class ([A-Za-z_][A-Za-z0-9_]*):|if __name__==[^\n]*)/gm)].filter(x=>x[1].length===0||x[1].length===4),out={};let cls="";for(let i=0;i<marks.length;i++){const m=marks[i];if(m[4]){cls=m[4];continue;}if(!m[3])continue;const indent=m[1].length,name=indent===4?cls+"."+m[3]:m[3];let end=s.length;for(let j=i+1;j<marks.length;j++)if(marks[j][1].length<=indent){end=marks[j].index;break;}if(Object.hasOwn(out,name))throw Error("duplicate callable "+name);out[name]=s.slice(m.index,end);}return out;}
 const br=regions(b.controller),nr=regions(c),changed=[],unchanged=[];
 for(const name of Object.keys(br)){add("callable_present_"+name,Object.hasOwn(nr,name));(br[name]===nr[name]?unchanged:changed).push(name);}
 add("exact_five_changed_callables",equal(changed.slice().sort(),["load_scope","bind_control_review","preflight","NativeGate.execute","collect"].sort()),changed);
 add("no_new_executable_callable",equal(Object.keys(br).sort(),Object.keys(nr).sort()));
 for(const name of ["prepare","restore_original_imports","seven_reader_module","provider_module","native_limits","child_limits","observed_axioms","NativeGate.__init__","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","execute","main"])add("protected_exact_"+name,br[name]===nr[name]);
 const scope=JSON.parse(f["scope.json"]),project=JSON.parse(f["PROJECT_CLOSURE.json"]),inv=JSON.parse(f["FULL_TYPE_INVENTORY.json"]),peer=JSON.parse(f["reviews/EightAncestor.COMBINED_REVIEW.json"]),t=scope.targets[0];
 add("fixed_scope_1_4_3_2",scope.targets.length===1&&scope.new_module_count===1&&scope.new_endpoint_count===4&&scope.new_native_stages===3&&scope.old_module_count===2);
 add("unfrozen_null_approvals",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 add("source_review_pass_bound",scope.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING"&&t.original_source_review.commit===input.peerCommit);
 add("genuine_peer_exact_bytes",f["reviews/EightAncestor.COMBINED_REVIEW.json"]===input.peerText);
 add("genuine_peer_status_schema",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.native_acceptance===false&&peer.checks_failed===0&&peer.blockers.length===0&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("genuine_peer_current_pair",peer.reviewed_commit===input.pair&&peer.module===t.module&&equal(peer.endpoints,t.endpoints));
 add("both_origins_current_pair",t.source_origin_commit===input.pair&&t.audit_origin_commit===input.pair&&input.pair==="6302c59bdcf51e300ed79542a0f15539f93b397d");
 add("four_endpoints_retained",t.endpoints.length===4&&t.explicit_imported_types===4);
 const source=f["sources/EightAncestorEighteenResidueZeroWitness.lean.txt"],audit=f["sources/EightAncestorImportedAudit.lean.txt"];
 for(const role of ["source","audit"]){const p=pin(role==="source"?source:audit),r=peer[role];add(role+"_exact_author_bytes",p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob_sha1===t[role+"_git_blob"]);add(role+"_genuine_review_role",r.commit===t[role+"_origin_commit"]&&r.path===t[role+"_origin_path"]&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob_sha1);}
 const sm=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],am=[...audit.matchAll(/^example\b/gm)],publicTypes={},expanded={},typePins=[];
 add("exact_four_public_and_four_examples",sm.length===4&&am.length===4);
 for(let i=0;i<sm.length;i++){const m=sm[i],a=am[i],name=t.module+"."+m[1];if(!a)throw Error("audit example missing");const p=source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length)),e=audit.slice(a.index+a[0].length,audit.indexOf(":=",a.index+a[0].length));publicTypes[name]=p.trim();expanded[name]=e.trim();add("full_raw_type_example_"+i,p===e,name);add("leading_colon_preserved_"+i,p.trim().startsWith(":")&&e.trim().startsWith(":"));typePins.push({endpoint:name,raw_type:pin(p),canonical_type:pin(p.trim())});}
 add("all_four_complete_maps",equal(publicTypes,expanded)&&equal(publicTypes,peer.full_public_types)&&equal(expanded,peer.full_expanded_types)&&equal(publicTypes,inv.modules[0].full_public_types)&&equal(expanded,inv.modules[0].full_expanded_types));
 add("ordered_four_public_endpoints",equal(Object.keys(publicTypes),t.endpoints));
 add("source_single_import_seven",equal([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports)&&equal(t.imports,["P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"]));
 add("audit_import_current_module",equal([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
 add("source_and_audit_axiom_commands",equal([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints)&&equal([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints)&&equal(t.source_axiom_commands,t.endpoints)&&equal(t.audit_axiom_commands,t.endpoints));
 add("single_source_namespace",equal([...source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[t.module])&&equal([...source.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[t.module]));
 add("source_and_audit_resource_options",source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option maxRecDepth 100000")&&audit.includes("set_option maxHeartbeats 4000000")&&audit.includes("set_option maxRecDepth 100000"));
 const nativeModules=JSON.parse(c.match(/EXPECTED_MODULES=(\[[\s\S]*?\])\n/)[1]),nativeEndpoints=JSON.parse(c.match(/EXPECTED_ENDPOINTS=(\[[\s\S]*?\])\n/)[1]);
 add("single_native_module_selection",equal(nativeModules,[t.module])&&equal(nativeEndpoints,t.endpoints));
 add("no_finite_copy_or_family_selection",nativeModules.every(m=>!m.endsWith(".FiniteSeparatedCopy")&&!m.endsWith(".SevenAncestorUnboundedCentralFamily"))&&project.old_modules.every(m=>!m.module.endsWith(".FiniteSeparatedCopy")));
 add("target_descriptor_exact",pin(JSON.stringify(sort(scope.targets))).sha256===input.descriptor&&c.includes('TARGET_DESCRIPTOR_SHA="'+input.descriptor+'"'));
 add("exact_two_old_records",equal(project.old_modules,JSON.parse(b.project).old_modules));
 add("project_counts_order",project.old_module_count===2&&project.new_module_count===1&&project.new_endpoint_count===4&&project.new_native_stages===3&&equal(project.project_order,[...project.old_modules.map(m=>m.module),t.module]));
 add("project_target_identity",equal(project.new_modules,[{module:t.module,imports:t.imports,endpoints:t.endpoints}]));
 const seen=new Set();for(const node of [...project.old_modules,...project.new_modules]){const deps=node.imports.filter(x=>x.startsWith("P196."));add("dependency_graph_"+node.module,equal(deps,project.project_edges[node.module])&&deps.every(d=>seen.has(d)));seen.add(node.module);}
 add("original_two_objects_ready",scope.seven_ancestor_original_bytes_ready===true&&scope.authentic_original_receipt_binding===true&&JSON.parse(f["SEVEN_ANCESTOR_INTAKE.json"]).ready===true);
 add("seven_adapter_byte_exact",f["restore_seven_ancestor_original.py"]===b.sevenAdapter&&pin(b.sevenAdapter).git_blob_sha1==="ca9f667e82a601737d5aee015b7236499a9e83c2");
 add("seven_slot_byte_exact",f["SEVEN_ANCESTOR_INTAKE.json"]===b.sevenIntake);
 add("foundation_intake_byte_exact",f["INTAKE.json"]===b.foundationIntake);
 add("original_graft_bindings_byte_exact",f["ORIGINAL_GIT_BINDINGS.json"]===b.graftBindings);
 add("old_native_calls_zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 add("native_stage_receipt_counts",nr["NativeGate.execute"].includes("assert len(self.receipts)==3 and len(self.accepted)==1")&&nr["NativeGate.execute"].includes('"endpoint_count":4,"explicit_imported_types":4')&&nr["NativeGate.execute"].includes('"strict_compilations":1,"official_same_object_replays":1,"native_processes":3')&&nr["NativeGate.execute"].includes('"old_source_object_files_unchanged":4'));
 add("single_four_statement_audit_collected",nr.collect.includes("for index in range(1,2):"));
 add("native_resource_flags_preserved",c.includes("CAP=8*1024**3")&&c.includes("BUDGET=1200")&&c.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 const ips=JSON.parse(c.slice(c.indexOf("INPUT_PINS=")+11,c.indexOf("\nCONTROL_PATHS=")));
 for(const [name,p]of Object.entries(ips)){const q=f[name]===undefined?null:pin(f[name]);add("input_pin_"+name,!!q&&q.bytes===p.bytes&&q.sha256===p.sha256);}
 add("seven_digest_pin_unchanged",c.includes('ADAPTER_SHA="56e9c4d945ad6d8f52d4145c9a2effc0912ccf1efca0ea2edf0a4c55a03782e4"')&&c.includes("ADAPTER_BYTES=42792"));
 add("workflow_native_commands_unchanged",input.workflowPatches.every(p=>!p.before.includes("python3")&&!p.after.includes("python3")&&!p.before.includes("ulimit")&&!p.after.includes("ulimit")));
 add("template_dedicated_branch",w.includes("branches: ["+scope.activation_branch+"]")&&scope.activation_branch===input.activationBranch&&input.preparationBranch!==input.activationBranch);
 add("retired_baseline_no_active_family_workflow",!input.baselineWorkflowNames.includes("research-serotine95-head749-filter-arithmetic.yml"));
 add("no_new_active_workflow_file",Object.keys(f).every(p=>!p.startsWith(".github/")));
 const failures=checks.filter(x=>x.status==="FAIL");
 return {schema:"p196-r126-eight-history-preparation-static-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,unchanged_callables:unchanged,changed_callables:changed,callable_bindings:Object.keys(nr).map(name=>({name,before:pin(br[name]),after:pin(nr[name]),unchanged:br[name]===nr[name]})),type_pins:typePins,source_api_review:input.peerCommit,limitations:{python_execution:false,native_execution:false,original_payload_reads:false,original_artifact_requests:false,restoration_or_intake_validator_invoked:false},blockers:[]};
}
