function verifyWidth19Preparation(input,U,G){
 const {cfg,records:r,widthRecords:w,review,metadata:m,controls:c,functions:f}=input;
 const checks=[],ck=(id,ok)=>{checks.push({id,status:ok?"PASS":"FAIL"});if(!ok)throw Error(id);};
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const canonical=x=>JSON.stringify(sort(x)).replace(/[\u0080-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"));
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 function apply(t,ps,inv){for(const p of inv?[...ps].reverse():ps){const a=inv?p.after:p.before,b=inv?p.before:p.after,bytes=U.utf8encode(t),n=U.utf8encode(a).length;ck(p.id+":"+(inv?"inverse":"forward"),U.utf8decode(bytes.slice(p.offset,p.offset+n))===a);t=U.utf8decode(bytes.slice(0,p.offset))+b+U.utf8decode(bytes.slice(p.offset+n));}return t;}
 for(const kind of ["controller","workflow"]){ck(kind+"_forward",apply(r["baseline_"+kind].content,c[kind+"Patches"],false)===c[kind]);ck(kind+"_inverse",apply(c[kind],c[kind+"Patches"],true)===r["baseline_"+kind].content);}
 ck("19_controller_5_workflow_substitutions",c.controllerPatches.length===19&&c.workflowPatches.length===5);
 ck("fixed_1_2_3_7",eq([m.scope.new_module_count,m.scope.new_endpoint_count,m.scope.new_native_stages,m.scope.old_module_count],[1,2,3,7]));
 ck("unfrozen_actual_review_base_null",m.scope.status==="UNFROZEN"&&m.scope.source_commit===null&&m.scope.activation_base===null&&m.scope.root_control_review===null&&m.scope.independent_control_review===null);
 ck("dedicated_branch",m.scope.activation_branch===cfg.activation_branch&&c.controller.includes('BRANCH="'+cfg.activation_branch+'"')&&c.workflow.includes("branches: ["+cfg.activation_branch+"]"));
 ck("descriptor_hash",pin(canonical(m.targets)).sha256===m.descriptor&&c.controller.includes('TARGET_DESCRIPTOR_SHA="'+m.descriptor+'"'));
 ck("source_only_selected",m.targets.length===1&&m.targets[0].module===review.data.module&&m.endpoints.length===2);
 ck("Foundation_only_direct_import",eq(m.targets[0].imports,["P196.Foundations.LychrelDigitSums"]));
 ck("old_context_exact",eq(m.project.old_modules,JSON.parse(r.baseline_closure.content).old_modules));
 ck("six_unused_context_explicit",m.project.retained_unused_context_modules.length===6&&!m.project.retained_unused_context_modules.includes("P196.Foundations.LychrelDigitSums"));
 const seen=new Set();
 for(const n of [...m.project.old_modules,...m.project.new_modules]){const deps=n.imports.filter(x=>x.startsWith("P196."));ck("edge:"+n.module,eq(deps,m.project.project_edges[n.module]));ck("topology:"+n.module,deps.every(x=>seen.has(x)));seen.add(n.module);}
 ck("complete_project_order",eq([...seen],m.project.project_order)&&seen.size===8);
 ck("zero_old_native",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>m.scope[k]===0)&&m.scope.canonical_verifier_invoked===false);
 ck("changed_callables_exact",eq(f.functions.filter(x=>!x.unchanged).map(x=>x.name),["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]));
 ck("32_callables",f.functions.length===32);
 for(const x of f.functions)if(x.unchanged)ck("protected_exact:"+x.name,eq(x.baseline,x.current));
 for(const n of ["native_limits","child_limits","restore_original_imports","prepare","NativeGate.direct_dependencies","NativeGate.stage","NativeGate.require_integrity","provider_module","observed_axioms"])ck("required_protected:"+n,f.functions.find(x=>x.name===n)?.unchanged===true);
 ck("strict_flags_caps",c.controller.includes('CAP=8*1024**3\nBUDGET=1200')&&c.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&c.workflow.includes("ulimit -v 8388608")&&c.workflow.includes("timeout --signal=TERM --kill-after=10s 1200"));
 ck("fixed_receipt",c.controller.includes('"strict_compilations":1,"official_same_object_replays":1,"native_processes":3,')&&c.controller.includes('"endpoint_count":2,"explicit_imported_types":2')&&c.controller.includes('"old_source_object_files_unchanged":14'));
 ck("single_audit_collection",c.controller.includes("for index in range(1,2):"));
 ck("depth2_with_immutable_fetch",c.workflow.includes("fetch-depth: 2")&&c.controller.includes('["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit]'));
 ck("base_ancestry_guard",c.controller.includes('assert git("merge-base","--is-ancestor",base,"HEAD")==b""'));
 const t=m.targets[0],d=review.data,pub={},expanded={};
 ck("genuine_standard_review",d.schema==="p196-independent-source-api-review-v1"&&d.status==="SOURCE_API_PASS_NATIVE_PENDING"&&d.native_acceptance===false&&d.checks_failed===0&&d.blockers.length===0);
 ck("genuine_source_origin",d.reviewed_commit===t.source_origin_commit&&d.module===t.module&&eq(d.endpoints,t.endpoints));
 ck("genuine_report_whole_copy",eq(pin(review.content),review.pin));
 for(const role of ["source","audit"]){const actual=w[role],p=pin(actual.content),e=d[role];ck(role+"_unchanged_bytes",p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"]);ck(role+"_review_pin",e.commit===t[role+"_origin_commit"]&&e.path===t[role+"_origin_path"]&&e.bytes===p.bytes&&e.sha256===p.sha256&&e.git_blob_sha1===p.git_blob);}
 ck("source_FQN_commands",eq([...w.source.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
 ck("audit_FQN_commands",eq([...w.audit.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
 for(const x of w.source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=x.index+x[0].length,end=w.source.content.indexOf(":=",start);pub[t.module+"."+x[1]]=w.source.content.slice(start,end).trim();}
 const es=[...w.audit.content.matchAll(/^example\b/gm)];ck("two_full_audits",es.length===2&&t.explicit_imported_types===2);
 es.forEach((x,j)=>{const st=x.index+x[0].length;expanded[t.endpoints[j]]=w.audit.content.slice(st,w.audit.content.indexOf(":=",st)).trim();});
 ck("all_public_audit_review_types",eq(pub,expanded)&&eq(pub,d.full_public_types)&&eq(expanded,d.full_expanded_types)&&eq(pub,m.typeInventory.types)&&d.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("generic_type_parser_unchanged",c.controller.includes('re.finditer(r"(?m)^theorem ([A-Za-z0-9_]+)\\b",body)')&&c.controller.includes('end=body.index(":=",match.end())'));
 ck("source_imports_exact",eq([...w.source.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports));
 ck("audit_import_exact",eq([...w.audit.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
 ck("no_short_command_normalization_added",!c.controller.includes("normalized_source_axiom_commands"));
 ck("old_metadata_pins_exact",["LEGACY_IMPORTS.json","ORIGINAL_GIT_BINDINGS.json","INTAKE.json"].every(name=>{const k={"LEGACY_IMPORTS.json":"baseline_legacy","ORIGINAL_GIT_BINDINGS.json":"baseline_grafts","INTAKE.json":"baseline_intake"}[name];return c.inputPins[name].sha256===pin(r[k].content).sha256&&c.inputPins[name].bytes===pin(r[k].content).bytes;}));
 ck("adapter_exact",pin(r.baseline_adapter.content).sha256==="728ba3a199d6aa506a8d4cb83e15c3902930156197f1cac152dfc05f0e00d1dd");
 ck("graft59_inventory",r.baseline_grafts.data.grafts.length===59&&r.baseline_grafts.data.original_payload_downloads===0);
 for(const item of r.baseline_grafts.data.grafts){ck("original_graft_pin:"+item.path,typeof item.path==="string"&&!item.path.startsWith("/")&&!item.path.split("/").includes("..")&&/^[0-9a-f]{40}$/.test(item.git_blob)&&Number.isInteger(item.bytes)&&item.bytes>0&&(item.sha256===null||/^[0-9a-f]{64}$/.test(item.sha256)));}
 const reader=[];
 const keyck=(id,obj,key)=>{const ok=obj!==null&&typeof obj==="object"&&Object.prototype.hasOwnProperty.call(obj,key);reader.push({id,status:ok?"PASS":"FAIL"});if(!ok)throw Error("reader "+id);};
 const objs={scope:m.scope,project:m.project,legacy:r.baseline_legacy.data,intake:r.baseline_intake.data,closure:r.baseline_minimal_closure.data,bindings:r.baseline_grafts.data,target:t,reviewed:d};
 for(const [name,obj]of Object.entries(objs)){
  const keys=[...new Set([...c.controller.matchAll(new RegExp("\\b"+name+'\\["([^"]+)"\\]',"g"))].map(x=>x[1]))];
  for(const key of keys)keyck(name+"."+key,obj,key);
 }
 for(const role of ["source","audit"])for(const key of ["path","bytes","sha256","git_blob","origin_commit","origin_path"])keyck("target."+role+"_"+key,t,role+"_"+key);
 for(const role of ["source","audit"])for(const key of ["commit","path","bytes","sha256","git_blob_sha1"])keyck("source_review."+role+"."+key,d[role],key);
 for(const key of ["commit","path","local_file","bytes","sha256","git_blob"])keyck("source_review_descriptor."+key,t.original_source_review,key);
 const archiveKeys=["file","git_blob","bytes","sha256","manifest_file","manifest_git_blob","manifest_bytes","manifest_sha256","original_pinned_members","source_commit"];
 for(const key of archiveKeys)keyck("intake.archive."+key,r.baseline_intake.data.archive,key);
 for(const key of ["file","git_blob","bytes","sha256","expected_entry"])keyck("intake.foundation_acceptance."+key,r.baseline_intake.data.foundation_acceptance,key);
 for(const n of m.project.old_modules)for(const key of ["module","imports","source_bytes","source_sha256","object_bytes","object_sha256"])keyck("old."+n.module+"."+key,n,key);
 for(const n of r.baseline_minimal_closure.data.modules)for(const role of ["source","object","trace"])for(const key of ["member","bytes","sha256"])keyck("original2."+n.module+"."+role+"_"+key,n,role+"_"+key);
 for(const key of ["support","run_ancestry","outer_three","original_control"])keyck("legacy."+key,r.baseline_legacy.data,key);
 for(const key of ["origin_commit","origin_path","manifest_file","manifest_sha256","files","modules","stage_provenance"])keyck("legacy.support."+key,r.baseline_legacy.data.support,key);
 for(const name of ["run_ancestry","outer_three"])for(const key of ["module","origin_commit","origin_path","archive_file","archive_git_blob","archive_bytes","archive_sha256","manifest_file","manifest_bytes","manifest_sha256","manifest_git_blob"])keyck("legacy."+name+"."+key,r.baseline_legacy.data[name],key);
 for(const key of ["file","bytes","sha256"])keyck("legacy.original_control."+key,r.baseline_legacy.data.original_control,key);
 const metadataReaderAudit={schema:"p196-width19-selected-metadata-reader-audit-v1",status:"PASS",checks_passed:reader.length,checks_failed:0,checks:reader,scope:"Actual fixed selected scope, project, target, source-review and retained original-input metadata keys. Unchanged compressed-member validators were not invoked.",historical_unchanged_original_reader_checks:{source_commit:"619ca25947e99900f31075c18f3839ea5908112d",path:cfg.prefix+"/NINE_TAIL_METADATA_READER_AUDIT.json",status:"HISTORICAL_ONLY",original_check_count:949},original_member_validation:"Not repeated. The old metadata bodies and 59 original Git identities remain unchanged.",future_root_control_review:"Null until an actual review is published."};
 return{static:{schema:"p196-width19-terminal-native-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,metadata_reader_checks:reader.length,protected_callables:27,source_math_reproof:false,original_artifact_requests:0,original_log_requests:0,original_intake_validator_invocations:0,native_proof_commands:0,python_execution:false,activation:false,root_ref_mutations:0},metadataReaderAudit};
}
