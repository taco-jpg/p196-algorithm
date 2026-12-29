(function inspect(data,H){
 const M=JSON.parse(data.Manifest),B=JSON.parse(data.BaselineManifest),C=JSON.parse(data.Cache),R=data.Runner,W=data.Workflow,body=p=>data.cacheBodies[p.git_blob];
 const canonical=x=>JSON.stringify(x&&typeof x==="object"?Array.isArray(x)?x.map(v=>JSON.parse(canonical(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canonical(x[k]))])):x);
 const eq=(x,y)=>canonical(x)===canonical(y);
 const id=(b,p)=>{const o=H.identity(b);return o.bytes===p.bytes&&o.sha256===p.sha256&&o.computed_git_blob===(p.git_blob||p.computed_git_blob);};
 const pinEqual=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(!(a.git_blob||a.computed_git_blob)||!(b.git_blob||b.computed_git_blob)||(a.git_blob||a.computed_git_blob)===(b.git_blob||b.computed_git_blob));
 const imports=b=>[...b.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 const checks=[],ck=(name,pass,details)=>checks.push({name,pass:!!pass,details});
 ck("fixed_manifest_runner_binding",R.includes('EXPECTED_MANIFEST = "'+H.identity(data.Manifest).computed_git_blob+'"'));
 const expectedTargets=JSON.parse(R.match(/^EXPECTED_TARGETS = (.+)$/m)[1]);
 ck("exact_four_target_rows",eq(expectedTargets,M.targets.map(t=>[t.module,t.source.git_blob,t.audit.git_blob]))&&M.targets.length===4);
 ck("fixed_driver",M.driver.identity.git_blob==="fc6315a812dd8905164073197ae289cf51a753ba"&&id(body(M.driver.identity),M.driver.identity));
 for(const k of ["repository","branch","platform","toolchain","lean_version_exact","donor","checker","runtime_pins","driver","limits","allowed_axioms"])ck("unchanged_baseline_"+k,eq(M[k],B[k]));
 const required=[];
 for(const t of M.targets)required.push({...t.source,labels:[t.module+":source"],path:t.source.git_blob+".txt"},{...t.audit,labels:[t.module+":audit"],path:t.audit.git_blob+".txt"});
 for(const p of M.providers){required.push({...p.source,labels:["accepted-source:"+p.module],path:p.source.git_blob+".txt"});if(p.audit)required.push({...p.audit,labels:["accepted-audit:"+p.module],path:p.audit.git_blob+".txt"});}
 for(const p of M.supplemental_providers){for(const k of ["source","audit","receipt"])required.push({...p[k],labels:["accepted-"+k+":"+p.module],path:p[k].git_blob+".txt"});if(p.transport)required.push({...p.transport,labels:["accepted-transport:"+p.module],path:p.transport.git_blob+".txt"});else{for(const[k,l]of [["carrier","accepted-carrier:"],["archive_manifest","accepted-archive-manifest:"]])required.push({...p[k],labels:[l+p.module],path:p[k].git_blob+".txt"});p.parts.forEach((part,i)=>required.push({...part,labels:["accepted-part:"+p.module+":"+i],path:part.git_blob+".txt"}));}}
 required.push({...M.driver.identity,labels:["existing-three-gate-driver"],path:M.driver.identity.git_blob+".txt"},{...M.donor.original_result,labels:["original-donor-result"],path:M.donor.original_result.git_blob+".txt"});
 ck("exact38_cache_roster",required.length===38&&eq(C,{schema:"p196.g9-original-provider-first-native-cache.v1",entries:required}));
 ck("all38_original_cache_bytes",C.entries.every(p=>id(body(p),p)),{count:C.entries.length});
 ck("unique_cache_keys",new Set(C.entries.map(x=>x.git_blob)).size===38);
 const prior=JSON.parse(body(M.donor.original_result));
 ck("original_donor_receipt",prior.status===M.donor.original_result_status&&Number(prior.run_id)===M.donor.run_id&&prior.source_commit===M.donor.source_commit);
 ck("nine_original_accepted_rows",M.providers.length===9&&M.providers.every(p=>eq(prior.accepted_providers.filter(x=>x.module===p.module),[p.accepted_receipt])));
 ck("nine_original_member_identities",M.providers.every(p=>["source","object","audit","trace"].filter(k=>p[k]).every(k=>pinEqual(p[k],p.accepted_receipt[k]))));
 ck("no_main_provider_recompilation",M.providers.every(p=>p.accepted_receipt.recompiled===false&&p.accepted_receipt.replayed===false));
 ck("original_checker_receipt",pinEqual(prior.checker.executable,M.checker.executable)&&prior.checker.source_commit===M.checker.source_commit);
 const ps=M.providers.concat(M.supplemental_providers),names=new Set(ps.map(p=>p.module));
 ck("exact11_distinct_provider_names",M.providers.length===9&&M.supplemental_providers.length===2&&names.size===11);
 ck("provider_source_imports_exact",ps.every(p=>eq(imports(body(p.source)),p.imports)));
 ck("recursive_provider_closure",ps.every(p=>p.imports.every(x=>names.has(x)||x==="Std"||x==="Lean")));
 let available=new Set([...names,"Std","Lean"]);const targetClosure=[];
 for(const t of M.targets){targetClosure.push({module:t.module,imports:t.imports,available:t.imports.every(x=>available.has(x))});available.add(t.module);}
 ck("target_order_topological",targetClosure.every(x=>x.available),targetClosure);
 ck("target_and_provider_disjoint",M.targets.every(t=>!names.has(t.module))&&new Set(M.targets.map(t=>t.module)).size===4);
 for(const t of M.targets){
  ck("target_imports_"+t.module,eq(imports(body(t.source)),t.imports)&&eq(imports(body(t.audit)),[t.module])&&eq(t.audit_imports,[t.module]));
  const qualify=n=>n.includes(".")?n:t.module+"."+n;
  const sp=[...body(t.source).matchAll(/^#print axioms (.+)$/gm)].map(m=>qualify(m[1]));
  const ap=[...body(t.audit).matchAll(/^#print axioms (.+)$/gm)].map(m=>qualify(m[1]));
  ck("target_complete_endpoint_binding_"+t.module,eq(sp,t.axiom_endpoints)&&eq(ap,t.axiom_endpoints)&&t.native_prior_calls===0,{count:t.axiom_endpoints.length});
 }
 ck("ten_new_endpoints_twelve_maximum_gates",M.targets.reduce((s,t)=>s+t.axiom_endpoints.length,0)===10&&M.targets.length*3===12);
 for(const p of M.supplemental_providers){
  const receipt=JSON.parse(body(p.receipt));
  ck("supplemental_original_receipt_"+p.module,eq(receipt,p.accepted_receipt)&&receipt.module===p.module&&receipt.status==="PASS"&&eq(receipt.stages.map(x=>x.stage),["compile","official-replay","imported-full-audit"])&&receipt.stages.every(x=>x.returncode===0&&!x.timeout)&&["source","audit","object"].every(k=>pinEqual(p[k],receipt[k].identity))&&Object.values(receipt.observed_axioms).every(xs=>xs.every(x=>M.allowed_axioms.includes(x))));
 }
 const cp=M.supplemental_providers[0],sp=M.supplemental_providers[1],descriptor=JSON.parse(body(cp.carrier)),am=JSON.parse(body(cp.archive_manifest));
 ck("cp523_selected_original_object",cp.module==="P196.Direct196Nongrowth.Earlier000FourthOutputNine"&&cp.source.git_blob==="97671584b67ccd23d7a1abf64341f0b1054c8eba"&&cp.object.bytes===702344&&cp.object.git_blob==="e1d29aabfdefd5548a9d37c58028c8612b3133ac");
 ck("cp523_original_carrier_binding",eq(descriptor.archive,cp.archive)&&eq(descriptor.parts,cp.parts)&&pinEqual(descriptor.manifest,cp.archive_manifest));
 ck("six_ordered_base64_parts",cp.parts.length===6&&cp.parts.every((p,i)=>p.order===i&&id(body(p),p)&&/^[A-Za-z0-9+/]*={0,2}$/.test(body(p)))&&cp.parts.reduce((s,p)=>s+p.bytes,0)*3/4===cp.archive.bytes);
 const memberNames=[cp.member_prefix+"/lib/"+cp.module.replace(/\./g,"/")+".olean",cp.member_prefix+"/RESULT.json"];
 ck("cp523_original_manifest_members",am.member_count===77&&am.members.length===77&&new Set(am.members.map(x=>x.path)).size===77&&memberNames.every((n,i)=>{const a=am.members.find(x=>x.path===n);return a&&pinEqual(a,i===0?cp.object:cp.receipt);}));
 ck("spatial_original_receipt_and_transport",sp.module==="P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial"&&sp.source.git_blob==="e743a002334414ab895840ce6c51bb923dcdc785"&&sp.object.git_blob==="69e93739d009df131ee8840f6f5320c316d072bd"&&sp.transport.git_blob==="a6666a18eac236f2909e613a13df4b1ba0372da9"&&id(body(sp.transport),sp.transport)&&/^[A-Za-z0-9+/]*={0,2}$/.test(body(sp.transport).trim()));
 ck("twelve_baseline_helpers_literal",data.helpers.length===12&&data.helpers.every(x=>x.equal));
 ck("runner17_patch_inverse",data.delta.runner.patches.length===17&&data.delta.runner.forward&&data.delta.runner.inverse);
 ck("workflow10_patch_inverse",data.delta.workflow.patches.length===10&&data.delta.workflow.forward&&data.delta.workflow.inverse);
 ck("unchanged_exporter",H.identity(data.Exporter).computed_git_blob==="504e92d4be17cc2ec26d10fe358d12a8416e7c8b");
 ck("workflow_selected_pins",[H.identity(data.Runner).computed_git_blob,H.identity(data.Manifest).computed_git_blob,H.identity(data.Cache).computed_git_blob,H.identity(data.Exporter).computed_git_blob].every(x=>W.includes(x)));
 ck("workflow_original_donor_and_serial_concurrency",W.includes('artifact-ids: "18135378743"')&&W.includes('run-id: "52501904599"')&&W.includes("group: serotine90-incoming-continuation")&&W.includes("cancel-in-progress: false")&&W.includes("timeout-minutes: 60"));
 ck("fresh_qualified_evidence_path",W.includes('$RUNNER_TEMP/p196-g9-original-provider-first-native-evidence')&&R.includes("out.mkdir(parents=True, exist_ok=False)")&&!W.includes("p196-std-scalar-first-native-evidence"));
 ck("new_dependency_list_forwarded",R.includes('"accepted_new_modules": list(accepted_new)')&&R.includes('accepted_new.append({"module": target["module"], "receipt_path": str(child_path),')&&body(M.driver.identity).includes('if receipt["status"]!="PASS": raise RuntimeError("Prior new module not accepted")'));
 ck("first_required_failure_aborts",R.includes('raise RuntimeError("First required G9 target failed; dependent targets stay uninvoked")')&&!R.slice(R.indexOf('result["plans"] = []')).includes("\n                continue"));
 ck("source_object_and_axiom_acceptance_guards",R.includes('if obj_pin["bytes"] <= 0:')&&R.includes('if set(child["observed_axioms"]) != set(target["axiom_endpoints"]):')&&R.includes('protected.append((pathlib.Path(child["object"]["path"]), obj_pin))'));
 ck("bounded_copy_only_export",data.Exporter.includes('if receipt["status"] == "PASS":')&&data.Exporter.includes("gzip.compress(data, mtime=0)")&&!data.Exporter.includes("subprocess")&&!data.Exporter.includes("urllib"));
 return {schema:"P196_G9_ACDE_INDEPENDENT_CONTROL_FIRST_V1",passed:checks.filter(x=>x.pass).length,total:checks.length,checks,native_calls:0,python_parser_calls:0,object_decode_calls:0,artifact_downloads:0,ref_mutations:0};
})
