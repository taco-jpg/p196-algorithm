function(d,H){
 const checks=[],ck=(label,p)=>{checks.push({label,pass:!!p});if(!p)throw Error(label);};
 const norm=x=>x&&typeof x==="object"?Array.isArray(x)?x.map(norm):Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),ints=n=>typeof n==="number"&&Number.isInteger(n);
 const order=d.contract.current_compiled_order,specs=d.contract.COLLISION_PROVIDER_SPECS,pins=d.contract.COLLISION_EVIDENCE_PINS,decoded={};
 ck("fixed two targets",eq(specs.map(s=>s.original_target_index),[2,5]));
 ck("exact compiled order",eq(d.providers.compiled_proof_providers.map(s=>s.module),order));
 const expected=d.providers.accepted_pairs.map(x=>x.module).concat(order.slice(0,3)).sort();
 ck("exact available15",d.available.length===15&&new Set(d.available).size===15&&eq([...d.available].sort(),expected));
 for(const[i,s]of specs.entries()){const row=d.providers.compiled_proof_providers[3+i];for(const k of ["module","source","object","imports","original_receipt"])ck("row"+i+" "+k,eq(row[k],s[k]));ck("prerequisites"+i,s.imports.every(m=>d.available.includes(m))&&!d.available.includes(s.module));}
 ck("three evidence keys",eq(Object.keys(d.evidence).sort(),Object.keys(pins).sort()));
 for(const[k,p]of Object.entries(pins)){const x=d.evidence[k];ck("evidence schema "+k,eq(Object.keys(x).sort(),["full_text","identity"]));ck("evidence pin "+k,eq(x.identity,p));ck("evidence bytes "+k,eq(H.id(x.full_text),p));decoded[k]=JSON.parse(x.full_text);}
 const a=decoded.root_adoption,pass="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS";
 const ae={schema:"ROOT361_NATIVE_SIX_PARTIAL_ADOPTION_V1",status:"ADOPT_TWO_FULL_PASS_PRESERVE_TWO_REJECTIONS_TWO_UNENTERED",run_id:53192185183,job_id:164719864448,run_attempt:1,head:"63bde8be6331babdc23a702813b3567f464e534c",check_count:55};
 for(const[k,v]of Object.entries(ae))ck("adoption "+k,a[k]===v);
 ck("55 original checks",a.checks.length===55&&a.checks.every(x=>x.passed===true));
 ck("only2and5 accepted",eq(a.adopted.map(x=>x.target),[2,5])&&eq(a.accepted_receipts,[pins.base_receipt,pins.physical_receipt]));
 ck("other original outcomes retained",a.rejected.length===2&&a.unentered.length===2&&a.unentered.every(x=>x.status==="UNENTERED_BLOCKED"&&x.invocations===0&&x.original_entry===null&&x.verification_status===null));
 for(const[i,k]of ["base_receipt","physical_receipt"].entries()){
 const r=decoded[k],s=specs[i],b=r.original_entry.binding;
 const es={schema:"FFBA_ROOT361_ORIGINAL_TARGET_V1",module:s.module,source:s.source,source_after:s.source,object:s.object,imports:s.imports,source_catalog_index:s.original_target_index-1,source_commit:a.head,input_manifest:a.manifest,invocations:1,status:pass,verification_status:pass,transport_status:"ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",source_entry_claim_created:true,root_original_binding_exists:true,root_original_binding_validated:true,source_entry_claim_created_by_runner:false,local_exclusive_intent_created:true,compile_preserved_before_checker:true,provider_source_objects_unchanged:true,accepted_provider_compiles:0,accepted_provider_replays:0,expected_existing_api_type_checks:[]};
 for(const[n,v]of Object.entries(es))ck(k+" "+n,eq(r[n],v));
 ck(k+" strict counters",ints(r.invocations)&&ints(r.source_catalog_index)&&ints(r.accepted_provider_compiles)&&ints(r.accepted_provider_replays));
 ck(k+" full source",eq(H.id(r.exact_source_utf8),s.source));
 const audits=b.ordered_audits;ck(k+" audit count",audits.length===[1,4][i]&&r.expected_public_theorem_audits===audits.length&&r.expected_imported_axiom_reports===audits.length);
 const auditSource="import "+s.module+"\n\n"+audits.map(x=>"#print axioms "+x).join("\n\n")+"\n";
 ck(k+" imported types",r.imported_audit_source_utf8===auditSource&&eq(H.id(auditSource),r.imported_api_type_checks.source)&&eq(r.imported_api_type_checks.names,[])&&r.imported_api_type_checks.passed===true);
 ck(k+" stage set",eq(Object.keys(r.stages).sort(),["compile","imported_axiom_audit","official_checker"]));
 for(const[n,t]of Object.entries(r.stages)){ck(k+" stage "+n,t.status==="COLLECTED"&&t.process_created===true&&ints(t.exit_code)&&t.exit_code===0&&t.wall_timeout===false);for(const v of ["stdout","stderr"])ck(k+" stream "+n+" "+v,eq(H.id(t[v]),t[v+"_identity"]));}
 const axioms=i===0?["propext"]:[],audit={passed:true,reports:audits.map(name=>({name,axioms})),expected:audits};
 const out=audits.map(n=>i===0?"'"+n+"' depends on axioms: [propext]\n":"'"+n+"' does not depend on any axioms\n").join("");
 ck(k+" actual axioms",eq(r.inline_axiom_audit,audit)&&eq(r.imported_axiom_audit,audit)&&r.stages.compile.stdout===out&&r.stages.imported_axiom_audit.stdout===out);
 ck(k+" checker module",r.stages.official_checker.stdout==="replaying "+s.module+"\n");
 ck(k+" unchanged object",r.object_versions.length>0&&r.object_versions.every(v=>eq(v.identity,s.object)));
 ck(k+" unchanged runtime",eq(r.runtime_integrity_before,r.runtime_integrity_after)&&r.runtime_integrity_before.status==="EXACT"&&r.runtime_integrity_before.standard_object_count===1471);
 const be={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:"taco-jpg/p196-algorithm",run_id:String(a.run_id),run_attempt:1,job_id:a.job_id,head:a.head,module:s.module,source:s.source,manifest:a.manifest,max_original_compiler_entries:1,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"};
 for(const[n,v]of Object.entries(be))ck(k+" binding "+n,eq(b[n],v));
 const e=r.original_entry;ck(k+" original entry flags",e.created_by_this_controller===false&&e.readback_complete===true&&e.repository_write_by_runner===false&&e.source_invocations===0);
 const plans=b.direct_project_dependency_plan,res=e.resolved_project_providers_before_entry;ck(k+" plan sizes",plans.length===s.imports.length&&res.length===plans.length);
 for(let j=0;j<plans.length;j++){const p=d.providers.accepted_pairs.find(x=>x.module===s.imports[j]),w={kind:"COPIED_EXACT_PROVIDER",module:p.module,source:p.source,object:p.object};ck(k+" original copied edge"+j,eq(plans[j],w)&&eq(res[j],{...w,resolution:"EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"}));}
 const ad=a.adopted[i];for(const[n,v]of Object.entries({target:s.original_target_index,module:s.module,source:s.source,object:s.object,audits,status:pass,compile_carrier:r.compile_carrier,final_carrier:r.final_carrier}))ck(k+" adopted "+n,eq(ad[n],v));
 ck(k+" original immutable carriers",r.compile_carrier.immutable_overwrite===false&&r.final_carrier.immutable_overwrite===false);
 }
 return{checks,decoded};
}
