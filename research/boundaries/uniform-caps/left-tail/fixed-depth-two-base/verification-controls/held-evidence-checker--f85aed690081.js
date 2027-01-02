function checkCa2Current17Evidence(input, H) {
 const records=[]; const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const check=(label,test)=>{records.push({label,passed:!!test});if(!test)throw Error(label);};
 const {providers:p,specs,evidencePins:pins,nativeExpected:ex,runtime,target,excluded,basisProviderId,baseProviders}=input;
 check("exact 20 copies",p.count===20&&p.accepted_pairs.length===12&&p.compiled_proof_providers.length===8);
 check("old 12 copies literal",eq(p.accepted_pairs,baseProviders.accepted_pairs));
 check("old five compiled copies literal",eq(p.compiled_proof_providers.slice(0,5),baseProviders.compiled_proof_providers));
 check("new three exact order",eq(p.compiled_proof_providers.slice(5),specs));
 check("old qualification fields literal",["canonical_provider_records","original_first_eight_qualified_receipts","authorities","runtime","accepted_factor_evidence","accepted_weighted_original_evidence","accepted_weighted_transport_evidence","accepted_collision_original_evidence","accepted_collision_transport_evidence"].every(k=>eq(p[k],baseProviders[k])));
 check("exact evidence key set",eq(Object.keys(p.accepted_current17_original_and_transport_evidence).sort(),Object.keys(pins).sort()));
 check("catalog evidence pins",eq(p.accepted_current17_evidence_pins,pins));
 const d={}; for(const [k,pin]of Object.entries(pins)){const e=p.accepted_current17_original_and_transport_evidence[k];check(k+" wrapper keys",eq(Object.keys(e).sort(),["full_text","identity"]));check(k+" pinned identity",eq(e.identity,pin));check(k+" complete text hash",eq(H.id(e.full_text),pin));d[k]=JSON.parse(e.full_text);}
 const ad=d.root_adoption,ma=d.materialization;
 for(const[k,v]of Object.entries({schema:"P196_ROOT361_CURRENT17_TERMINAL_ADOPTION_V1",status:"THREE_FULL_PASS_ADOPTED_ONE_COMPILE_TIMEOUT_RETAINED",repository:"taco-jpg/p196-algorithm",branch:"main",run_id:53201141309,job_id:164748337072,run_attempt:1,head:"01e404d03941df37e7bced42de7004e15fc095a2",provider_catalog:basisProviderId,manifest:ex[0].input_manifest,source_catalog:ex[0].source_catalog,unentered:[],inline_public_audits:16,imported_public_audits:16,accepted_provider_compiles:0,accepted_provider_replays:0,native_source_invocations:4,no_full_collision_theorem_admitted:true}))check("adoption "+k,eq(ad[k],v));
 check("adoption 3pass 1reject",ad.adopted.length===3&&ad.rejected.length===1);
 for(const[k,v]of Object.entries({schema:"P196_CURRENT17_THREE_ACCEPTED_OBJECT_MATERIALIZATION_V1",status:"ALL_THREE_PHYSICAL_CARRIERS_VERIFIED",original_mathematical_adoption:pins.root_adoption.git_blob,payload_commit:"9467d3918ac88b95debd7e5b9c8a1e8907beea09",accepted_source_recompilations:0,new_mathematical_theorems:0,original_proof_endpoint_reads:0,source_entries:0}))check("materialization "+k,eq(ma[k],v));
 check("three physical rows",ma.rows.length===3);
 const available=new Set([...baseProviders.accepted_pairs,...baseProviders.compiled_proof_providers].map(x=>x.module));
 const audits=(stage,names)=>{const reports=[...(stage.stdout+"\n"+stage.stderr).matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(x=>({name:x[1],axioms:x[2]?x[2].split(",").map(t=>t.trim()):[]}));return{passed:stage.exit_code===0&&!stage.wall_timeout&&eq(reports.map(x=>x.name),names)&&reports.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))),reports,expected:names};};
 for(let i=0;i<3;i++){
 const q=specs[i],k=q.evidence_key,r=d[k+"_native"],tr=d[k+"_transport"],ph=d[k+"_physical"],m=ma.rows[i],e=ex[i],a=ad.adopted[i],t=q.transport;
 check(k+" topological",!available.has(q.module)&&q.imports.every(x=>available.has(x)));
 for(const[f,v]of Object.entries({no_compile:true,no_replay:true,original_invocations:1,qualified_receipt:pins[k+"_native"],original_receipt:pins[k+"_native"],root_adoption:pins.root_adoption}))check(k+" provider "+f,eq(q[f],v));
 for(const[f,v]of Object.entries({schema:e.receipt_schema,module:q.module,source:q.source,source_after:q.source,object:q.object,imports:q.imports,invocations:1,status:"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",verification_status:"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",entry_kind:q.original_entry_kind,source_commit:e.source_commit,source_catalog:e.source_catalog,source_catalog_index:e.source_catalog_index,input_manifest:e.input_manifest,original_catalog_sequence:e.original_catalog_sequence,accepted_provider_compiles:0,accepted_provider_replays:0,source_entry_claim_created_by_runner:false,root_original_binding_validated:true,provider_source_objects_unchanged:true,compile_preserved_before_checker:true,runtime_integrity_before:runtime,runtime_integrity_after:runtime}))check(k+" native "+f,eq(r[f],v));
 check(k+" original entry kind",r.entry_kind===e.entry_kind);
 check(k+" original complete source",eq(H.id(r.exact_source_utf8),q.source));
 check(k+" literal imports",eq([...r.exact_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),q.imports));
 const names=q.ordered_audits;
 for(const[f,v]of Object.entries({expected_public_theorem_audits:names.length,expected_imported_axiom_reports:names.length,expected_existing_api_type_checks:[],canonical_new_mathematics_credit:0,imported_audit_source_utf8:q.imported_audit_source_utf8}))check(k+" audit "+f,eq(r[f],v));
 check(k+" imported type names",eq(r.imported_api_type_checks.names,[])&&r.imported_api_type_checks.passed===true);
 check(k+" audit source hash",eq(H.id(r.imported_audit_source_utf8),r.imported_api_type_checks.source));
 check(k+" exact three stages",eq(Object.keys(r.stages).sort(),["compile","imported_axiom_audit","official_checker"]));
 for(const[sn,st]of Object.entries(r.stages)){
  for(const[f,v]of Object.entries({status:"COLLECTED",process_created:true,exit_code:0,wall_timeout:false,argv:e.stage_argv[sn]}))check(k+" "+sn+" "+f,eq(st[f],v));
  for(const stream of ["stdout","stderr"])check(k+" "+sn+" "+stream+" fullhash",eq(H.id(st[stream]),st[stream+"_identity"]));
 }
 for(const[sn,an]of [["compile","inline_axiom_audit"],["imported_axiom_audit","imported_axiom_audit"]]){const got=audits(r.stages[sn],names);check(k+" exact actual "+an,got.passed&&eq(got,r[an]));}
 check(k+" deduplicated same original object",r.object_versions.length===1&&r.object_versions[0].stage==="compile"&&eq(r.object_versions[0].identity,q.object));
 const en=r.original_entry;for(const[f,v]of Object.entries({commit:e.original_entry_commit,binding_path:e.original_entry_path,binding_identity:e.original_entry_identity,readback_complete:true,created_by_this_controller:false,repository_write_by_runner:false,once_only_claim_remains_held_on_any_failure:true}))check(k+" authority "+f,eq(en[f],v));
 check(k+" authority literal schema",en.binding.schema===e.original_entry_schema);check(k+" authority source",eq(en.binding.source,q.source));check(k+" authority audits",eq(en.binding.ordered_audits,names));check(k+" historical zero entry preserved",eq(en.original_run_authority??null,e.original_run_authority));
 for(const[f,v]of Object.entries({target:i+1,module:q.module,source:q.source,object:q.object,imports:q.imports,audits:names,receipt:q.qualified_receipt,status:"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",compile_carrier:e.compile_carrier,final_carrier:e.final_carrier}))check(k+" adopted "+f,eq(a[f],v));
 check(k+" both original carriers",eq(r.compile_carrier,e.compile_carrier)&&eq(r.final_carrier,e.final_carrier));
 for(const[f,v]of Object.entries({key:k,module:q.module,source:q.source,object:q.object,payload:t.payload,transport_receipt:pins[k+"_transport"],physical_receipt:pins[k+"_physical"],descriptor:t.descriptor??null}))check(k+" materialized "+f,eq(m[f],v));
 check(k+" exact transport pin",eq(q.exact_transport_receipt,m.transport_receipt));check(k+" exact physical pin",eq(q.full_binary_readback,m.physical_receipt));
 check(k+" exact publication",eq(q.raw_object_publication,{commit:ma.payload_commit,path:m.payload_path,payload:m.payload}));
 for(const[f,v]of Object.entries({repository:"taco-jpg/p196-algorithm",source:q.source,object:q.object,original_full_PASS_receipt:q.qualified_receipt,Root_adoption:q.root_adoption,original_head:q.original_head,current_head:m.head,current_attempt:1,artifact_id:r.compile_carrier.artifact_id,artifact_name:r.compile_carrier.artifact_name,outer_archive:r.compile_carrier.outer_archive,package:r.compile_carrier.package,package_member:r.compile_carrier.package_member,extracted_member:"object/"+q.module.replaceAll(".","/")+".olean"}))check(k+" transport "+f,eq(tr[f],v));
 check(k+" original run join",String(tr.original_run)===q.original_run);check(k+" transport run join",String(tr.current_run)===String(m.run));
 for(const z of ["compiler_invocations","checker_invocations","provider_rebuilds","source_entries","repository_mutations","request_retries","original_job_log_endpoint_reads","archive_extractions_to_filesystem","non_object_tar_file_contents_read"])check(k+" zero "+z,tr[z]===0);
 for(const[f,v]of Object.entries({label:["activation_commit","artifact_metadata","artifact_zip","signed_artifact_zip"],method:["GET","GET","GET","GET"],status:[200,200,302,200],authorization_attached:[true,true,true,false]}))check(k+" requests "+f,eq(tr.requests.map(x=>x[f]),v));
 check(k+" redirect boundary",tr.signed_redirect_authorization_forwarded===false&&tr.limits.http_requests===4&&tr.limits.signed_redirects===1);
 for(const[f,v]of Object.entries({schema:"P196_EXACT_ACCEPTED_OBJECT_PHYSICAL_READBACK_V1",status:"EXACT_FULL_BYTES_PASS",repository:"taco-jpg/p196-algorithm",module:q.module,source:q.source,accepted_object:q.object,payload:t.payload,carrier_kind:t.kind,commit:ma.payload_commit,path:m.payload_path,encoding:"base64",full_base64_equal:true,full_decoded_payload_identity_checked:true,original_acceptance:q.root_adoption,original_compile_receipt:q.qualified_receipt,transport_receipt:q.exact_transport_receipt,descriptor:t.descriptor??null,proof_replays:0}))check(k+" physical "+f,eq(ph[f],v));
 if(t.kind==="RAW_GIT"){check(k+" raw payload identity",eq(t.payload,q.object));check(k+" raw schema",tr.schema==="P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1");check(k+" raw status",tr.status==="EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION");}
 else{
 const z=d[k+"_descriptor"];
 check(k+" bounded sentinel",t.maximum_decoded_bytes===q.object.bytes+1);check(k+" descriptor pin",eq(t.descriptor,pins[k+"_descriptor"]));
 for(const[f,v]of Object.entries({schema:"P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1",status:"EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION",descriptor:t.descriptor,compressed_payload:t.payload,compressed_roundtrip_verified:true}))check(k+" zlib "+f,eq(tr[f],v));
 check(k+" exact decode algorithm",tr.output_transport.kind===t.kind&&tr.output_transport.algorithm==="zlib"&&tr.output_transport.wbits===15&&tr.output_transport.maximum_decoded_bytes===t.maximum_decoded_bytes);
 for(const[f,v]of Object.entries({schema:"p196-exact-zlib-object-carrier-v1",algorithm:"zlib",byte_verification:"ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED",object:q.object,compressed:t.payload,original_full_PASS_receipt:q.qualified_receipt,Root_adoption:q.root_adoption,original_path:tr.extracted_member}))check(k+" descriptor "+f,eq(z[f],v));
 }available.add(q.module);
 }
 const old=d.timeout_receipt,f=old.stages.compile;
 check("exact timeout predecessor source",eq(old.source,target.predecessor.source));check("timeout consumed and excluded",excluded.includes(old.source.git_blob)&&target.source.git_blob!==old.source.git_blob);
 for(const[k,v]of Object.entries({status:"COMPILE_OR_INLINE_AUDIT_REJECTED",invocations:1}))check("timeout "+k,eq(old[k],v));
 check("timeout compile only",eq(Object.keys(old.stages),["compile"]));for(const[k,v]of Object.entries({status:"COLLECTED",process_created:true,wall_timeout:true,exit_code:-9,elapsed_seconds:1200.0291354600001,stdout:"",stderr:""}))check("timeout compile "+k,eq(f[k],v));
 check("timeout no object",old.object==null&&eq(old.object_versions??[],[]));check("timeout adopted rejection",eq(ad.rejected[0].receipt,pins.timeout_receipt)&&ad.rejected[0].object_emitted===false);
 check("timeout original global claim held",old.original_entry.binding.original_global_entry_path===target.predecessor.original_global_entry_path);check("timeout consumed current claim held",old.original_entry.binding_path===target.predecessor.consumed_current_entry_path);
 check("timeout original source bytes",eq(H.id(old.exact_source_utf8),old.source));check("timeout original stdout bytes",eq(H.id(f.stdout),f.stdout_identity));check("timeout original stderr bytes",eq(H.id(f.stderr),f.stderr_identity));
 check("final exact20 closure",available.size===20);return{comparison_count:records.length,failures:records.filter(x=>!x.passed),records};
}
