(function verify(input,H) {
 const I=input.interface,C=input.catalogue,G=I.globals,P=G.GENERIC_PROVIDER_SPECS,pins=G.GENERIC_EVIDENCE_PINS,D={},checks=[];
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 function check(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
 function same(name,a,b){check(name,eq(a,b));}
 function fields(name,a,b){for(const[k,v]of Object.entries(b))same(name+"."+k,a[k],v);}
 const PASS="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",modules=P.map(p=>p.module),available=new Set(),local=new Set(),receipts=[];
 same("interface",I.function,"validate_accepted_generic_originals(available)");
 same("modules",modules,["P196.OriginalCountObserver.SubsetFibreInverse","P196.OriginalCountObserver.SubsetFibrePrefixMatching"]);
 fields("catalogue",C,{schema:"ORIGINAL196_GENERIC_FIBRE_TWO_ORIGINAL_PASS_COPY_CATALOG_V1",status:"EXACT_TWO_ACCEPTED_COPIES_NO_LEGACY_SUBSTITUTION",count:2,required_union:2,compiled_proof_providers:P,accepted_pairs:[],native_inline_providers:[],donors:[],authorities:{},unused_providers:0,topological_order:modules,project_edges:[{module:modules[1],dependency:modules[0]}],standard_roots:["Std"],runtime:G.COPY_RUNTIME,source_bytes:P.reduce((a,p)=>a+p.source.bytes,0),object_bytes:P.reduce((a,p)=>a+p.object.bytes,0)});
 same("evidence.keys",Object.keys(C.accepted_generic_evidence).sort(),Object.keys(pins).sort());same("evidence.count",Object.keys(pins).length,7);
 for(const[n,pin]of Object.entries(pins)){const e=C.accepted_generic_evidence[n];same(n+".keys",Object.keys(e).sort(),["full_text","identity"]);same(n+".pin",e.identity,pin);same(n+".fullbytes",H.id(e.full_text),pin);D[n]=JSON.parse(e.full_text);}
 const a=D.foundationAdoption;
 fields("adoption",a,{schema:"P196_NATIVE_THREE_ROOT_ORIGINAL_RESULT_ADOPTION_V1",status:"ALL_THREE_ORIGINAL_FULL_PASS_ADOPTED",run_attempt:1,accepted_provider_rebuilds:0,accepted_provider_replays:0,original_log_endpoint_consumed:true});
 const roles=[["inverse","inverseReceipt","inverseTransport","inversePhysical"],["prefix","prefixReceipt","prefixTransport","prefixPhysical"]];
 for(let i=0;i<2;i++){
  const [name,rn,tn,pn]=roles[i],p=P[i],r=D[rn],tr=D[tn],rb=D[pn],b=r.original_entry.binding,e=r.original_entry,tp=p.transport,cc=r.compile_carrier;
  check(name+".notinstalled",!local.has(p.module));check(name+".depsready",p.imports.every(x=>x==="Std"||local.has(x)));
  fields(name+".spec",p,{imports:i===0?["Std"]:[modules[0]],no_compile:true,no_replay:true,status:"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY",qualified_receipt:pins[rn],root_adoption:pins.foundationAdoption});
  same(name+".auditcount",p.ordered_audits.length,i===0?5:9);
  fields(name+".receipt",r,{schema:"FFBA_ROOT361_ORIGINAL_TARGET_V1",module:p.module,source:p.source,source_after:p.source,object:p.object,imports:p.imports,invocations:1,status:PASS,verification_status:PASS,transport_status:"ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",source_commit:p.original_head,source_catalog_index:i+1,source_entry_claim_created:true,root_original_binding_exists:true,root_original_binding_validated:true,compile_preserved_before_checker:true,provider_source_objects_unchanged:true,accepted_provider_compiles:0,accepted_provider_replays:0,expected_public_theorem_audits:p.ordered_audits.length,expected_imported_axiom_reports:p.ordered_audits.length,expected_existing_api_type_checks:[],imported_audit_source_utf8:p.imported_audit_source_utf8,verification_scope:"PUBLIC_THEOREM_AUDITS",proof_claim:"EXACT_ORDERED_AUDITED_THEOREMS_ONLY"});
  same(name+".fullsource",H.id(r.exact_source_utf8),p.source);
  same(name+".stages",Object.keys(r.stages).sort(),["compile","imported_axiom_audit","official_checker"]);
  check(name+".objectversions.nonempty",r.object_versions.length>0);r.object_versions.forEach((v,j)=>same(name+".objectversion."+j,v.identity,p.object));
  for(const[sn,s]of Object.entries(r.stages)){fields(name+"."+sn,s,{status:"COLLECTED",process_created:true,exit_code:0,wall_timeout:false});for(const k of ["stdout","stderr"])same(name+"."+sn+"."+k,H.id(s[k]),s[k+"_identity"]);}
  check(name+".checker.module",r.stages.official_checker.stdout.includes("replaying "+p.module));
  for(const[ak,sn]of [["inline_axiom_audit","compile"],["imported_axiom_audit","imported_axiom_audit"]]){
   const s=r.stages[sn],reports=[],re=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;
   for(const m of (s.stdout+"\n"+s.stderr).matchAll(re))reports.push({name:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)});
   same(name+"."+ak+".names",reports.map(x=>x.name),p.ordered_audits);check(name+"."+ak+".axioms",reports.every(x=>x.axioms.length===0));same(name+"."+ak+".report",r[ak],{passed:true,reports,expected:p.ordered_audits});
  }
  const rt=r.runtime_integrity_before;same(name+".runtime.unchanged",rt,r.runtime_integrity_after);
  fields(name+".runtime",rt,{status:"EXACT",standard_catalog:G.COPY_RUNTIME.standard_object_catalog,standard_object_count:1471,lean_sha256:G.COPY_RUNTIME.compiler_sha256});same(name+".runtime.checker",rt.checker_identity.sha256,G.COPY_RUNTIME.checker_sha256);
  fields(name+".entry",e,{readback_complete:true,source_invocations:0,created_by_this_controller:false,repository_write_by_runner:false,local_status:"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"});
  fields(name+".binding",b,{module:p.module,source:p.source,run_id:p.original_run,run_attempt:1,head:p.original_head,ordered_audits:p.ordered_audits,max_original_compiler_entries:1,manifest:r.input_manifest,source_catalog:r.source_catalog});
  let plans=[],resolved=[];
  if(i===1){const p0=P[0],r0=receipts[0],plan={kind:"PLANNED_EARLIER_FRESH_TARGET",module:p0.module,source:p0.source,target_index:2,ordered_audits:p0.ordered_audits,verification_scope:"PUBLIC_THEOREM_AUDITS",required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};plans=[plan];resolved=[{...plan,object:p0.object,resolution:"SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",original_binding_commit:r0.original_entry.commit,final_local_receipt:p0.qualified_receipt,compile_carrier:r0.compile_carrier,final_carrier:r0.final_carrier}];same(name+".same.run",p.original_run,p0.original_run);same(name+".same.head",p.original_head,p0.original_head);}
  same(name+".original.plan",b.direct_project_dependency_plan,plans);same(name+".original.resolution",e.resolved_project_providers_before_entry,resolved);
  const hits=a.results.filter(v=>v.module===p.module);same(name+".adoption.unique",hits.length,1);same(name+".adoption.run",String(a.run_id),p.original_run);same(name+".adoption.head",a.head,p.original_head);
  fields(name+".adoption.result",hits[0],{source:p.source,object:p.object,imports:p.imports,receipt:p.qualified_receipt,status:PASS,ordered_audits:r.inline_axiom_audit.reports,original_entry_commit:e.commit,original_entry_binding:e.binding_identity,compile_carrier:r.compile_carrier,final_carrier:r.final_carrier});
  same(name+".adoption.manifest",a.frozen_manifest,r.input_manifest);same(name+".adoption.catalogue",a.source_catalog,r.source_catalog);
  fields(name+".transport.spec",tp,{kind:"RAW_GIT",payload:p.object,raw_object:p.object,original_receipt:p.qualified_receipt,transport_receipt:pins[tn],physical_readback:pins[pn]});
  fields(name+".transport",tr,{schema:"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1",status:"EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION",source:p.source,object:p.object,controller:G.GENERIC_TRANSPORT_CONTROLLERS[name],original_full_PASS_receipt:p.qualified_receipt,Root_adoption:p.root_adoption,original_head:p.original_head,artifact_id:cc.artifact_id,artifact_name:cc.artifact_name,outer_archive:cc.outer_archive,package:cc.package,package_member:cc.package_member,extracted_member:"object/"+p.module.replaceAll(".","/")+".olean",current_attempt:1,chunk_bytes:16384,chunk_count:Math.ceil(p.object.bytes/16384),signed_redirect_authorization_forwarded:false});
  same(name+".transport.run",String(tr.original_run),p.original_run);
  for(const k of ["compiler_invocations","checker_invocations","source_entries","provider_rebuilds","original_job_log_endpoint_reads","repository_mutations","archive_extractions_to_filesystem","non_object_tar_file_contents_read","request_retries"])same(name+".transport.zero."+k,tr[k],0);
  check(name+".requests.count",tr.requests.length===3||tr.requests.length===4);same(name+".requests.roles",tr.requests.slice(0,3).map(x=>x.label),["activation_commit","artifact_metadata","artifact_zip"]);
  tr.requests.forEach((x,j)=>same(name+".request."+j+".method",x.method,"GET"));tr.requests.slice(0,3).forEach((x,j)=>same(name+".request."+j+".auth",x.authorization_attached,true));
  same(name+".request.0.status",tr.requests[0].status,200);same(name+".request.1.status",tr.requests[1].status,200);
  if(tr.requests.length===4){check(name+".redirect",[301,302,303,307,308].includes(tr.requests[2].status));fields(name+".signed",tr.requests[3],{label:"signed_artifact_zip",status:200,authorization_attached:false});}else same(name+".direct",tr.requests[2].status,200);
  fields(name+".physical",rb,{schema:"P196_EXACT_GIT_CARRIER_PHYSICAL_READBACK_V1",repository:"taco-jpg/p196-algorithm",encoding:"base64",all_bytes_exact:true,identity:p.object,original_Pass_object:p.object,transport_receipt:pins[tn],accepted_original_receipt:p.qualified_receipt,root_adoption:p.root_adoption,ref:tp.publication_ref,path:tp.repository_path,original_native_log_endpoint_reads:0,compiler_invocations:0,provider_rebuilds:0});
  receipts.push(r);local.add(p.module);
 }
 same("caller.unmodified",available.size,0);same("local.complete",[...local],modules);
 const s=input.helper;
 same("one.function",(s.match(/^def /gm)||[]).length,1);
 check("function.name",s.startsWith("def validate_accepted_generic_originals(available):\n"));
 check("return.decoded",s.endsWith("    return decoded\n"));
 check("no.caller.mutation",!/\bavailable\.(add|update|remove|discard|clear|pop)\s*\(/.test(s));
 check("no.io.process",!/\b(open|exec|eval|compile|subprocess|requests|urllib|popen|socket)\s*[.(]/i.test(s));
 check("no.global.flag",!/^    global /m.test(s));
 check("no.definition.time.action",s.split("\n").slice(1).every(x=>x===""||/^ +/.test(x)));
 check("local.set.copy",s.includes("local_available = set(available)"));
 check("same.run.edge",s.includes("SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED"));
 check("correct.run_attempt",s.includes('a["run_attempt"] != 1'));
 check("correct.adoption.audit.shape",s.includes('hits[0]["ordered_audits"] != r["inline_axiom_audit"]["reports"]'));
 check("current.physical.schema",s.includes("P196_EXACT_GIT_CARRIER_PHYSICAL_READBACK_V1"));
 check("hash.before.decode",s.indexOf("checked(raw, pin")<s.indexOf("decoded[name] = json.loads(raw)"));
 return {schema:"B581_ACCEPTED_GENERIC_PAIR_PURE_JS_CHECKS_V1",checks,comparisons:checks.length,passed:true,python_executed:false,native_processes:0,object_payload_reads:0,endpoint_reads:0,ref_mutations:0};
})