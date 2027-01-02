function checkEvenZeroTwoIntegration(I, identityOf, U) {
 const checks=[],negatives=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=v=>JSON.parse(JSON.stringify(v));
 const ck=(name,test)=>checks.push({name,passed:test===true});
 const require=(test,label)=>{if(!test)throw Error(label);};
 const m=JSON.parse(I.manifest.text),cat=JSON.parse(I.catalog.text),providers=JSON.parse(I.providers.text),meta=JSON.parse(I.metadata.text),delta=JSON.parse(I.delta.text),specs=JSON.parse(I.specs.text),drivers=JSON.parse(I.drivers.text),sr=JSON.parse(I.source_review.text);
 const F=U.pythonFunctionSpans(I.controller.text),B=U.pythonFunctionSpans(I.basis.text),D=U.pythonFunctionSpans(I.donor.text);
 for(const[k,r]of Object.entries(I))if(r?.identity&&typeof r.text==="string")ck("identity/"+k,eq(identityOf(r.text),r.identity));
 ck("prepared-not-frozen",m.status==="PREPARED_NOT_FROZEN_NO_EXECUTION"&&m.review_evidence.current_distinct_control_review===null&&m.review_evidence.Root_freeze_review===null);
 for(const[k,r]of [["controller_identity",I.controller],["launcher_identity",I.launcher],["action_identity",I.action],["workflow_identity",I.workflow],["source_catalog",I.catalog],["provider_catalog",I.providers]])ck("manifest/"+k,eq(m[k],r.identity));
 ck("manifest-exact-source-review",eq(m.review_evidence.source_review,sr)&&eq(U.pythonJSONConstant(I.controller.text,"SOURCE_REVIEW_SPEC").value,sr));
 ck("embedded-source-specs",eq(U.pythonJSONConstant(I.controller.text,"TARGET_SPECS").value,specs));
 ck("embedded-typed-drivers",eq(U.pythonJSONConstant(I.controller.text,"TYPED_DRIVER_SPECS").value,drivers));
 ck("fresh-pair",eq(specs.map(s=>s.source.git_blob),["fc940acc0ca110949a20538961ce4c6c59d77cef","bcff0e43307c0af89a742d33e27528b662327515"])&&cat.sources.length===2);
 ck("27-copy-selection",providers.count===27&&providers.required_union===18&&providers.unused_providers===9&&m.provider_policy.count===27&&m.provider_policy.required_union===18&&m.provider_policy.retained_unused===9);
 ck("no-three-selected-source-credit",providers.accepted_pairs.length===12&&providers.compiled_proof_providers.length===15&&providers.native_inline_providers.length===0&&providers.donors.length===0);
 let forward=I.basis.text,inverse=I.controller.text;
 for(const s of delta.spans.slice().sort((a,b)=>b.old_start-a.old_start)){require(forward.slice(s.old_start,s.old_start+s.before.length)===s.before,"forward delta span");forward=forward.slice(0,s.old_start)+s.after+forward.slice(s.old_start+s.before.length);}
 for(const s of delta.spans.slice().sort((a,b)=>b.new_start-a.new_start)){require(inverse.slice(s.new_start,s.new_start+s.after.length)===s.after,"inverse delta span");inverse=inverse.slice(0,s.new_start)+s.before+inverse.slice(s.new_start+s.after.length);}
 ck("37-span-forward-inverse",delta.spans.length===37&&forward===I.controller.text&&inverse===I.basis.text);
 const changed=Object.keys(B).filter(n=>F[n]?.text!==B[n].text),added=Object.keys(F).filter(n=>!B[n]);
 ck("eight-adapted-functions",eq(changed.slice().sort(),["preflight","validate_legacy_copy_catalog","hydrate_providers","upload_package","preserve_initial_context","root_file_creation_authority","await_root_bindings","main"].sort())&&changed.length===8);
 ck("two-added-literal-helpers",eq(added,["validate_bad_singleton_original_pass","validate_bad_singleton_physical_copy"])&&F[added[0]].text===I.original_helper.text&&F[added[1]].text===I.physical_helper.text);
 for(const n of Object.keys(B).filter(n=>!changed.includes(n)))ck("literal-inherited-function/"+n,F[n]?.text===B[n].text);
 ck("all96-donor-functions-held",Object.keys(D).length===96&&Object.keys(F).length===96);
 const protectedIds=new Set([...m.never_enter_source_ids,...m.legacy_unknown_source_ids,...m.excluded_prior_source_ids,...providers.accepted_pairs.concat(providers.compiled_proof_providers).map(p=>p.source.git_blob)]);
 for(const id of ["254c25062dc82d016a7abf0e12675cfd348e13c3","78268db70b64ab9c6854d971555bd785f0248dda"])ck("old-binding-excluded/"+id,protectedIds.has(id)&&!specs.some(s=>s.source.git_blob===id));
 function sourceLoop(c,sp=specs,dr=drivers){
  require(c.schema==="FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1"&&c.sources.length===2&&sp.length===2,"source count/schema");
  const seen=new Set(providers.accepted_pairs.concat(providers.compiled_proof_providers).map(p=>p.module)),ids=new Set();
  const edge=[];
  for(let i=0;i<c.sources.length;i++){
   const t=c.sources[i],s=sp[i],d=dr[t.module],data=t.full_source_utf8;
   require(t.module===s.module&&eq(t.source_identity,s.source)&&eq(t.exact_ordered_audit_names,s.audits)&&t.verification_scope===s.verification_scope&&t.proof_claim===s.proof_claim&&eq(t.predecessor,s.predecessor)&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1,"exact source/scope/order");
   require(!seen.has(t.module)&&!ids.has(t.source_identity.git_blob),"duplicate source/module");
   require(eq(identityOf(data),t.source_identity),"source bytes");
   require(t.relative_source===t.module.replaceAll(".","/")+".lean"&&eq(t.imports,s.imports)&&t.imports.every(x=>!x.startsWith("P196.")||seen.has(x))&&eq([...data.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports),"source imports/path");
   const directives=[...data.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
   require(eq(directives,t.literal_audit_directives)&&directives.length===s.audits.length&&t.expected_audit_count===s.audits.length&&t.expected_imported_audit_count===s.imported_audits.length&&eq(t.exact_ordered_imported_audit_names,s.imported_audits)&&eq(t.imported_api_bindings,[])&&eq(t.imported_type_check_names,s.type_checks)&&t.audit_bindings.length===s.audits.length&&t.audit_bindings.every(x=>x.declaration_visibility==="public"),"audit vector/grouped directives");
   require(!protectedIds.has(t.source_identity.git_blob),"protected prior source");
   require(d&&eq(t.audit_bindings,d.bindings)&&eq(t.full_imported_type_assertions,s.full_imported_type_assertions)&&eq(t.full_imported_type_assertions,d.full_type_assertions)&&t.imported_audit_source_utf8===d.text&&eq(t.imported_audit_source_identity,d.identity)&&eq(identityOf(d.text),d.identity)&&t.data_only===s.data_only,"complete typed driver");
   require(!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(data)&&!/^\s*#(?:eval|reduce)\b/m.test(data),"source forbidden token");
   const diag=[...data.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm)].map(x=>x[1]);
   require(eq(diag,s.diagnostic_directives)&&eq(t.literal_diagnostic_directives,s.diagnostic_directives)&&eq(t.ordered_diagnostic_names,s.diagnostic_names),"diagnostics");
   for(let j=0;j<i;j++)if(t.imports.includes(c.sources[j].module))edge.push({consumer_index:i+1,provider_index:j+1,module:c.sources[j].module,source:c.sources[j].source_identity,required_status:"REQUIRE_FULL_PASS"});
   seen.add(t.module);ids.add(t.source_identity.git_blob);
  }
  require(eq(c.selected_target_dependencies,edge)&&eq(c.audit_vector,[4,3])&&eq(c.imported_full_type_vector,[4,3])&&eq(c.imported_audit_vector,[4,3])&&eq(c.ordered_inline_audits,c.sources.flatMap(x=>x.exact_ordered_audit_names))&&eq(c.ordered_imported_audits,c.sources.flatMap(x=>x.exact_ordered_imported_audit_names)),"topological aggregate vectors");
  return true;
 }
 ck("complete-pure-source-loop",sourceLoop(cat));
 cat.sources.forEach((t,i)=>{
  const srcNS=t.full_source_utf8.match(/^namespace\s+(\S+)$/m)?.[1],driverNS=t.imported_audit_source_utf8.match(/^namespace\s+(\S+)$/m)?.[1];
  ck("source-namespace/"+i,srcNS===t.module);
  ck("driver-namespace/"+i,driverNS===t.module+"Audit");
  ck("source-audit-fullnames/"+i,eq(t.literal_audit_directives.map(x=>srcNS+"."+x.replace(/^#print\s+axioms\s+/,"")),t.exact_ordered_audit_names));
  ck("driver-audit-fullnames/"+i,eq([...t.imported_audit_source_utf8.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm)].map(x=>driverNS+"."+x[1]),t.exact_ordered_imported_audit_names));
  ck("literal-selective-open/"+i,t.full_source_utf8.includes("open Lean Elab\nopen Lean.Elab.Command (modifyScope)")&&!/^open Lean Elab Command$/m.test(t.full_source_utf8));
  for(const[b,j]of t.audit_bindings.map((x,j)=>[x,j]))ck("source-directive-without-LF/"+i+"/"+j,b.source_directive===t.literal_audit_directives[j]&&!/[\r\n]/.test(b.source_directive)&&b.imported_wrapper_qualified_name===t.exact_ordered_imported_audit_names[j]);
  for(const a of t.full_imported_type_assertions){
   ck("full-header/"+a.name,t.imported_audit_source_utf8.includes(a.command)&&a.command.startsWith(a.header+" :=")&&eq(identityOf(a.header),a.header_identity)&&eq(identityOf(a.command),a.command_identity));
  }
 });
 const negative=(name,mutate,execute=sourceLoop)=>{let rejected=false,error="";try{const c=clone(cat);mutate(c);execute(c);}catch(e){rejected=true;error=e.message;}negatives.push({name,rejected,error});};
 negative("source-order",c=>c.sources.reverse());
 negative("source-count",c=>c.sources.pop());
 negative("last-directive-LF",c=>c.sources[1].literal_audit_directives[2]+="\n");
 negative("driver-bytes",c=>c.sources[0].imported_audit_source_utf8+="\n");
 negative("short-imported-audit-name",c=>c.sources[0].exact_ordered_imported_audit_names[0]="api_even_zero_inverse_grammar");
 negative("typed-header-removed",c=>c.sources[0].full_imported_type_assertions.pop());
 negative("parent-edge-omitted",c=>c.selected_target_dependencies=[]);
 negative("wrong-count-vector",c=>c.audit_vector=[3,3]);
 negative("wrong-direct-source-import",c=>c.sources[1].imports=["P196.OriginalCountObserver.QuietGapInverseStock"]);
 negative("old-consumed-source",c=>c.sources[0].source_identity.git_blob="254c25062dc82d016a7abf0e12675cfd348e13c3");
 negative("old-held-positive-source",c=>c.sources[1].source_identity.git_blob="78268db70b64ab9c6854d971555bd785f0248dda");
 negative("diagnostic-injection",c=>c.sources[0].literal_diagnostic_directives=["#check Nat"]);
 negative("source-binding-directive-LF",c=>c.sources[0].audit_bindings[0].source_directive+="\n");
 ck("source-negatives-all-reject",negatives.every(x=>x.rejected));
 ck("two-live-cardinalities",F.preflight.text.includes("len(TARGETS) != 2 or len(TARGET_SPECS) != 2")&&F.root_file_creation_authority.text.includes("if len(ids) > 2")&&F.await_root_bindings.text.includes("len(INITIAL_PROVIDER_MODULES) != 27"));
 ck("no-current-continuation-authority",!Object.keys(F).includes("validate_zero_entry_evidence")&&["preflight","root_binding_expected","root_file_creation_authority","await_root_bindings","reserve_original"].every(n=>!F[n].text.includes("original_source_entry_continuations"))&&m.unentered_original_admissions.length===0);
 ck("artifact-uploader-current",F.upload_package.text.includes('name = "'+meta.slug+'-" + RUN + "-" + label'));
 ck("renderer-probe-context-current",I.renderer.text.includes('artifact.name==="'+meta.slug+'-"+String(run.id)+"-"+suffix'));
 ck("workflow-fallback-current",I.workflow.text.includes("name: "+meta.slug+"-${{ github.run_id }}-${{ github.run_attempt }}-fallback")&&I.workflow.text.includes('root = Path(os.environ["RUNNER_TEMP"]) / ("'+meta.slug+'-" + os.environ["GITHUB_RUN_ID"])'));
 ck("workflow-static-only",I.workflow.text.includes(meta.prefix+"/ACTIVATE.json")&&I.workflow.text.includes("contents: read")&&!I.workflow.text.includes("contents: write")&&I.action.text.includes("entry.js"));
 ck("copy-before-binding-before-run",F.main.text.indexOf("hydrate_providers()")<F.main.text.indexOf("await_root_bindings()")&&F.main.text.indexOf("await_root_bindings()")<F.main.text.indexOf("run_cohort("));
 ck("limits-literal",m.limits.per_process_seconds===1200&&m.limits.address_space_bytes===8589934592&&m.limits.threads===1&&m.maximum_artifacts===16&&m.cohort_budget_seconds===19800&&m.job_timeout_seconds===21600);
 ck("fresh-native-zero",m.preparation.native_entries===0&&m.preparation.global_source_bindings_created===0&&m.preparation.Python==="UNEXECUTED"&&m.preparation.ACTIVATE_created===false);
 return {schema:"P196_EVEN_ZERO_TWO_CURRENT27_INTEGRATION_CHECKS_V1",checks,total:checks.length,passed:checks.filter(x=>x.passed).length,failures:checks.filter(x=>!x.passed),negatives,negative_count:negatives.length,scope:"Transparent JavaScript checks of exact authored text and concrete pure source-loop predicates. Original snapshot membership, live network/run metadata, runtime/Python, artifact payload processing and native gates remain unexecuted."};
}