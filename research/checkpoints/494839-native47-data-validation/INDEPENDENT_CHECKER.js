function checkFrontierNative47DataBoundary(I,H){
 const C=[],ck=(name,ok)=>C.push({name,ok:!!ok}),eq=(name,a,b)=>ck(name,H.equal(a,b)),D=I.documents;
 for(const[k,w]of Object.entries(D))eq("Whole boundary document "+k,H.textPin(w.raw),w.pin);
 const S=JSON.parse(D.input.raw),O=JSON.parse(D.prior_input.raw),V=JSON.parse(D.inverse.raw),F=JSON.parse(D.interface.raw),P=JSON.parse(D.prior_peer.raw),M=JSON.parse(D.manifest.raw),B=JSON.parse(D.primary.raw),L=JSON.parse(D.call_closure.raw),A=JSON.parse(D.authority_baseline.raw);
 eq("Retained exact checker",D.checker.pin,P.subject.checker);eq("Retained exact input",D.prior_input.pin,P.subject.input);eq("Retained exact workflow",D.prior_workflow.pin,P.subject.workflow);
 ck("Retained prior data-only review",P.status==="CLOSED_NATIVE46_DATA_ONLY_BOUNDARY_REVIEW"&&P.findings.length===0);
 eq("Exact workflow inverse before",V.before,D.prior_workflow.pin);eq("Exact workflow inverse after",V.after,D.workflow.pin);eq("Exact old input",V.old_input,D.prior_input.pin);eq("Exact new input",V.new_input,D.input.pin);
 let x=D.prior_workflow.raw;
 for(const[i,r]of V.edits.entries()){if(r.label==="routing"){ck("Only current route occurrence count "+i,x.split(r.before).length-1===r.occurrences);x=x.split(r.before).join(r.after);}else{ck("Exact bounded workflow forward region "+i,x.slice(r.offset,r.offset+r.before.length)===r.before);x=x.slice(0,r.offset)+r.after+x.slice(r.offset+r.before.length);}}
 eq("Whole workflow forward inverse",x,D.workflow.raw);
 for(let i=V.edits.length-1;i>=0;i--){const r=V.edits[i];if(r.label==="routing"){ck("Exact reverse route count "+i,x.split(r.after).length-1===r.occurrences);x=x.split(r.after).join(r.before);}else{ck("Exact reverse workflow region "+i,x.slice(r.offset,r.offset+r.after.length)===r.after);x=x.slice(0,r.offset)+r.before+x.slice(r.offset+r.after.length);}}
 eq("Whole workflow reverse inverse",x,D.prior_workflow.raw);
 eq("Six authorized workflow changes",V.edits.map(r=>r.label),["routing","routing","routing","input pin","exact document bound","exact byte bound"]);
 eq("Input exact schema",S.schema,O.schema);eq("Input exact data-only mode",S.mode,"EXACT_FUNCTION_OFFLINE_PINNED_DATA_ONLY");
 eq("One exact current case",S.cases,[{name:"fresh_native47_full_validation",controller:D.controller.pin,manifest:D.manifest.pin,expected_counts:M.counts,expected_consumed_count:1183,expected:{outcome:"RETURNED"}}]);eq("No extra relation calls",S.relations,[]);
 eq("Historical catalogue pinned",S.historical_catalog_input,D.prior_input.pin);eq("Current controller inverse",S.whole_controller_inverse,D.controller_inverse.pin);
 eq("Current229 exact authority",S.current_authority.pins,I.authority);eq("Current229 dimensions",[S.current_authority.providers,S.current_authority.current_exclusions,S.current_authority.object_bytes],[229,1183,132088400]);
 eq("Current supplier pinned",S.current_supplier_qualification,M.current_parent_qualification);eq("Current metadata companions",S.current_source_metadata_companions,M.current_source_metadata_adjuncts);
 ck("777 exact unique catalogue rows",S.documents.length===777&&S.document_count===777&&new Set(S.documents.map(r=>r.pin.git_blob)).size===777);
 eq("Exact catalogue bytes",S.documents.reduce((n,r)=>n+r.pin.bytes,0),124685257);eq("Declared catalogue bytes",S.document_bytes,124685257);
 const rows=new Map(S.documents.map(r=>[r.pin.git_blob,r]));
 for(const[i,r]of S.documents.entries()){ck("Exact pinned catalogue shape "+i,/^[0-9a-f]{40}$/.test(r.pin.git_blob)&&Number.isInteger(r.pin.bytes)&&r.pin.bytes>=0&&r.pin.bytes<=64*1024**2&&/^[0-9a-f]{64}$/.test(r.pin.sha256)&&Array.isArray(r.roles)&&r.roles.length>0&&r.roles.every(x=>typeof x==="string"));}
 for(const[i,r]of O.documents.entries()){const n=rows.get(r.pin.git_blob);eq("Every retained original634 pin "+i,n?.pin,r.pin);ck("Every retained catalogue role "+i,r.roles.every(role=>n?.roles.includes(role)));}
 ck("Exactly634 old immutable documents retained",O.documents.length===634&&O.document_count===634);
 const has=(name,p)=>eq("Catalogue includes "+name,rows.get(p.git_blob)?.pin,p);
 for(const[k,p]of Object.entries(B.documents))has("current primary "+k,p);
 for(const[k,p]of Object.entries(A))if(p&&typeof p==="object"&&p.git_blob)has("current authority "+k,p);
 for(const t of M.build_order){has(t.module+" source",t.source);has(t.module+" driver",t.public_type_audit.source);has(t.module+" API",t.api);has(t.module+" peer",t.peer);}
 eq("Exact current function closure controller",L.controller,D.controller.pin);eq("Exact current function closure checker",L.checker,D.checker.pin);
 const expected=["require","sha","blobsha","identity","check","save","imports_of","get_blob","select_path","validate_inputs"];
 eq("Exactly ten approved functions",L.selected_functions,expected);eq("Interface exact ten functions",F.selected_functions,expected);eq("Function count",L.function_count,10);eq("No unapproved lexical calls",L.unapproved,[]);eq("No indirect call shapes",L.indirect_call_shapes,[]);ck("No selected formatted strings",L.selected_formatted_strings===0);
 ck("Whole selected function rows",L.rows.length===10&&new Set(L.rows.map(r=>r.name)).size===10);
 for(const r of L.rows){eq("Whole selected function source "+r.name,H.textPin(D.controller.raw.slice(r.start_utf16,r.end_utf16)),r.source_pin);ck("All saved lexical calls approved "+r.name,r.calls.every(c=>c.allowed===true));}
 for(const k of ["checker","input","workflow","controller","manifest"])eq("Interface "+k,F[k],D[k].pin);
 eq("Interface inverse",F.workflow_inverse,D.inverse.pin);eq("Interface call closure",F.source_call_closure,D.call_closure.pin);
 eq("Interface full counts",F.counts,{documents:777,document_bytes:124685257,cases:1,...M.counts});
 ck("Root sole current data entry",F.execution_scope.root_only===true&&F.execution_scope.original_data_entries===0&&F.execution_scope.Lean===0&&F.execution_scope.provider_restore===0&&F.execution_scope.source===0&&F.execution_scope.type===0&&F.execution_scope.observer===0&&F.execution_scope.adopter===0);
 ck("Exactly one intended bounded helper",S.automatic_retry===false&&S.expected_actual_helper_invocations===1&&S.expected_extracted_validation_calls===1&&S.original_closed_routes_reentered===false);
 ck("Exact workflow checker and input",D.workflow.raw.includes("CHECKER_PIN = "+JSON.stringify(D.checker.pin))&&D.workflow.raw.includes("INPUT_PIN = "+JSON.stringify(D.input.pin)));
 ck("First run only",D.workflow.raw.includes('GITHUB_RUN_ATTEMPT"] == "1"')&&D.workflow.raw.includes('GITHUB_RUN_NUMBER"] == "1"'));
 ck("Whole cache pin verification",D.workflow.raw.includes('assert identity(raw) == {k: pin[k] for k in ("git_blob", "bytes", "sha256")}')&&D.workflow.raw.includes('path.open("xb")')&&D.workflow.raw.includes('path.chmod(0o444)'));
 ck("Exact four acquisition workers",D.workflow.raw.includes("ThreadPoolExecutor(max_workers=4)"));
 ck("Token removed from isolated child",D.workflow.raw.includes('child_environment.pop("GITHUB_TOKEN", None)')&&D.workflow.raw.includes("timeout=300, env=child_environment"));
 ck("Single subprocess helper invocation",(D.workflow.raw.match(/subprocess\.run\(/g)||[]).length===1&&D.workflow.raw.includes('str(root / "ValidateInputsOnly.py")'));
 ck("Complete original result and both outputs preserved",D.workflow.raw.includes("stdout_pin = publish_document(stdout)")&&D.workflow.raw.includes("stderr_pin = publish_document(stderr)")&&D.workflow.raw.includes('result_pin = publish_document(result_path.read_bytes()) if result_path.exists() else None')&&D.workflow.raw.includes("envelope_pin = publish_document(envelope_raw)"));
 ck("Exact successful complete-gate requirement",D.workflow.raw.includes('assert completed.returncode == 0 and result is not None and result["findings"] == []')&&D.workflow.raw.includes('assert result["status"] == "PASS_COMPLETE_PINNED_VALIDATION"'));
 ck("Unchanged four-shape index guard retained",D.checker.raw.includes("EXACT_PRIOR_VALIDATION_INDEX_DUMPS = frozenset((")&&D.checker.raw.includes('"index" not in ALLOWED_METHODS')&&D.checker.raw.includes("Exactly four historical validation index expression shapes"));
 ck("Main and native functions not selected",expected.every(n=>!["main","activation_guard","restore_qualified","install_runtime","invoke_original_guard","import_type_audit","install_fresh_object","emit_cloud_files","write_api","publish_blob","request","download","preserve_current_evidence"].includes(n)));
 return {schema:"FRONTIER_NATIVE47_DATA_ONLY_BOUNDARY_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(r=>!r.ok),catalogue:{documents:777,bytes:124685257,retained_original_documents:634,whole_catalogue_document_bytes_hydrated_by_reviewer:false},execution:{own_pure_static_checks:1,supplied_checker_invocations:0,validate_inputs:0,whole_controller:0,native:0,source:0,type:0,provider_restore:0,runtime:0,observer:0,adopter:0,publisher:0,original_endpoints:0,ref_mutations:0}};
}