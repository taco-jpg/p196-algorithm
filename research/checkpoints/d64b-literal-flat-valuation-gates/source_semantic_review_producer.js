function compareFlatRepair01(x, id) {
  const checks=[];
  function check(name, ok, detail) { checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})}); }
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(raw,p,label)=>{const got=id(raw); for(const k of ["bytes","sha256","git_blob"])check(label+"."+k,got[k]===p[k],{expected:p[k],actual:got[k]});return got;};
  const p=JSON.parse(x.packet), f=JSON.parse(x.failure), r=JSON.parse(x.report), receipt=JSON.parse(x.receipt), prior=JSON.parse(x.prior_review);
  pin(x.packet,x.packet_pin,"packet");
  pin(x.old,p.failed_source,"failed_source");pin(x.new,p.source,"repair_source");
  pin(x.failure,p.actual_failed_attempt,"failed_attempt");
  pin(x.log,p.full_original_job_log,"original_job_log");
  pin(x.report,p.actual_report,"actual_report");pin(x.receipt,p.actual_source_bound_receipt,"actual_receipt");
  pin(x.prior_review,p.prior_independent_source_review,"prior_source_review");
  check("prior_review_status",prior.status==="PASS",prior.status);
  check("prior_review_exact_failed_source",same(prior.source,p.failed_source));
  check("five_edits",p.exact_edits.length===5,p.exact_edits.length);
  let forward=x.old;
  for(const [i,e] of p.exact_edits.entries()){
    check("forward_count_"+i,forward.split(e.old).length-1===e.count,{count:forward.split(e.old).length-1,expected:e.count});
    forward=forward.split(e.old).join(e.new);
  }
  check("forward_exact_new",forward===x.new);
  let inverse=x.new;
  for(const [i,e] of [...p.exact_edits].reverse().entries()){
    check("inverse_count_"+i,inverse.split(e.new).length-1===e.count,{count:inverse.split(e.new).length-1,expected:e.count});
    inverse=inverse.split(e.new).join(e.old);
  }
  check("inverse_exact_failed_source",inverse===x.old);
  const header=(s,name,priv)=>{const token=(priv?"private ":"")+"theorem "+name;const at=s.indexOf(token);if(at<0)throw Error("missing "+token);const end=s.indexOf(":=",at);if(end<0)throw Error("missing declaration terminator "+name);return s.slice(at,end).trimEnd();};
  const publicNames=Object.keys(p.public_statement_hashes);
  check("ten_public_statements",publicNames.length===10);
  for(const full of publicNames){
    const name=full.split(".").at(-1), a=header(x.old,name,false),b=header(x.new,name,false),decl=p.public_statement_hashes[full];
    check("public_statement_unchanged_"+name,a===b);pin(b,decl,"public_header_"+name);check("public_declared_text_"+name,b===decl.text);
  }
  for(const [name,decl] of Object.entries(p.private_statement_hashes)){
    const a=header(x.old,name,true),b=header(x.new,name,true);
    check("private_statement_unchanged_"+name,a===b);pin(b,decl,"private_header_"+name);
  }
  const prefixEnd=x.old.indexOf("private theorem cells_length");
  check("all_addressed_definitions_and_predicates_unchanged",prefixEnd>0 && x.old.slice(0,prefixEnd)===x.new.slice(0,x.new.indexOf("private theorem cells_length")));
  const body=(source,name)=>{
    const declarations=[...source.matchAll(/^(?:private )?(?:theorem|def|abbrev|structure) ([A-Za-z0-9_']+)/gm)];
    const n=declarations.findIndex(m=>m[1]===name);
    if(n<0)throw Error("missing declaration "+name);
    return source.slice(declarations[n].index,n+1<declarations.length?declarations[n+1].index:source.length);
  };
  for(const full of publicNames){const name=full.split(".").at(-1);check("public_declaration_body_unchanged_"+name,body(x.old,name)===body(x.new,name));}
  const directive=s=>s.split("\n").filter(l=>/^(?:import |set_option |#print axioms )/.test(l));
  check("imports_options_audit_directives_unchanged",same(directive(x.old),directive(x.new)),directive(x.new));
  const auditNames=x.new.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14).trim());
  check("ten_audit_directives",auditNames.length===10,auditNames);
  check("no_new_unsafe_proof_declaration",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(x.new));
  check("finite_certificate_count_unchanged",(x.old.match(/decide \+kernel/g)||[]).length===(x.new.match(/decide \+kernel/g)||[]).length);
  const tableStart=x.old.indexOf("private theorem table_shape"),tableNew=x.new.indexOf("private theorem table_shape");
  if(tableStart>=0){const end=x.old.indexOf("\nprivate ",tableStart+1),endNew=x.new.indexOf("\nprivate ",tableNew+1);
    check("Fin76_geometry_certificate_bytes_unchanged",tableNew>=0 && x.old.slice(tableStart,end<0?x.old.length:end)===x.new.slice(tableNew,endNew<0?x.new.length:endNew));
  } else check("Fin76_geometry_certificate_exact_from_inverse",inverse===x.old);
  pin(x.list_basic,p.checked_api_inputs.list_basic,"official_Lean419_List_Basic");
  pin(x.list_lemmas,p.checked_api_inputs.list_lemmas,"official_Lean419_List_Lemmas");
  check("official_singleton_append_exact",x.list_lemmas.includes("@[simp] theorem singleton_append : [x] ++ l = x :: l := rfl"));
  check("residuals_exact_direction",x.integer_rows.includes("def residuals : List Nat → List Nat → List Int\n  | q :: Q, c :: d :: C =>\n      ((q : Int) + (c : Int) - 10 * (d : Int)) :: residuals Q (d :: C)"));
  check("failed_run_completed_failure",f.run.status==="completed"&&f.run.conclusion==="failure"&&f.run.id===51777703598);
  check("failed_source_commit_matches",f.source_commit===r.source_commit&&r.source_commit===receipt.source_commit&&r.source_commit==="fea0c04657a9523f7f34d207707e747d983ff561");
  check("failed_baseline_matches",r.base===receipt.base_commit&&r.base==="aac97a69ac11f743d60a46ff9235583ed2e76649");
  check("report_failed_source_sha",r.source_modules_sha256["P196.N76LiteralBridge.FlatValuation"]===p.failed_source.sha256);
  check("actual_report_build_failure",r.status==="failed"&&r.phases.build.status==="failed"&&r.phases.build.returncode===1);
  check("actual_rules_pass",r.phases.rules.status==="passed");
  check("receipt_failure_retained",receipt.status==="INCOMPLETE_OR_FAILED"&&receipt.verification_outcome==="failure");
  check("official_replay_not_reached",f.official_replay_reached===false&&!Object.hasOwn(r.phases,"kernel_replay"));
  check("no_endpoint_acceptance",f.endpoint_audit_acceptance===false);
  check("sorryAx_recovery_rejected",f.error_recovery_sorryAx_rejected===true&&p.error_recovery_sorryAx_rejected===true);
  const actualErrorText=r.phases.build.diagnostic_tail.split("\n").filter(l=>l.startsWith("error: ")).join("\n");
  const errorLines=[...new Set([...actualErrorText.matchAll(/FlatValuation\.lean:(\d+):\d+:/g)].map(m=>+m[1]))].sort((a,b)=>a-b);
  check("exact_five_actual_error_lines",same(errorLines,[124,162,238,246,371]),errorLines);
  const lines=x.log.split("\n").map(s=>s.replace(/^\uFEFF?\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z /,""));
  const footers={};
  for(const [label,body,pinExpected] of [["CANONICAL_REPORT",x.report,p.actual_report],["SOURCE_BOUND_RECEIPT",x.receipt,p.actual_source_bound_receipt]]){
    const a=lines.flatMap((l,i)=>l==="D64B_"+label+"_BEGIN"?[i]:[]),b=lines.flatMap((l,i)=>l==="D64B_"+label+"_END"?[i]:[]);
    check(label+"_unique_delimiters",a.length===1&&b.length===1&&a[0]<b[0]);
    const raw=lines.slice(a[0]+1,b[0]).join("\n")+"\n";
    check(label+"_body_exact",raw===body);
    const marker="D64B_"+label+"_SHA256="+pinExpected.sha256;
    check(label+"_SHA_marker_exact",lines.filter(l=>l===marker).length===1);
    footers[label]={first_line:a[0],last_line:b[0],...id(raw)};
  }
  check("repair_not_compiled",p.new_source_compiler_invocations===0);
  check("no_new_finite_domain",p.no_new_finite_predicate_or_domain===true&&p.existing_Fin76_frame_shape_obligation_unchanged===true);
  const failedChecks=checks.filter(c=>!c.pass);
  return {schema:"p196-independent-flat-valuation-repair01-source-comparison-v1",status:failedChecks.length?"FAIL":"PASS",checks_count:checks.length,checks,failed_checks:failedChecks,exact_footers:footers,source:p.source,failed_source:p.failed_source,activity:{compiler_invocations:0,author_producer_invocations:0,predicate_evaluations:0,model_imports:0,original_queries:0,artifact_transports:0,original_job_log_refetches:0},P196_status:"UNRESOLVED"};
}