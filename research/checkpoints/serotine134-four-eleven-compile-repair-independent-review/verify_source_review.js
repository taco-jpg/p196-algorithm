// Immutable-text differential review. No Lean, original endpoint, archive or native operation.
// Supply hashText from the authenticated streaming-digest helper identified by INPUT_MANIFEST.json.
function verifyFourElevenRepair(I,H) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const add=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence});
  const R=I.records;
  for(const [key,r] of Object.entries(R)) {
    const actual=H(r.content);
    add("input_hash_"+key,eq(actual,r.pin),{commit:r.commit,path:r.path,actual,expected:r.pin});
  }
  const S=R.source.content,A=R.audit.content,B=R.baseline_source.content,BA=R.baseline_audit.content;
  const P=JSON.parse(R.baseline_review.content),API=JSON.parse(R.api.content),delta=JSON.parse(R.delta.content);
  const module="P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile";
  const short="actual196_four_eleven_thirteen_affine_incoming_profile",fqn=module+"."+short;
  const changed=["growing_four_zero_third","growing_four_zero_fourth","growing_four_one_fourth"];
  const expectedNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","ng_0_0_4","growing_head_four","ng_four_second","ng_four_third","ng_four_fourth","growing_four_second","growing_four_zero_third","growing_four_one_third","growing_four_zero_fourth","growing_four_one_fourth","nongrowing_profile","growing_profile",short];
  const beforeEnding="first | omega | decide",afterEnding="first | omega | (simp_all <;> omega)";
  add("current_source_identity",R.source.pin.bytes===21580&&R.source.pin.git_blob==="53d14e0262fd14ad09aa052609284d7208ea45f2"&&R.source.pin.sha256==="132fae8ca6a3eceea8c93d4d53a851c9cbb305e82c230e4ac90bf2af85f931b9",R.source.pin);
  add("current_audit_identity",R.audit.pin.bytes===2694&&R.audit.pin.git_blob==="9eba66bc6d8a2c2af3051c9542373ecec884b7a8"&&R.audit.pin.sha256==="e604ea6253e35289e5eb81f549b55d7792f23edaa36b34ad4eab637821640482",R.audit.pin);
  add("paired_current_origins",["source","audit"].every(k=>R[k].commit===I.identity.pair&&R[k].path.startsWith(I.identity.prefix+"/sources/")),I.identity.pair);
  add("genuine_baseline_review_identity",R.baseline_review.commit==="da773d127606fd95b9f63a2a1412e55eb3775dea"&&R.baseline_review.pin.git_blob==="c37c60675ac7abac6415fd7baac8311e94b0275a"&&R.baseline_review.pin.sha256==="6b825e1a8e036ce033bf4afbbaae7db2e1dba0f52c07ae1cf6672607e1689e6b",R.baseline_review.pin);
  add("genuine_baseline_review_scope",P.schema==="p196-independent-source-api-review-v1"&&P.status==="SOURCE_API_PASS_NATIVE_PENDING"&&P.reviewed_commit===R.baseline_source.commit&&P.checks_failed===0&&eq(P.blockers,[])&&eq(P.endpoints,[fqn]),{reviewed_commit:P.reviewed_commit,checks_passed:P.checks_passed});
  for(const [role,key] of [["source","baseline_source"],["audit","baseline_audit"]])
    add("baseline_review_"+role+"_binding",P[role].commit===R[key].commit&&P[role].path===R[key].path&&["bytes","sha256","git_blob"].every(k=>P[role][k]===R[key].pin[k])&&P[role].git_blob_sha1===P[role].git_blob,P[role]);
  add("delta_original_binding",delta.original_pair===R.baseline_source.commit&&delta.original_diagnostics_commit===R.diagnostics.commit&&delta.diagnostic_path===R.diagnostics.path,{original_pair:delta.original_pair,diagnostics:delta.diagnostic_path});
  add("three_expected_delta_regions",eq(delta.changes.map(x=>x.name),changed),delta.changes.map(x=>x.name));
  let forward=B;
  for(const c of delta.changes) {
    add("unique_forward_"+c.name,forward.split(c.before).length===2,{before_bytes:H(c.before).bytes});
    add("ending_only_"+c.name,c.before.split(beforeEnding).length===2&&c.after===c.before.replace(beforeEnding,afterEnding),{before:beforeEnding,after:afterEnding});
    forward=forward.replace(c.before,c.after);
  }
  add("whole_source_forward_exact",forward===S,{baseline:H(B),current:H(S)});
  let inverse=S;
  for(const c of [...delta.changes].reverse()) {
    add("unique_inverse_"+c.name,inverse.split(c.after).length===2,{after_bytes:H(c.after).bytes});
    inverse=inverse.replace(c.after,c.before);
  }
  add("whole_source_inverse_exact",inverse===B,H(inverse));
  add("exact_42_byte_increase",H(S).bytes-H(B).bytes===42,{delta:H(S).bytes-H(B).bytes});
  function inventory(t) {
    const xs=[...t.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)];
    return xs.map((m,i)=>{
      const next=xs[i+1]?.index??t.indexOf("#print axioms ",m.index);
      const end=next>=0?next:t.length,block=t.slice(m.index,end),cut=block.indexOf(":=");
      return{name:m[3],kind:m[2],private:!!m[1],start:m.index,end,block,signature:block.slice(0,cut),proof:block.slice(cut)};
    });
  }
  const old=inventory(B),cur=inventory(S);
  add("complete_declaration_order",eq(cur.map(x=>x.name),expectedNames)&&eq(old.map(x=>x.name),expectedNames),{total:cur.length,private:cur.filter(x=>x.private).length});
  const declarationPins=[];
  for(let i=0;i<cur.length;i++){
    const a=old[i],b=cur[i];
    add("signature_exact_"+b.name,a.signature===b.signature&&a.kind===b.kind&&a.private===b.private,H(b.signature));
    if(changed.includes(b.name)) add("private_body_ending_only_"+b.name,b.private&&b.block===a.block.replace(beforeEnding,afterEnding),{before:H(a.block),after:H(b.block)});
    else add("whole_declaration_exact_"+b.name,a.block===b.block,H(b.block));
    declarationPins.push({name:b.name,kind:b.kind,private:b.private,changed:changed.includes(b.name),signature:H(b.signature),before:H(a.block),after:H(b.block)});
  }
  add("source_preamble_exact",S.slice(0,cur[0].start)===B.slice(0,old[0].start),H(S.slice(0,cur[0].start)));
  add("source_footer_exact",S.slice(cur.at(-1).end)===B.slice(old.at(-1).end),S.slice(cur.at(-1).end));
  add("full_audit_exact",A===BA,H(A));
  const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  add("Foundation_only_import",eq(imports(S),["P196.Foundations.LychrelDigitSums"])&&eq(imports(B),imports(S)),imports(S));
  add("audit_exact_module_import",eq(imports(A),[module]),imports(A));
  const opts=t=>[...t.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
  add("resource_and_implicit_options_exact",eq(opts(S),opts(B))&&eq(opts(A),opts(BA)),{source:opts(S),audit:opts(A)});
  add("no_new_hole_axiom_or_native_tactic",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra)\b/.test(S)&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(A),"source and audit contain no prohibited proof escape");
  const publicDecl=cur.find(x=>!x.private);
  const rawS=S.slice(publicDecl.start+("theorem "+short).length,S.indexOf(":=",publicDecl.start));
  const ep=A.indexOf("example")+7,rawA=A.slice(ep,A.indexOf(":=",ep));
  const fullS=rawS.trim(),fullA=rawA.trim();
  add("one_public_theorem_and_audit",cur.filter(x=>!x.private).length===1&&[...A.matchAll(/^example\b/gm)].length===1,[fqn]);
  add("raw_full_type_equality",rawS===rawA,{source:H(rawS),audit:H(rawA)});
  add("trimmed_full_type_equality",fullS===fullA&&H(fullS).bytes===2166,H(fullS));
  for(const [key,value] of [["full_public_types",fullS],["full_expanded_types",fullA],["raw_public_types",rawS],["raw_expanded_types",rawA]]){
    add("genuine_baseline_type_"+key,eq(Object.keys(P[key]),[fqn])&&P[key][fqn]===value,{bytes:H(value).bytes});
    add("current_author_type_"+key,eq(Object.keys(API[key]),[fqn])&&API[key][fqn]===value,{bytes:H(value).bytes});
  }
  for(const role of ["source","audit"])add("current_author_"+role+"_binding",API[role].commit===R[role].commit&&API[role].path===R[role].path&&["bytes","sha256","git_blob"].every(k=>API[role][k]===R[role].pin[k]),API[role]);
  add("current_author_endpoint_scope",API.module===module&&eq(API.endpoints,[fqn])&&API.public_signatures_changed===false&&API.audit_changed===false&&API.native_acceptance===false,{module:API.module,endpoints:API.endpoints});
  const args=[];
  let pos=0;
  while(pos<rawS.length){
    while(/\s/.test(rawS[pos]||"")&&pos<rawS.length)pos++;
    if(rawS[pos]===":")break;
    if(rawS[pos]!=="(")throw Error("unexpected caller head at "+pos);
    let depth=1,end=pos+1;
    while(end<rawS.length&&depth){if(rawS[end]==="(")depth++;if(rawS[end]===")")depth--;end++;}
    const group=rawS.slice(pos+1,end-1),colon=group.indexOf(":");
    args.push(...group.slice(0,colon).trim().split(/\s+/));pos=end;
  }
  const expectedArgs=["k","W","b","c","e","d","hk","hcanon","hW","hb","hc","he","h0","h1","h2","h3"];
  add("sixteen_exact_callers",eq(args,expectedArgs),args);
  const app=[...A.matchAll(/^  exact ([^\n]+)$/gm)].map(m=>m[1].split(/\s+/));
  add("audit_exact_endpoint_and_arguments",app.length===1&&eq(app[0],[fqn,...args]),app);
  const cmds=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  add("exact_source_audit_axiom_commands",eq(cmds(S),[fqn])&&eq(cmds(A),[fqn]),{source:cmds(S),audit:cmds(A)});
  add("source_print_inside_exact_namespace",S.indexOf("namespace "+module)<S.indexOf("#print axioms ")&&S.indexOf("#print axioms ")<S.indexOf("\nend "+module),module);
  add("preserved_same_canonical_witness",fullS.includes("Canonical (orbit 196 k) d W")&&fullS.includes("Canonical (orbit 196 (k-1)) a L")&&fullS.includes("∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i"),"SAME actual current row and whole-column predecessor join retained");
  add("preserved_time_width_bit_guards",fullS.includes("(hk : 0 < k)")&&fullS.includes("(hW : 5 ≤ W)")&&fullS.includes("(hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)")&&fullS.includes("Admissible L (columnSum a L) ∧ 4 ≤ L"),"all caller bounds retained");
  const diag=R.diagnostics.content;
  const errs=[...diag.matchAll(/\.lean:(\d+):(\d+): error: ([^\n]+)/g)].map(m=>({line:+m[1],column:+m[2],message:m[3]}));
  add("saved_diagnostics_identity",R.diagnostics.commit===I.identity.failureCommit&&R.diagnostics.pin.git_blob==="94aaa28617a5f3e300ba8de7050fb0b9517652c2"&&R.diagnostics.pin.bytes===3805,R.diagnostics.pin);
  add("ten_exact_prior_errors",errs.length===10&&errs.every(e=>e.message==="expected type must not contain free variables")&&eq(errs.map(e=>e.line),[196,196,196,196,196,196,196,196,231,252]),errs);
  add("old_error_lines_point_to_old_fallback",[196,231,252].every(n=>B.split("\n")[n-1].trim()===beforeEnding),[196,231,252]);
  add("repaired_error_lines_use_simplification",[196,231,252].every(n=>S.split("\n")[n-1].trim()===afterEnding),[196,231,252]);
  add("saved_residual_boolean_shells",diag.includes("True ∧ x = 1")&&diag.includes("(True → True → True)")&&diag.includes("True ∧ True ∧ True ∧ True ∧ True"),"saved goal forms require propositional simplification");
  add("failed_axiom_output_kept_rejected",diag.includes("sorryAx")&&diag.includes("'"+fqn+"' depends on axioms"),"failed original output is evidence of failed elaboration, not accepted source credit");
  add("original_run_identity_bound",API.prior_failed_native.run_id===51936027442&&API.prior_failed_native.job_id===160575642811&&API.prior_failed_native.run_attempt===1,API.prior_failed_native);
  const ac=JSON.parse(R.author.content);
  add("author_check_tally_consistent",ac.checks.length===46&&ac.checks.every(x=>x.pass===true)&&ac.checks_passed===46&&ac.checks_failed===0,{checks:ac.checks.length});
  add("repair_native_pending_declared",delta.native_status==="UNATTEMPTED"&&R.argument.content.includes("native-pending"),"no current compilation claimed");
  return {checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,
    module,endpoints:[fqn],imports:imports(S),
    full_public_types:{[fqn]:fullS},full_expanded_types:{[fqn]:fullA},raw_public_types:{[fqn]:rawS},raw_expanded_types:{[fqn]:rawA},
    argument_order:{[fqn]:args},audit_applications:{[fqn]:args},public_argument_counts:[args.length],explicit_argument_counts:{[fqn]:args.length},
    source_axiom_commands:cmds(S),audit_axiom_commands:cmds(A),declarations:declarationPins,changed_declarations:changed,
    diagnostic_errors:errs,type_pins:{[fqn]:{trimmed:H(fullS),raw_public:H(rawS),raw_audit:H(rawA)}}};
}

function verifySourceReport(report,result,I){
 const checks=[],add=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("schema",report.schema==="p196-independent-source-api-review-v1");
 add("status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("reviewed_pair",report.reviewed_commit===I.identity.pair);
 add("module",report.module===result.module);
 add("endpoints",eq(report.endpoints,result.endpoints));
 for(const role of ["source","audit"])add(role+"_pin_alias_origin",report[role].commit===I.identity.pair&&report[role].path===I.records[role].path&&["bytes","sha256","git_blob"].every(k=>report[role][k]===I.records[role].pin[k])&&report[role].git_blob_sha1===report[role].git_blob);
 add("imports",eq(report.imports,result.imports));
 add("full_public_types",eq(report.full_public_types,result.full_public_types));
 add("full_expanded_types",eq(report.full_expanded_types,result.full_expanded_types));
 add("raw_public_types",eq(report.raw_public_types,result.raw_public_types));
 add("raw_expanded_types",eq(report.raw_expanded_types,result.raw_expanded_types));
 add("expanded_flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("full_audit",report.full_audit===true);
 add("native_pending",report.native_acceptance===false);
 add("blockers",eq(report.blockers,[])&&report.checks_failed===0);
 add("source_commands",eq(report.source_axiom_commands,result.source_axiom_commands)&&report.source_axiom_commands_inside_namespace===true);
 add("audit_commands",eq(report.audit_axiom_commands,result.audit_axiom_commands));
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length};
}
