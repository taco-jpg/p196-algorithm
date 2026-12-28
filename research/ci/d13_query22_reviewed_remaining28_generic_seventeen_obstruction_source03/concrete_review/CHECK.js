function checkRemaining28Source03Concrete(x){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);function ck(label,value,detail){checks.push({label,pass:!!value,...(detail===undefined?{}:{detail})});}
 const c=x.caller,b=x.baseline,cfg=x.config,p=x.plan,pr=x.programs,e=x.envelope,w=x.workflow,first=c.target_order[0],t=c.targets[first],rows=x.public_rows;
 ck("operative caller status",c.status==="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT");
 ck("fresh branch and receipt parent",c.branch===cfg.branch&&c.parent_commit===cfg.parent);
 ck("historical source ancestor unchanged",c.original_source_commit===b.original_source_commit&&x.checkout.expected_existing_ancestors.at(-1)===c.original_source_commit);
 ck("all target order literal",eq(c.target_order,b.target_order)&&c.target_order.length===28);
 ck("exact41 endpoints",c.target_order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===41);
 ck("all27 later records literal",c.target_order.slice(1).every(m=>eq(c.targets[m],b.targets[m])));
 ck("all41 raw audit pins literal",c.target_order.every(m=>eq(c.targets[m].audit,b.targets[m].audit)&&eq(c.targets[m].endpoints,b.targets[m].endpoints)));
 ck("first source03 complete identity",t.source_blob===x.source.blob&&t.source_sha256===x.source.sha256&&t.source_bytes===x.source.bytes&&t.public_source_path===x.source.path);
 ck("first target imports literal",eq(t.imports,b.targets[first].imports));
 ck("selected426 records literal",Object.keys(c.modules).length===426&&eq(c.modules,b.modules));
 ck("all39 groups literal",c.accepted_after322_groups.length===39&&eq(c.accepted_after322_groups,b.accepted_after322_groups));
 ck("selected context full dictionary literal",eq(c.accepted_context,b.accepted_context)&&eq(p.accepted_context,c.accepted_context));
 ck("canonical423 unchanged",eq(p.canonical_actual_context,x.baseline_plan.canonical_actual_context));
 ck("exact flat1060 staged map",Object.keys(c.files).length===1060&&eq(c.files,x.staged.files)&&x.staged.accepted_files===1032&&x.staged.new_source_files===28);
 ck("only first source staged value changes",Object.keys(c.files).filter(k=>!eq(c.files[k],b.files[k])).join("|")===t.source);
 ck("all accepted1032 file values literal",Object.entries(x.basis.files).every(([k,v])=>eq(c.files[k],v)));
 ck("all11350 old public rows literal",Object.entries(b.public_files).every(([k,v])=>eq(c.public_files[k],v)));
 for(const r of rows)ck("current public identity "+r.path,c.public_files[r.path]?.blob===r.blob&&c.public_files[r.path]?.sha256===r.sha256&&c.public_files[r.path]?.bytes===r.bytes);
 ck("wrapper exact current caller pin",eq(c.restoration_helper,pr.wrapper.current.pin));
 ck("publication exact current caller pin",eq(c.publication_helper,pr.publication_helper.current.pin));
 ck("controller exact current SHA",c.controller_sha256===pr.gate.current.pin.sha256);
 for(const [role,sha]of [["selected_hosted_helper",pr.selected_hosted_helper.current.pin.sha256],["selected_adjacent_helper",pr.selected_adjacent_helper.current.pin.sha256],["publication_helper",pr.publication_helper.current.pin.sha256]])ck("wrapper consumed hash "+role,pr.wrapper.current.text.includes(sha));
 ck("gate current publication hash",pr.gate.current.text.includes(pr.publication_helper.current.pin.sha256));
 ck("report current publication hash",pr.report.current.text.includes(pr.publication_helper.current.pin.sha256));
 ck("gate current first-source hash",pr.gate.current.text.includes(t.source_sha256));
 for(const [name,op,field,role]of [["dual",cfg.copy_operation_id,"selected_hosted_dual_copy","selected_hosted_helper"],["adjacent",cfg.adjacent_copy_operation_id,"selected_hosted_adjacent_copy","selected_adjacent_helper"]]){
  const q=x[name+"_plan"];ck(name+" exact operation and guard",q.copy_operation_id===op&&q.native_guard===cfg.guard);
  ck(name+" actual helper pin",eq(q.helper,pr[role].current.pin)&&eq(c[field].helper,pr[role].current.pin));
  ck(name+" outer context",eq(q.outer_context,c.accepted_context)&&eq(c[field].outer_context,c.accepted_context));
  ck(name+" plan selected by caller",eq(c[field].plan,x[name+"_plan_pin"]));
 }
 ck("copyplan all39 groups literal",eq(x.copy_plan.accepted_after322_groups,c.accepted_after322_groups));
 ck("copyplan current source records",eq(x.copy_plan.remaining28_source_records,p.source_records));
 ck("native plan actual8 controls",Object.keys(pr).every(k=>eq(p.controls[k],pr[k].current.pin)));
 ck("native plan current labels41",p.publication.helper_count_assertion===41&&p.publication.report_count_assertion===41&&p.publication.reporter_actual_helper_sha256===pr.publication_helper.current.pin.sha256);
 ck("native strict limits literal",eq(p.limits,x.baseline_plan.limits));
 ck("zero accepted additions",p.closed_source02_zero_credit.accepted_targets.length===0&&p.closed_source02_zero_credit.counts.log===1&&p.closed_source02_zero_credit.counts.carrier===0&&p.closed_source02_zero_credit.counts.decode===0);
 ck("envelope current guard branch inventory",e.native_guard===cfg.guard&&e.branch===c.branch&&e.inventory_blob===x.inventory_pin.blob);
 ck("envelope current28/41",eq(e.target_order,c.target_order)&&e.endpoint_audit_count===41);
 ck("envelope exact caller",["blob","sha256","bytes"].every(k=>e.source_pins[k]===x.caller_pin[k]));
 ck("envelope exact helper",["blob","sha256","bytes"].every(k=>e.publication_helper[k]===pr.publication_helper.current.pin[k]));
 ck("acyclic envelope not caller public",!c.public_files[e.repository_path]);
 const lines=x.manifest.trimEnd().split("\n"),set=new Set(lines);ck("manifest sorted unique",eq(lines,[...set].sort()));
 ck("manifest every current public path",Object.keys(c.public_files).every(k=>set.has("/"+k)));
 ck("manifest only fresh report glob",lines.filter(l=>l.includes("*")).join("|")==="/"+cfg.report_prefix+"/**");
 const indent=z=>z.replace(/\n$/,"").split("\n").map(l=>"          "+l).join("\n");
 ck("workflow whole checkout literal",w.includes(indent(x.checkout_text)));
 ck("workflow whole preflight literal",w.includes(indent(pr.publication_preflight.current.text)));
 ck("workflow actual gate delta",w.includes(pr.gate.delta.pin.sha256)&&!w.includes(x.baseline_gate_delta.sha256));
 ck("workflow current caller envelope manifest",w.includes(x.caller_pin.sha256)&&w.includes(x.envelope_pin.sha256)&&w.includes(x.manifest_pin.sha256));
 ck("workflow current reporter publisher",w.includes(pr.report.current.pin.sha256)&&w.includes(pr.publisher.current.pin.sha256));
 ck("depth38 exact37 ancestors",x.checkout.fetch_depth===38&&x.checkout.expected_existing_ancestors.length===37&&x.checkout.expected_first_parent_count===38&&x.checkout.expected_total_commit_count===38);
 ck("no new native authority",cfg.guard_created===false&&cfg.ref_created===false&&p.operations.original===0&&p.operations.ref===0);
 const failures=checks.filter(q=>!q.pass);return{schema:"p196.remaining28-source03-concrete-author-checks.v1",status:failures.length?"FAIL":"PASS",checks,check_count:checks.length,failures};
}
