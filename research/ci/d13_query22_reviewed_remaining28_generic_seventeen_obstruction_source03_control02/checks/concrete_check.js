function checkCurrent28Control02(x) {
 const checks=[]; const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(name,pass)=>checks.push({name,pass:!!pass});
 const c=JSON.parse(x.caller_text), old=JSON.parse(x.baseline_caller_text), cfg=x.config, p=x.programs;
 add("operative status",c.status==="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT");
 add("fresh branch and exact receipt parent",c.branch===cfg.branch&&c.parent_commit===cfg.parent);
 for(const k of ["target_order","targets","files","modules","accepted_context","accepted_after322_groups","target_reachable_project_dependencies","original_source_commit","last_source_delta"])add("literal "+k,equal(c[k],old[k]));
 add("flat staged map1060",Object.keys(c.files).length===1060&&!Object.hasOwn(c.files,"files"));
 add("28 targets and41 audits",c.target_order.length===28&&c.target_order.reduce((a,n)=>a+c.targets[n].endpoints.length,0)===41);
 add("426 modules and39 groups",Object.keys(c.modules).length===426&&c.accepted_after322_groups.length===39);
 for(const op of x.shape.operations)add("six-row correction "+op.path[1],equal(c.public_files[op.path[1]],op.after));
 const consumed=[c.publication_helper,c.selected_hosted_dual_copy.helper,c.selected_hosted_adjacent_copy.helper,c.selected_hosted_dual_copy.plan,c.selected_hosted_adjacent_copy.plan];
 for(const pin of consumed)add("current strict public row "+pin.path,equal(c.public_files[pin.path],{sha256:pin.sha256,bytes:pin.bytes}));
 const source=c.targets[c.target_order[0]],sourceRow=c.public_files[source.public_source_path];add("unchanged first source strict two-field row",Object.keys(sourceRow).length===2&&sourceRow.sha256===old.public_files[source.public_source_path].sha256&&sourceRow.bytes===old.public_files[source.public_source_path].bytes);
 for(const pin of x.new_public_rows)add("new alias two-field "+pin.path,equal(c.public_files[pin.path],{sha256:pin.sha256,bytes:pin.bytes}));
 add("current gate hash",c.controller_sha256===p.gate.current.pin.sha256);
 add("current wrapper pin",equal(c.restoration_helper,p.wrapper.current.pin));
 add("publication current helper",equal(c.publication_helper,p.publication_helper.current.pin));
 for(const [key,role,name,operation]of [["selected_hosted_dual_copy","selected_hosted_helper","DUAL_PLAN",cfg.copy_operation_id],["selected_hosted_adjacent_copy","selected_adjacent_helper","ADJACENT_PLAN",cfg.adjacent_copy_operation_id]]) {
  const plan=x.plans[name];add(name+" operation",plan.copy_operation_id===operation);add(name+" native guard",plan.native_guard===cfg.guard);add(name+" helper",equal(plan.helper,p[role].current.pin));add(name+" selected helper",equal(c[key].helper,p[role].current.pin));
  add(name+" current public plan",equal(c.public_files[c[key].plan.path],{sha256:c[key].plan.sha256,bytes:c[key].plan.bytes}));
 }
 add("wrapper Dual hash",p.wrapper.current.text.includes("DUAL_HELPER_SHA = '"+p.selected_hosted_helper.current.pin.sha256+"'")||p.wrapper.current.text.includes("DUAL_HELPER_SHA = \""+p.selected_hosted_helper.current.pin.sha256+"\""));
 add("wrapper Adjacent hash",p.wrapper.current.text.includes(p.selected_adjacent_helper.current.pin.sha256));
 add("wrapper and gate publication hash",p.wrapper.current.text.includes(p.publication_helper.current.pin.sha256)&&p.gate.current.text.includes(p.publication_helper.current.pin.sha256));
 add("report actual publication hash",p.report.current.text.includes(p.publication_helper.current.pin.sha256));
 add("envelope current28/41",equal(x.envelope.target_order,c.target_order)&&x.envelope.endpoint_audit_count===41);
 add("envelope current caller identity",equal(x.envelope.source_pins,{file:"source_pins.json",blob:x.caller_pin.blob,sha256:x.caller_pin.sha256,bytes:x.caller_pin.bytes}));
 add("envelope guard and status",x.envelope.native_guard===cfg.guard&&x.envelope.status==="BOUND_EXACT_REMAINING28_GENERIC_SEVENTEEN_OBSTRUCTION_SOURCE03_CONTROL02_CALLER");
 add("envelope external",!(x.envelope.repository_path in c.public_files));
 const indent=s=>s.split("\n").map(l=>"          "+l).join("\n").replace(/          $/,"");
 add("whole checkout embedded",x.workflow.includes(indent(x.checkout)));
 add("whole preflight embedded",x.workflow.includes(indent(p.publication_preflight.current.text)));
 for(const [name,pin]of Object.entries({caller:x.caller_pin,envelope:x.envelope_pin,manifest:x.manifest_pin,checkout:x.checkout_pin,report:p.report.current.pin,publisher:p.publisher.current.pin,gate_delta:p.gate.delta.pin}))add("workflow actual "+name+" SHA",x.workflow.includes(pin.sha256));
 add("one exact fetch",x.checkout.split("fetch --no-tags").length-1===1&&x.checkout.includes('--depth=40 --filter=blob:none origin "$GITHUB_SHA"'));
 add("exact39 ancestors",x.checkout_meta.expected_existing_ancestors.length===39&&x.checkout_meta.expected_existing_ancestors[0]===cfg.parent&&x.checkout_meta.expected_existing_ancestors[1]==="8b63da15c6f48cef2feba580774060e369f8eea0");
 add("depth40 exact counts",x.checkout_meta.expected_first_parent_count===40&&x.checkout_meta.expected_total_commit_count===40&&x.checkout_meta.expected_shallow_state===true);
 add("credential cleanup always",x.workflow.includes("Remove checkout credentials\n        if: always()"));
 const lines=x.manifest.trimEnd().split("\n"),set=new Set(lines);
 add("manifest sorted unique",equal(lines,[...set].sort()));
 add("all caller public paths in manifest",Object.keys(c.public_files).every(k=>set.has("/"+k)));
 for(const path of[cfg.package+"/source_pins_chain.json",cfg.package+"/CALLER_ENVELOPE.json",cfg.package+"/CHECKOUT_CANDIDATE.sh",cfg.package+"/CHECKOUT_PATHS.txt",cfg.workflow_path,"lean/lean-toolchain",".gitattributes",".gitignore","AGENTS.md",cfg.report_prefix+"/**"])add("required sparse path "+path,set.has("/"+path));
 add("one fresh report wildcard",lines.filter(l=>l.includes("*")).length===1&&set.has("/"+cfg.report_prefix+"/**"));
 add("limits literal",equal(x.native_plan.limits,x.baseline_limits));
 add("no new source or accepted group",x.native_plan.new_mathematical_source_changes===0&&x.native_plan.new_audit_changes===0&&x.native_plan.shape_control02_repair.new_accepted_copy_groups===0);
 add("source03 closed1/0/0",equal(x.native_plan.closed_source03_zero_credit.counts,{log:1,carrier:0,decode:0})&&x.native_plan.closed_source03_zero_credit.unstarted_count===28);
 return {schema:"p196.same28-control02-concrete-checks.v1",status:checks.every(r=>r.pass)?"PASS":"FAIL",total:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,checks,scope:"Static new operative bindings only. Program193 and the full prior3979-operand source audit are reused; no Python helper, compiler, decoder, native or original operation."};
}
