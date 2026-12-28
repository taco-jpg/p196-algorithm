function verifyFifthAppend03(I,B,G,parse){
 const checks=[],same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),J=x=>JSON.stringify(x,null,2)+"\n";
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(x,y)=>same(canon(x),canon(y)),ck=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 const text=p=>{const s=B[p.git_blob];if(typeof s!=="string")throw Error("Missing "+p.git_blob);return s;},obj=p=>JSON.parse(text(p));
 for(const p of I.complete_ordinary_inputs){const q=G.textPin(text(p));for(const f of ["git_blob","sha256","bytes"])ck("full_identity:"+p.git_blob+":"+f,q[f]===p[f]);}
 const R=I.roles,A=obj(R.api),D=obj(R.control_inverse),C=obj(R.contract),P=obj(R.runtime_inventory),Q=obj(R.parent_resolution),K=obj(R.historical_graft),E=obj(R.baseline_binding),d=obj(R.generator_inputs),o=obj(R.outer),plan=obj(R.append_plan),oldO=obj(d.baseline.outer),oldPlan=obj(d.baseline.append_plan),profile=obj(A.current.profile);
 const regenerated=eval("("+text(R.generator)+")")(d,B,G);
 for(const role of ["wrapper","outer","workflow","append_plan","packer"])ck("exact_generator_file:"+role,regenerated.files[role]===text(R[role]));
 ck("exact_generator_inverse",J(regenerated.inverse)===text(R.control_inverse));
 function applyText(before,groups,role){let t=before;for(const g of groups){ck(role+":"+g.label+":before_pin",eq(G.textPin(t),g.before_pin));const positions=[];let at=0;while((at=t.indexOf(g.before,at))>=0){positions.push(at);at+=g.before.length;}ck(role+":"+g.label+":all_offsets",eq(positions,g.before_offsets_utf16)&&positions.length===g.count);t=t.split(g.before).join(g.after);ck(role+":"+g.label+":after_pin",eq(G.textPin(t),g.after_pin));}return t;}
 for(const role of ["wrapper","workflow","packer"]){const section=D[role],before=text(d.baseline[role]),after=text(R[role]);ck("forward_whole:"+role,applyText(before,section.groups,role)===after);let rev=after;for(const g of [...section.groups].reverse()){ck("reverse_count:"+role+":"+g.label,rev.split(g.after).length-1===g.count);rev=rev.split(g.after).join(g.before);}ck("reverse_whole:"+role,rev===before);}
 for(const role of ["append_plan","outer"]){const sec=D[role],before=obj(sec.before),after=obj(sec.after),forward=JSON.parse(JSON.stringify(before)),reverse=JSON.parse(JSON.stringify(after));for(const g of sec.changes){let x=forward,y=reverse;for(const p of g.path.slice(0,-1)){x=x[p];y=y[p];}const z=g.path.at(-1);ck("json_before:"+role+":"+g.path.join("."),eq(x[z],g.before));ck("json_after:"+role+":"+g.path.join("."),eq(y[z],g.after));x[z]=g.after;y[z]=g.before;}ck("json_forward_whole:"+role,J(forward)===text(sec.after));ck("json_reverse_whole:"+role,J(reverse)===text(sec.before));}
 ck("six_wrapper_groups",D.wrapper.groups.length===6);
 ck("three_workflow_groups_twelve_regions",D.workflow.groups.length===3&&D.workflow.groups.reduce((s,g)=>s+g.count,0)===12);
 ck("one_packer_group",D.packer.groups.length===1);
 ck("one_plan_nine_outer_groups",D.append_plan.changes.length===1&&D.outer.changes.length===9);
 let declarations=0,oldDeclarations=0;
 for(const row of A.bodies){const s=text(row.source),before=text(row.baseline),ds=parse(s,G),ods=parse(before,G);declarations+=ds.length;oldDeclarations+=ods.length;
  ck("complete_api_source:"+row.role,s===row.complete_source);
  ck("complete_api_declarations:"+row.role,eq(ds,row.declarations));
  ck("declaration_count:"+row.role,ds.length===row.declarations.length);
  for(const z of row.declarations){const id=row.role+":"+z.indent+":"+z.name;
   ck("span_containment:"+id,Number.isInteger(z.start_utf16)&&0<=z.start_utf16&&z.start_utf16<=z.header_end_utf16&&z.header_end_utf16<=z.end_utf16&&z.end_utf16<=s.length);
   ck("exact_header:"+id,s.slice(z.start_utf16,z.header_end_utf16)===z.header);
   ck("exact_body:"+id,s.slice(z.start_utf16,z.end_utf16)===z.definition);
   ck("header_identity:"+id,eq(G.textPin(z.header),z.header_pin));
   ck("body_identity:"+id,eq(G.textPin(z.definition),z.definition_pin));
  }
  ck("all_baseline_comparisons:"+row.role,row.comparison.length===ods.length);
  for(const z of ods){const id=row.role+":"+z.indent+":"+z.name,now=ds.find(x=>x.name===z.name&&x.indent===z.indent),cmp=row.comparison.find(x=>x.name===z.name&&x.indent===z.indent);
   ck("old_header_unchanged:"+id,!!now&&now.header===z.header);
   ck("comparison_binding:"+id,!!cmp&&(cmp.before_header?eq(cmp.before_header,z.header_pin):eq(row.source,row.baseline))&&eq(cmp.before_definition,z.definition_pin)&&(cmp.after_header?eq(cmp.after_header,now.header_pin):eq(row.source,row.baseline))&&eq(cmp.after_definition,now.definition_pin)&&cmp.header_unchanged===(now.header===z.header)&&cmp.complete_body_unchanged===(now.definition===z.definition));
   if(!(row.role==="adapter"&&z.name==="validate_inputs"))ck("old_body_unchanged:"+id,!!now&&now.definition===z.definition);
  }
  if(row.role==="adapter")ck("one_added_helper_and_one_changed_body",ds.length===40&&ods.length===39&&row.added_declarations.length===1&&row.added_declarations[0].name==="recover_shared_carry"&&row.comparison.filter(z=>!z.complete_body_unchanged).length===1);
 }
 ck("all317_current316_baseline_declarations",declarations===317&&oldDeclarations===316);
 const wrapper=text(R.wrapper),workflow=text(R.workflow),packer=text(R.packer);
 function py(s){let out="",quoted=false,escaped=false;for(let j=0;j<s.length;){const c=s[j];if(quoted){out+=c;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;j++;continue;}if(c==='"'){quoted=true;out+=c;j++;continue;}let found=false;for(const[u,v]of[["True","true"],["False","false"],["None","null"]])if(s.slice(j,j+u.length)===u){out+=v;j+=u.length;found=true;break;}if(!found){out+=c;j++;}}return JSON.parse(out);}
 const globals={};for(const line of wrapper.split("\n")){const m=/^([A-Z][A-Z0-9_]*) = (.*)$/.exec(line);if(m){try{globals[m[1]]=py(m[2]);}catch{}}}
 ck("fresh_branch_workflow",globals.BRANCH===o.branch&&globals.WORKFLOW===o.workflow_path&&o.branch===d.branch&&o.workflow_path===d.workflow_path);
 const withoutRunner=JSON.parse(JSON.stringify(o));delete withoutRunner.runner;
 ck("complete_PLAN_STATIC",eq(globals.PLAN_STATIC,withoutRunner));
 ck("complete_HELPERS_APPEND_CONTROL",eq(globals.HELPERS,o.helpers)&&eq(globals.APPEND_CONTROL,o.append_intake));
 ck("complete_profile_literal",eq(globals.APPEND_PROFILE,profile));
 ck("current_outer_runner",o.runner.sha256===R.wrapper.sha256&&o.runner.bytes===R.wrapper.bytes);
 ck("current_output_packer_identity",globals.OUTPUT_TRANSPORT===R.packer.sha256&&o.helpers.result_content.sha256===R.packer.sha256&&o.helpers.result_content.bytes===R.packer.bytes);
 ck("current_appender_digest_all_consumers",plan.intake_sha256===A.current.appender.sha256&&o.append_intake.controller.sha256===A.current.appender.sha256&&o.helpers.append_controller.sha256===A.current.appender.sha256&&packer.includes('INTAKE_SHA = "'+A.current.appender.sha256+'"'));
 ck("current_appender_bytes",o.append_intake.controller.bytes===51436&&o.helpers.append_controller.bytes===51436);
 ck("current_append_plan_digest",o.append_intake.plan.sha256===R.append_plan.sha256&&o.append_intake.plan.bytes===R.append_plan.bytes);
 ck("current_workflow_outer_guard",workflow.includes("PREFIX_PLAN_SHA256: '"+R.outer.sha256+"'"));
 ck("current_append_logical_path",plan.intake_path===P.additional_canonical_adapter_alias.path&&eq(P.additional_canonical_adapter_alias.pin,A.current.appender));
 ck("old_parent_result_c6_preserved",globals.PARENT_INTAKE===d.validators.historical_c6.sha256&&globals.RESULT_INTAKE===d.validators.historical_c6.sha256);
 ck("current_validator279f_preserved",globals.CURRENT_RESULT_INTAKE===d.validators.parent.sha256&&o.result_intake.controller_sha256===d.validators.parent.sha256);
 for(const name of ["artifacts","source","original_intake","result_intake","actual_parent_plan","accepted_parent","original_native_input","expected_result","validation_result","approvals","limits"])ck("unchanged_outer:"+name,eq(o[name],oldO[name]));
 for(const name of Object.keys(oldPlan).filter(x=>x!=="intake_sha256"))ck("unchanged_append_plan:"+name,eq(plan[name],oldPlan[name]));
 ck("fixed_limits",eq(o.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260,intake_wall_seconds:3600}));
 ck("workflow_first_attempt",workflow.includes("assert os.environ[\'GITHUB_RUN_ATTEMPT\']==\'1\'"));
 ck("workflow140min_read_only",workflow.includes("timeout-minutes: 140")&&workflow.includes("contents: read")&&workflow.includes("actions: read")&&workflow.includes("persist-credentials: false"));
 ck("workflow_sole_branch_and_path",workflow.includes("branches: ["+o.branch+"]")&&workflow.includes("- "+o.workflow_path)&&workflow.includes("'refs/heads/"+o.branch+"'"));
 const sparse=[...workflow.matchAll(/^            \/(.+)$/gm)].map(m=>m[1]);
 ck("complete_sparse_paths",eq(sparse,P.rows.map(r=>r.path))&&new Set(sparse).size===146);
 const byPath=new Map(P.rows.map(r=>[r.path,r])),parentLeaves=new Map(Q.leaves.map(x=>[x.path,x])),missing=new Set(Q.missing.map(x=>x.path));
 ck("fixed_parent_binding",eq(P.fixed_parent,I.fixed_parent)&&eq(Q.root,I.fixed_parent)&&eq(A.fixed_parent,I.fixed_parent));
 const trees=new Map(Q.nodes.map(n=>[n.sha,n]));
 for(const node of Q.nodes){ck("parent_complete_tree:"+node.sha,!node.truncated&&G.treeHash(node.tree)===node.sha);ck("parent_unique_tree_entries:"+node.sha,new Set(node.tree.map(e=>e.path)).size===node.tree.length);}
 function resolve(path){let sha=I.fixed_parent.tree;const names=path.split("/");for(let i=0;i<names.length;i++){const n=trees.get(sha);if(!n)return null;const e=n.tree.find(x=>x.path===names[i]);if(!e)return null;if(i===names.length-1)return e;if(e.type!=="tree")return null;sha=e.sha;}return null;}
 for(const r of P.rows){ck("checkout_safe_path:"+r.path,!r.path.startsWith("/")&&!r.path.split("/").includes("..")&&r.mode==="100644"&&r.type==="blob");
  if(r.placement==="EXACT_INHERITED_ROOT173"){const e=resolve(r.path);ck("checkout_inherited_identity:"+r.path,!!e&&e.type==="blob"&&e.mode===r.mode&&e.sha===r.pin.git_blob&&e.size===r.pin.bytes);ck("checkout_inherited_receipt:"+r.path,parentLeaves.has(r.path));}
  else ck("checkout_current_additive:"+r.path,missing.has(r.path)&&r.placement==="CURRENT_ADDITIVE_INSTALL");
  if(r.opaque_existing_body)ck("opaque_metadata_only:"+r.path,r.placement==="EXACT_INHERITED_ROOT173"&&r.body_read_by_current_author===false);
  else ck("ordinary_current_checkout_body:"+r.path,typeof B[r.pin.git_blob]==="string"&&eq(G.textPin(B[r.pin.git_blob]),r.pin));
 }
 ck("runtime_counts",P.rows.length===146&&P.rows.filter(r=>r.placement==="EXACT_INHERITED_ROOT173").length===126&&P.rows.filter(r=>r.placement==="CURRENT_ADDITIVE_INSTALL").length===20&&P.rows.filter(r=>r.opaque_existing_body).length===119);
 function paths(x){const arr=[];function rec(v){if(!v||typeof v!=="object")return;if(v.path&&v.sha256&&v.bytes!==undefined)arr.push(v);for(const y of Object.values(v))rec(y);}rec(x);return arr;}
 for(const x of paths(o)){const r=byPath.get(x.path);if(x.path===o.artifacts.original_result.file.path){const assembler=A.bodies.find(z=>z.role==="result_assembler").complete_source;const get=name=>JSON.parse(assembler.split("\n").find(line=>line.startsWith(name+"=")).slice(name.length+1));ck("outer_reconstructed_member:"+x.path,!r&&get("MEMBER_REL")===x.path&&get("MEMBER_SHA")===x.sha256&&get("MEMBER_BYTES")===x.bytes&&get("MEMBER_GIT")===x.git_blob&&workflow.includes('reassemble_fifth_original.py')&&workflow.includes(x.path)&&assembler.includes('assert mf==root/PARTS_DIR/\'PARTS.json\' and out==root/MEMBER_REL'));}else ck("outer_actual_consumer:"+x.path,!!r&&r.pin.sha256===x.sha256&&r.pin.bytes===x.bytes);}
 ck("diagnostic_graft_inherited",resolve(P.diagnostic_graft.path)?.sha===P.diagnostic_graft.tree&&P.diagnostic_graft.tree==="966c65d46e812c974a113be40eaf41f311ea3498");
 ck("source_checkout_unchanged",P.native_source_checkout.never_remote_get===true&&Object.keys(P.native_source_checkout.tracked_inputs).length===518&&P.native_source_checkout.full_original_checkout_unchanged===true&&eq(P.native_source_checkout,obj(R.old_checkout).source_checkout));
 ck("historical55_graft_qualified",K.files===55&&K.expected_files.length===55&&K.historical_appender_selected===false&&K.current_selected_source.git_blob===A.current.appender.git_blob);
 const ht=new Map(K.complete_tree_metadata.map(t=>[t.sha,t]));for(const n of ht.values())ck("historical_tree_identity:"+n.sha,!n.truncated&&G.treeHash(n.tree)===n.sha);
 for(const f of K.expected_files){const rel=f.path.slice(K.path.length+1).split("/");let sha=K.tree,e=null;for(let i=0;i<rel.length;i++){e=ht.get(sha)?.tree.find(x=>x.path===rel[i]);if(!e)break;sha=e.sha;}ck("historical_full_file:"+f.path,!!e&&e.type==="blob"&&e.mode===f.mode&&e.sha===f.pin.git_blob&&e.size===f.pin.bytes);}
 const sr=obj(R.source_peer_report),sc=obj(R.source_peer_checks),sh=obj(R.source_peer_handoff),sct=obj(R.source_peer_custody);
 ck("source_review_exact_current",sh.source.git_blob===A.current.appender.git_blob&&eq(sh.report,R.source_peer_report)&&eq(sh.checks,R.source_peer_checks)&&eq(sh.custody,R.source_peer_custody));
 ck("source_review_complete207",sc.passed===207&&sc.failed===0&&sc.checks.length===207&&sc.checks.every(c=>c.pass===true));
 ck("source_budget_qualification",sr.status==="PASS_GENUINE_FIXED_CARRY_SOURCE_REUSE_REVIEW_BUDGET_UNESTABLISHED"&&sh.actual626===null);
 ck("separate_authorship_role",A.review_roles.control_author==="periodic_gluing"&&A.review_roles.source_author==="root"&&A.review_roles.prior_source_reviewer==="periodic_gluing"&&A.review_roles.independent_current_control_peer===null);
 ck("actual_execution_baseline",E.execution.head==="57446ed9b4d6339ccf3083e668f3de6535f7b14f"&&E.execution.run===52299635781&&E.execution.job===161743019430&&E.execution_commit_metadata.sha===E.execution.head&&E.execution_commit_metadata.tree.sha===E.execution.tree);
 ck("failed_baseline_not_reclassified",E.diagnostic_facts.child_exit_code===-9&&E.diagnostic_facts.signal==="SIGKILL"&&E.diagnostic_facts.receipt_status==="starting"&&C.observed_failure.exact_cause==="UNKNOWN"&&C.observed_failure.interrupted_stage==="UNKNOWN");
 ck("all_original_guards",eq(E.original_guards.artifacts,[18055898653,18057625949])&&E.original_guards.original_artifacts_and_both_ownlogs==="CONSUMED_FOREVER"&&E.original_guards.excluded_incomplete_never_request===18055229716);
 ck("no_output_or_native_claim",A.actual626===null&&C.actual626===null&&P.actual626===null&&C.compiler_calls===0&&C.checker_calls===0&&C.graph_queries===0&&C.proof_replay===0&&C.new_kernel_credit===0&&C.first_ref===null&&C.activation===null);
 return{schema:"p196.e8-fifth-after-sixth625-intake03.author-static-checks.v1",status:checks.every(c=>c.pass)?"PASS_COMPLETE_CURRENT_CONTROL_STATIC_REPRODUCTION":"FAIL_CURRENT_CONTROL_STATIC_REPRODUCTION",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,current:A.current,fixed_parent:I.fixed_parent,role:"AUTHOR_CONTROL_CHECKS_NOT_INDEPENDENT_PEER",actual626:null,no_runtime_or_original_action:true};
}
