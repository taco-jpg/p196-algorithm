function reviewCertificateRecovery(I,H){
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const checks=[];function need(ok,label){checks.push({label,pass:!!ok});if(!ok)throw Error(label);}
 const F=I.raw,j=p=>JSON.parse(F[p]),plan=j("plan.json"),official=j("expected_official_plan.json"),cr=j("original_evidence/original_compile_receipt.json"),original=j("original_evidence/original_official_plan.json"),rq=j("requirements.json"),base=j("history/original_hosted_source/requirements.json"),d=j("source_derivation.json");
 need(I.commit.sha==="4ad8bab9bc7b4cbec170cd6501ad549b2b8c851d","Exact source commit");
 need(I.commit.commit.tree.sha==="0471b421927468c805a9ff02b7c1427df42ad5c5","Exact source tree");
 need(eq(I.commit.parents.map(x=>x.sha),["eb3510a1459f8b8e914a8f53a68aa110d1467dd7"]),"Exact original context custody parent");
 need(I.commit.files.length===205&&I.manifest.files.length===204,"205 immutable packet paths");
 const paths=new Map(I.commit.files.map(r=>[r.filename,r]));
 need(new Set(I.manifest.files.map(r=>r.path)).size===204,"Unique204 source descriptors");
 for(const r of I.manifest.files){const f=paths.get(plan.package+"/"+r.path);need(!!f&&f.sha===r.git_blob&&f.status==="added","Source Git identity "+r.path);if(F[r.path]!==undefined){need(H(F[r.path]).sha256===r.sha256&&H(F[r.path]).bytes===r.bytes,"Raw source identity "+r.path);}}
 need(paths.get(plan.package+"/source_manifest.json").sha==="43d107847f01253b1323a0b0da8e99e2a02f0fc7","Manifest Git identity");
 need(eq(I.shapeInput.expected_source_paths.slice().sort(),I.manifest.files.map(r=>r.path).sort()),"Metadata scope equals actual whole source manifest");
 for(const row of I.shapeInput.source_rows){const r=I.manifest.files.find(x=>x.path===row.path);need(eq(row,r),"Shape metadata exact source row "+row.path);}
 const pairs={coordinator:["history/original_hosted_source/run_fixed_batch.py","run_first_official.py"],binding_guard:["history/original_hosted_source/batch_binding.py","batch_binding.py"],wrapper_template:["history/original_hosted_source/templates/ProfileCompactCertificateCompleteness/run_first_replay.py.template","run_first_replay.py.template"],restorer:["history/original_hosted_source/restore_inputs.py","restore_inputs.py"],producer:["history/original_hosted_source/print_retained_diagnostics.py","print_retained_diagnostics.py"],workflow:["history/original_hosted_source/workflow.yml.draft","workflow.yml.draft"]};
 let operations=0,substitutions=0;
 for(const [name,[oldPath,newPath]]of Object.entries(pairs)){let s=F[oldPath];const r=d.operations[name];need(H(s).sha256===r.parent_sha256&&H(s).bytes===r.parent_bytes,"Derivative parent "+name);const undo=[];
   for(const op of r.operations){need(op.from.length>0&&op.count>=1&&op.count<=4096,"Bounded search "+name);const parts=s.split(op.from),offsets=[];let at=0;for(let k=0;k<parts.length-1;k++){at+=parts[k].length;offsets.push(at);at+=op.from.length;}need(eq(offsets,op.positions_in_input)&&offsets.length===op.count,"Independent input offsets "+name+":"+operations);const outOffsets=offsets.map((v,k)=>v+k*(op.to.length-op.from.length));need(eq(outOffsets,op.positions_in_output),"Independent output offsets "+name+":"+operations);need(H(s).sha256===op.input_sha256,"Operation input hash");s=parts.join(op.to);need(H(s).sha256===op.output_sha256,"Operation output hash");undo.push({op,offsets:outOffsets});operations++;substitutions+=offsets.length;}
   need(s===F[newPath]&&H(s).sha256===r.output_sha256&&H(s).bytes===r.output_bytes,"Whole exact derivative "+name);
   for(const {op,offsets}of undo.reverse())for(const at of offsets.slice().reverse()){need(s.slice(at,at+op.to.length)===op.to,"Inverse anchor "+name);s=s.slice(0,at)+op.from+s.slice(at+op.to.length);}
   need(s===F[oldPath],"Whole exact inverse "+name);
 }
 need(operations===44&&substitutions===45,"Exact six-program44/45 derivation");
 const target=official.modules[0],obj=rq.contents[plan.original_object_sha256];
 need(obj.kind==="git_blob"&&obj.blob==="23c191c56124f47bfede00f384af8831df6bad8a"&&obj.sha256===cr.object_sha256&&obj.bytes===128520,"Restore genuine original object directly");
 need(cr.status==="COMPILER_SUCCESS"&&cr.returncode===0&&cr.source_sha256===plan.original_source_sha256,"Exact accepted source success");
 need(eq(official.modules,original.modules)&&eq(official.accepted_module_pins,original.accepted_module_pins)&&eq(official.closures,original.closures),"Original theorem source/object/closure descriptors unchanged");
 need(official.source_packet_subdirectory==="reproduction/actual196_numeric_certificate_chain_41ada/hosted_linter_repair_0001","Corrected actual original source package");
 const guard=F["batch_binding.py"],coord=F["run_first_official.py"],wrapper=F["expected_run_first_replay.py"],wf=F["workflow.yml.draft"],helper=F["replay_owned_module.py"];
 need(H(helper).sha256==="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c"&&helper===F["history/original_hosted_source/replay_owned_module.py"],"Accepted official proof helper byte-identical");
 need(coord.includes("NAMES = ('ProfileCompactCertificateCompleteness',)")&&!coord.includes("def compile_stage(")&&!coord.includes("def prepare_stage(")&&!coord.includes("def freeze_official("),"Only stage zero and no target compilation function");
 const auth=guard.slice(guard.indexOf("def require_official_authorization"));
 need(auth.indexOf("recovery_authority()")>=0&&auth.indexOf("recovery_authority()")<auth.indexOf(" = authority()")&&auth.includes("need(index == 0"),"Fresh authority precedes historical evidence and excludes stage1");
 need(coord.includes("GITHUB_RUN_ATTEMPT') == '1'")&&coord.includes("No second recovery run for this source and workflow")&&coord.includes("[row['sha'] for row in commit['parents']] == [dispatch['expected_parent']]"),"First-attempt single-run sole-parent gate");
 need(coord.includes("need(not D.exists()")&&coord.includes("need(not gate.exists()")&&coord.includes("need(not (gate / 'invocations').exists()"),"Fresh recovery and official invocation directories");
 need(coord.split("child([sys.executable").length-1===2&&coord.includes("str(prepared / 'restore_inputs.py')")&&coord.includes("str(gate / 'run_first_replay.py')"),"Only restoration and one official wrapper child");
 need(wrapper.split("helper.main()").length-1===1&&wrapper.includes("need(not list(history.glob('attempt_*'))"),"One helper call and no earlier proof attempt");
 need(wrapper.includes("source_packet_subdirectory'] == 'reproduction/actual196_numeric_certificate_chain_41ada/hosted_linter_repair_0001'"),"Failed literal is corrected in executing wrapper");
 need(wrapper.includes("rec['source_recompile'] is False")&&wrapper.includes("['official_kernel_replay','imported_axiom_audit']"),"Two required official stages and no rebuild");
 need(wrapper.includes("binding_guard.recovery_protection_snapshot()")&&wrapper.includes("need(after == before"),"Additional immutable recovery protections checked before and after");
 need(plan.maximum_new_target_compilations===0&&plan.maximum_new_same_object_replays===1&&plan.maximum_new_endpoint_audits===3&&plan.stage1_execution_authorized===false,"0 compile1 replay3 audit boundary");
 const root=j("original_evidence/root_strict_acceptance.json"),peer=j("original_evidence/independent_strict_review.json"),ctx=j("original_evidence/context_receipt.json"),ctxPeer=j("original_evidence/context_independent_review.json");
 need(root.status==="STRICT_COMPILED_SAME_OBJECT_OFFICIAL_RECOVERY_PENDING"&&root.object.sha256===target.object_sha256&&root.source_recompile_authorized===false,"Root strict adoption");
 need(peer.strict_compile_accepted===true&&peer.object.sha256===target.object_sha256&&peer.actual_official_helper_calls===0,"Actual independent strict peer");
 need(ctx.status==="PASS_EXACT_ORIGINAL_CONTEXT_ONLY_NO_PROOF_ACCEPTANCE"&&ctx.selected.sha256===plan.original_context_sha256&&ctx.selected_body_openings===1,"Closed exact original selected context");
 need(ctxPeer.status==="PASS_NUMERIC_CERTIFICATE_STAGE0_ORIGINAL_SELECTED_CONTEXT_CUSTODY","Actual selected-context peer");
 for(const key of ["actual_official_helper_calls","official_kernel_replays","fresh_imported_endpoint_audits"])need(root[key]===0,"Original unfinished proof counter "+key);
 const protectedDest=new Map(rq.destinations.map(r=>[r.path,r])),ROOT="/workspace/scratch/41adaf5a294f/";
 need(protectedDest.size===2535&&rq.destinations.length===2535&&Object.keys(rq.contents).length===1519,"Exact recovered path and payload counts");
 for(const r of base.destinations)need(eq(protectedDest.get(r.path),r),"Original restoration destination retained "+r.path);
 for(const [path,pin]of Object.entries(original.files)){need(eq(official.files[path],pin),"Original official row retained "+path);const r=protectedDest.get(ROOT+path);need(!!r&&r.sha256===pin.sha256&&r.bytes===pin.bytes,"Original official bytes supplied "+path);}
 for(const [path,sha]of Object.entries(cr.protected_inputs_before)){const relative=path.startsWith(ROOT)?path.slice(ROOT.length):path;need(official.files[relative]?.sha256===sha,"Original strict protection retained "+path);}
 const activation=j("activation_contract.json"),bindings=activation.required_exact_review_and_dispatch_fields;
 need(eq(bindings,I.request.required_exact_fields),"Exact requested execution fields");
 const actualFields={plan_sha256:"plan.json",coordinator_sha256:"run_first_official.py",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",binding_guard_sha256:"batch_binding.py",official_plan_sha256:"expected_official_plan.json",official_wrapper_sha256:"expected_run_first_replay.py",helper_sha256:"replay_owned_module.py",original_context_sha256:"original_evidence/original_execution_context.json",strict_acceptance_sha256:"original_evidence/root_strict_acceptance.json",workflow_sha256:"workflow.yml.draft",diagnostic_sha256:"print_retained_diagnostics.py",diagnostic_contract_sha256:"diagnostic_contract.json",diagnostic_budget_sha256:"diagnostic_budget.json"};
 for(const [key,path]of Object.entries(actualFields))need(bindings[key]===H(F[path]).sha256,"Executing named file exact "+key);
 need(activation.expected_activation_changed_paths.length===3&&activation.required_dispatch_mode==="FIRST_STAGE0_SAME_OBJECT_OFFICIAL_ONLY","Three-file concrete activation");
 need(wf.includes("branches: [research/41ada-numeric-certificate-stage0-official-recovery1]")&&wf.includes("cancel-in-progress: false")&&wf.includes("if: always()")&&wf.includes("actions/upload-artifact@v4"),"Isolated workflow with durable evidence");
 need(plan.address_space_limit_bytes===8589934592&&plan.timeout_per_official_step_seconds===1200&&plan.lean_threads===1,"Unchanged official resource limits");
 return {schema:"p196-root-certificate-recovery-independent-metadata-review-v1",status:"PASS",independent_root_checks:checks.length,all_checks_pass:true,checks,programs:6,exact_operations:operations,exact_substitutions:substitutions,subject_calls:0,original_intake_calls:0,source_evaluations:0,compiler_calls:0,checker_calls:0};
}