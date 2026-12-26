function(){
 const i=load("actual196CausalRuntimeIntake"),d=load("actual196CausalRuntimeDelta"),root=load("actual196CausalRuntimeBaselineRootReview"),inner=load("actual196CausalRuntimeBaselineInnerReview"),h=eval("("+load("rootTextPinsFastHelper")+")"),pin=x=>({blob:x.blob,sha256:x.sha256,bytes:x.bytes}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const positions=(s,t)=>{if(!t)throw Error("Empty search");const a=[];let at=0;while((at=s.indexOf(t,at))>=0){a.push(at);at+=t.length;}return a;};
 function replacePositions(s,find,replace,ps){let end=0,out="";for(const p of ps){if(p<end||s.slice(p,p+find.length)!==find)throw Error("Delta span mismatch");out+=s.slice(end,p)+replace;end=p+find.length;}return out+s.slice(end);}
 ck("exact-current-cut-and-Root-source-authority",eq(pin(i.current_cut),load("actual196CausalCurrentSourceCutPins"))&&eq(pin(i.source_review),load("actual196OverflowThreeRootReviewPins")));
 ck("baseline-Root-final-authority",root.reviewer==="/root"&&root.status==="PASS_READY_FOR_ONE_FRESH_ACTIVATION_NOT_A_PROOF_RESULT"&&root.check_count===33&&root.checks.every(x=>x.pass)&&eq(pin(root.complete_inner_review),load("actual196CausalRuntimeBaselineInnerReviewPins")));
 ck("baseline-complete-inner976-bound",inner.check_count===976&&inner.checks.length===976&&inner.checks.every(x=>x.pass));
 ck("author183-complete",load("actual196CausalRuntimeAuthorAudit").check_count===183&&load("actual196CausalRuntimeAuthorAudit").checks.every(x=>x.pass));
 let groups=0,occurrences=0;const details={};
 for(const role of ["controller","collector","bootstrap"]){
  const base=load("actual196CausalRuntimeBase"+role+"Body"),current=load("actual196CausalRuntime"+role+"Body"),part=d.files[role];
  ck(role+":base-pins-exact",eq(h(base),pin(part.base))&&eq(pin(part.base),pin(i.files[role].base))&&eq(pin(inner.runtime_code.pins[role]),pin(part.base)));
  ck(role+":current-pins-exact",eq(h(current),pin(part.current))&&eq(pin(part.current),pin(i.files[role].current)));
  let f=base,n=0;
  for(const g of part.groups){
   ck(role+":"+g.label+":complete-before-occurrences",eq(positions(f,g.before),g.before_positions)&&g.before_positions.length===g.count&&g.after_positions.length===g.count);
   const expectedAfter=g.before_positions.map((p,j)=>p+j*(g.after.length-g.before.length));
   ck(role+":"+g.label+":derived-after-positions",eq(expectedAfter,g.after_positions));
   f=replacePositions(f,g.before,g.after,g.before_positions);
   ck(role+":"+g.label+":all-current-spans",g.after_positions.every(p=>f.slice(p,p+g.after.length)===g.after));
   n+=g.count;
  }
  ck(role+":full-forward-exact",f===current);
  let r=current;
  for(const g of [...part.groups].reverse()){for(let j=g.after_positions.length-1;j>=0;j--){const p=g.after_positions[j];if(r.slice(p,p+g.after.length)!==g.after)throw Error("Reverse span "+role+":"+g.label);r=r.slice(0,p)+g.before+r.slice(p+g.after.length);}ck(role+":"+g.label+":reverse-stage-restored-spans",g.before_positions.every(p=>r.slice(p,p+g.before.length)===g.before));}
  ck(role+":full-reverse-exact",r===base);
  ck(role+":exact-group-and-occurrence-totals",part.groups.length===part.group_count&&n===part.occurrence_count&&n===i.files[role].occurrences&&part.groups.length===i.files[role].groups);
  groups+=part.groups.length;occurrences+=n;details[role]={base:pin(part.base),current:pin(part.current),groups:part.groups.length,occurrences:n,forward_raw_exact:true,reverse_raw_exact:true};
 }
 ck("all36-groups50-occurrences",groups===36&&occurrences===50&&d.group_count===36&&d.occurrence_count===50);
 const c=load("actual196CausalRuntimecontrollerBody"),co=load("actual196CausalRuntimecollectorBody"),b=load("actual196CausalRuntimebootstrapBody"),cut=load("actual196CausalCurrentSourceCut");
 ck("four-explicit-nonremovable-assertion-guards",(c.match(/if not __debug__:/g)||[]).length===1&&(co.match(/if not __debug__:/g)||[]).length===2&&(b.match(/if not __debug__:/g)||[]).length===1);
 ck("controller-explicit-source-namespace",c.includes("namespace=binding['namespace']")&&c.includes("assert [line[10:] for line in data.decode().splitlines() if line.startswith('namespace ')]==[namespace]")&&c.includes("assert [n if n.startswith(namespace) else namespace+n for n in declared]==binding['endpoints']"));
 for(const [m,v]of Object.entries(cut.sources)){const key=m.endsWith("Image")?"actual196OverflowImage":m.endsWith("Earlier121")?"actual196OverflowEarlier121":"actual196OverflowBlocks",body=load(key+"Body");ck("exact-source-namespace-binding:"+m,/^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(v.namespace)&&eq(body.split("\n").filter(x=>x.startsWith("namespace ")).map(x=>x.slice(10)),[v.namespace]));}
 ck("controller-one-input-three-target-twelve-print",c.includes("GROUPS={'actual_overflow':(3,12)}")&&c.includes("assert len(plan['modules'])==1")&&c.includes("'accepted_input_count':1")&&c.includes("all1_inputs_bound_to_root_registry=True,all2_readonly_inputs_verified=True"));
 ck("controller-readonly-nonhardlinked-original-inputs",c.includes("assert not os.path.samefile(original,dest) and dest.stat().st_nlink==1")&&c.includes("assert original.stat().st_mode==dest.stat().st_mode==mode")&&c.includes("assert sha(original)==sha(dest)==binding[kind+'_sha256']"));
 ck("controller-strict-limits-and-unchanged-utility",c.includes("address_space_bytes':8589934592")&&c.includes("'cpu_seconds':1200,'wall_seconds':1210")&&c.includes("util.run_targets(plan,out,payload,compiler,checker,env,receipt,record,generated,check_inputs)"));
 ck("collector-one-pair-two-files",co.includes('GROUPS = {"actual_overflow": (3, 12)}')&&co.includes('assert len(accepted_payload_paths) == 2')&&co.includes('"accepted_input_count": 1')&&co.includes('assert registry["count"] == 1 and len(expected) == 1'));
 ck("collector-remains-data-only",!/^import\s+.*\bsubprocess\b/m.test(co)&&!/^from\s+subprocess\b/m.test(co)&&co.includes('"proof_tool_invocations": 0, "project_helper_invocations": 0')&&co.includes('"original_files_modified": False'));
 ck("collector-same-object-complete-triples-and-allowed-axioms",co.includes('"strict_object_and_replayed_object_identical"')&&co.includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}')&&co.includes('found_axioms["build"] == found_axioms["endpoint_audit"]'));
 ck("collector-original-failures-and-missing-results-preserved",co.includes('"terminal_or_missing_outcomes_were_not_synthesized": True')&&co.includes('"original_master_was_not_rewritten": True')&&co.includes('"acceptance_claimed": False')&&co.includes('"unaccepted_object_inventory"'));
 ck("bootstrap-one-original-data-only-hydration",b.includes('result=hydrator.hydrate(controls/"actual196_foundation1_manifest.json",')&&b.includes('controls/"ACCEPTED_PAIR_REGISTRY.json",')&&b.includes('host/"accepted_inputs",host/"hydration-receipt.json")')&&(b.match(/hydrator\.hydrate\(/g)||[]).length===1&&!b.includes("delta_hydrator"));
 ck("bootstrap-exact-one-pair-contract",b.includes('assert result["dependency_pairs"]==1')&&b.includes('assert len(result["members"])==result["member_count"]==2')&&b.includes('assert result["raw_member_bytes"]==14141783')&&b.includes('assert result["proof_invocations"]==result["accepted_proof_rebuilds"]==0'));
 ck("bootstrap-registry-pin-and-controller-pin",b.includes('REGISTRY="'+i.registry.sha256+'"')&&b.includes('CONTROLLER="'+i.files.controller.current.sha256+'"'));
 ck("bootstrap-invokes-only-fresh-original-attempt",b.includes('os.environ["GITHUB_RUN_ATTEMPT"]=="1"')&&b.includes('assert not host.exists() and not host.is_symlink()')&&b.includes('with intent.open("x") as f:')&&b.includes("invocation_count=1")&&(b.match(/process=subprocess\.run\(command/g)||[]).length===1);
 ck("bootstrap-exact-new-target-union",b.includes('pins["new_targets"]==3 and pins["endpoint_symbols"]==12')&&b.includes("assert len(names)==3"));
 ck("shared-report-relative-contract",b.includes('assert os.environ["REPORT_RELATIVE_PATH"]==report_relative')&&co.includes('assert os.environ["REPORT_RELATIVE_PATH"] == report_relative'));
 ck("fixed-compiler-checker-and-strict-utility",["92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9","e11f65c651edd58d68ba260015d2bfde5102cd7f"].every(s=>c.includes(s)&&co.includes(s)&&b.includes(s)));
 ck("registry-one-exact-original-pair",load("actual196CausalOriginalRegistry").count===1&&load("actual196CausalOriginalRegistry").pairs.length===1&&load("actual196CausalOriginalRegistry").pairs[0].object_sha256===cut.dependency_module_map["P196.Foundations.LychrelDigitSums"].object_sha256);
 const out={schema:"P196_ROOT_ACTUAL196_OVERFLOW01_NARROW_RUNTIME_AUDIT_V1",status:checks.every(x=>x.pass)?"PASS":"FAIL",reviewer:"/root",checks,check_count:checks.length,files:details,groups,occurrences,baseline_root_authority:load("actual196CausalRuntimeBaselineRootReviewPins"),baseline_inner_authority:load("actual196CausalRuntimeBaselineInnerReviewPins"),cut:load("actual196CausalCurrentSourceCutPins"),intake:load("actual196CausalRuntimeIntakePins"),delta:load("actual196CausalRuntimeDeltaPins"),registry:load("actual196CausalOriginalRegistryPins"),restoration_manifest:load("actual196CausalOriginalSubsetManifestPins"),source_count:3,prints:12,input_pairs:1,input_files:2,input_raw_bytes:14141783,new_generic_changes:["explicit exact frozen source namespace validation","four nonremovable assertion guards"],restoration_helper_implementation_review:"SEPARATE_PENDING",native_or_AST_invocations:0,hydrator_invocations:0,proof_invocations:0,acceptance_delta:0,activation:false};
 store("actual196CausalRuntimeRootAudit",out);if(out.status!=="PASS")throw Error(JSON.stringify(checks.filter(x=>!x.pass)));return {status:out.status,checks:checks.length,groups,occurrences};
}
