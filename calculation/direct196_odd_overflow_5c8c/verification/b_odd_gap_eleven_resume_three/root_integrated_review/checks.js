function reviewIntegrated(I) {
  const {bodies:B,policy:p,oldPolicy:op,constants:K,inventory:inv,cases:cases,manifest,integrity:U}=I;
  const C="calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1";
  const W=".github/workflows/research-direct196-b-odd-gap-eleven-native.yml";
  const checks=[];const ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const eq=(a,b)=>stable(a)===stable(b);
  const text=n=>B[C+"/"+n];
  const has=(n,token)=>text(n).includes(token);
  const before=(n,a,b)=>text(n).indexOf(a)>=0&&text(n).indexOf(b)>text(n).indexOf(a);
  const orig=p.target_order.slice(0,3),fresh=p.target_order.slice(3);
  ck("candidate repository",p.repository==="taco-jpg/p196-algorithm");
  ck("reserved continuation branch",p.branch==="ci/direct196-b-odd-gap-eleven-resume3-a6d80fa4-5c8c105226cc");
  ck("unchanged31 order",eq(p.target_order,op.target_order)&&p.target_order.length===31);
  ck("target constant exact",eq(K.EXPECTED_TARGETS,p.targets));
  ck("fixed scope constant exact",eq(K.FIXED_SCOPE,p.scope));
  ck("all target fields unchanged except PhysicalGap proof source digest",
     p.target_order.every(n=>{const a=JSON.parse(JSON.stringify(p.targets[n]));a.source_sha256=op.targets[n].source_sha256;return eq(a,op.targets[n]);})&&
     p.target_order.filter(n=>p.targets[n].source_sha256!==op.targets[n].source_sha256).join()==="P196.Direct196Overflow.BFivePhysicalGap");
  ck("same original input map",eq(p.input_modules,op.input_modules)&&eq(p.expected_provenance_counts,op.expected_provenance_counts));
  ck("same runtime limits utility protected and preserved authority",["runtime","limits","utility_path","utility_sha256","protected_sha256","preserved_file_sha256","imports_file","imports_sha256"].every(k=>eq(p[k],op[k])));
  ck("unchanged older retained contexts and I plan",["retained_stage1","retained_finite8","retained_b_finite3","retained_b_finite6","retained_i","reuse_i"].every(k=>eq(p[k],op[k])));
  ck("current J constants exact",eq(p.retained_j,K.RETAINED_J)&&eq(p.reuse_j_three,K.REUSE_J_THREE));
  ck("exact original3/fresh28 partition",eq(orig,p.reuse_j_three.completed_modules)&&eq(fresh,p.reuse_j_three.fresh_modules)&&fresh.length===28);
  ck("ready338 final366 and separate actions",p.scope.accepted_inputs===335&&p.scope.ready_inputs===338&&p.scope.closure_modules===366&&p.scope.fresh_actions===112&&p.scope.reused_target_actions===12);
  const endpoints=ns=>ns.flatMap(n=>p.targets[n].new_endpoints),defs=ns=>ns.flatMap(n=>p.targets[n].definition_endpoints);
  ck("fresh92 original6 cumulative98 mathematical endpoints",endpoints(fresh).length===92&&endpoints(orig).length===6&&endpoints(p.target_order).length===98&&new Set(endpoints(p.target_order)).size===98);
  ck("three fresh definition signatures with zero original signatures",defs(fresh).length===3&&defs(orig).length===0&&new Set(defs(fresh)).size===3);
  ck("mathematical and definition endpoints disjoint",endpoints(p.target_order).every(n=>!defs(p.target_order).includes(n)));
  const changed=Object.keys(op.program_sha256).filter(k=>p.program_sha256[k]!==op.program_sha256[k]);
  const adds=Object.keys(p.program_sha256).filter(k=>!(k in op.program_sha256));
  ck("program map 61 additions 12 changed no removals",adds.length===61&&changed.length===12&&Object.keys(op.program_sha256).every(k=>k in p.program_sha256),{added:adds.length,changed:changed.length});
  for(const name of changed)ck("current changed program pin: "+name,typeof B[name]==="string"&&U.sha256(B[name])===p.program_sha256[name]);
  for(const [name,body]of Object.entries(B).filter(([name])=>name in p.program_sha256&&!changed.includes(name)))ck("current supplied program pin: "+name,U.sha256(body)===p.program_sha256[name]);
  ck("historical J policy is whole exact old policy",B[C+"/historical_j/policy.json"]===I.oldPolicyBody);
  ck("historical J common is whole exact old common",B[C+"/historical_j/common.py"]===I.oldCommonBody);
  ck("historical immutable helper unchanged",p.program_sha256[C+"/restore_i.py"]===op.program_sha256[C+"/restore_i.py"]);
  for(const item of inv.selected){let b=p.targets[item.module];ck("selected source/API binding: "+item.module,!!b&&item.source.sha256===b.source_sha256&&item.audit.sha256===b.audit_sha256&&eq(item.imports,b.imports)&&eq(item.endpoints,b.endpoints)&&eq(item.definition_endpoints,b.definition_endpoints)&&item.source_api_review.status==="SOURCE_ONLY_PEER_COMPLETE");}
  ck("selected inventory exact31 order",inv.selected.length===31&&eq(inv.selected_order,p.target_order));
  ck("selected inventory 335/338/366 3/28 6/92 12/112",inv.accepted_original_context===335&&inv.ready_object_context===338&&inv.complete_context===366&&inv.original_j_target_modules===3&&inv.fresh_target_modules===28&&inv.reused_full_type_assertions===6&&inv.fresh_full_type_assertions===92&&inv.reused_target_actions===12&&inv.fresh_action_count===112&&inv.definition_theorem_credit===0);
  ck("input source preparation validates originals before copying",before("prepare.py","restorer.restore(","common.copy_exact(")&&has("prepare.py","bindings == original335"));
  ck("source closure exact366",has("prepare.py","visited == allowed and len(visited) == 366")&&has("prepare.py","imports == expected")&&has("prepare.py",'require(deps == b["imports"]'));
  ck("run validates then installs originals before freezes",before("run.py","restorer.validate_restored(","restorer.install_original_targets(")&&before("run.py","restorer.install_original_targets(","fixed_files ="));
  ck("run ready338 before first input check",before("run.py","len(ready) == 338","        check_inputs({})"));
  const loop=text("run.py").slice(text("run.py").indexOf("for index,name in enumerate(order):"));
  ck("skip original3 before any active target or directory creation",loop.indexOf("if name in original_modules:")>=0&&loop.indexOf("continue")<loop.indexOf('record["active_target"] = name')&&loop.indexOf("continue")<loop.indexOf("node.mkdir("));
  ck("whole original global binding preserved",has("run.py",'common.exact_json(record["targets"][name],restored_targets[name])')&&has("accept.py",'common.exact_json(r["targets"][name],descriptor["original_global_bindings"][name])'));
  ck("one fresh target utility call",has("run.py",'config = {"modules":ready,"targets":{name:b},"target_order":[name]}'));
  ck("accept exact 335 input and366 objects",has("accept.py","inputs==original335==verified_inputs and len(inputs)==335")&&has("accept.py","actual_objects==expected_objects and len(actual_objects)==366"));
  ck("accept exact 112fresh 12reused action split",has("accept.py","actions_seen==124 and fresh_actions_seen==112 and reused_actions_seen==12"));
  for(const s of ["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0","explicit-full-type-and-axiom-audit"])ck("accept all four phases: "+s,has("accept.py",s));
  ck("accept compares complete actual command fields",has("accept.py",'"command":command,"status":"passed","exit_code":0')&&has("accept.py",'digest(log)==action["log_sha256"]')&&has("accept.py",'len(action["cpu_affinity"])==1'));
  ck("accept same-object and whole signature audit",has("accept.py",'"strict_object_and_replayed_object_identical":True')&&has("accept.py",'utility.audit_axioms(')&&has("accept.py",'b["audit_sha256"]==digest(out/"audits"/(short+".lean"))'));
  ck("no canonical or P196 resolution credit",has("accept.py",'"canonical_full_gate_pass":False,"p196_status":"UNDECIDED"')&&has("accept.py",'"definition_theorem_credit":0')&&has("run.py",'"original_j_actions_repeated":0'));
  for(const n of ["test_original_i.py","test_original_j_three.py"])ck("genuine current admission before suite: "+n,before(n,"common.verify(","adapter.load_suite(")&&!has(n,"patch.dict"));
  ck("I fixture exact historical J context after current admission",before("test_original_i.py","common.verify(","common.historical_j_context(")&&has("test_original_i.py","adapter.load_suite(root,historical_policy,historical_common,restorer)"));
  ck("main direct693 declaration 41 direct test methods",has("test_b_odd_gap_eleven.py","MAIN_TEST_COUNT = 693")&&(text("test_b_odd_gap_eleven.py").match(/^    def test_/gm)||[]).length===41);
  ck("main generated case counts",cases.mutations.length===610&&cases.admission.length===15&&cases.entry.length===10&&cases.existing.length===9&&cases.api.length===8);
  let bad=[];for(const c of cases.mutations){let v=p;for(const k of c.path)v=v?.[k];if(!eq(v,c.before)||eq(v,c.value))bad.push(c.label);}
  ck("all610 declared mutations bind genuine before values",bad.length===0,bad);
  const pre=JSON.parse(text("prerequisites.json"));const names=["fresh_control_command","fresh_historical_contract_command","fresh_original_three_command","fresh_original_i_command","fresh_original_j_three_command"];
  ck("retained23 fixture commands exact unchanged",eq(pre.retained_commands,I.oldPrerequisites.retained_commands)&&pre.retained_commands.length===23&&pre.retained_commands.reduce((a,b)=>a+b.test_count,0)===4332);
  ck("28 commands8022 authored cases",pre.required_command_count===28&&pre.required_test_count===8022&&4332+names.reduce((a,n)=>a+pre[n].test_count,0)===8022);
  for(const n of names)ck("fixture command pin: "+n,p.program_sha256[pre[n].path]===pre[n].sha256);
  ck("J3 cases separate no execution claim",pre.fresh_original_j_three_command.test_count===11+684+51+123&&pre.fresh_original_j_three_command.excluded_catalog_candidates===89&&pre.fixture_execution_claimed===false&&pre.native_execution_claimed===false&&pre.counts_are_authored_declarations===true);
  const w=B[W];
  ck("workflow policy pin exact",w.split("PINS_SHA256: "+U.sha256(text("policy.json"))).length-1===2);
  ck("workflow single branch semantic name",w.includes('branches: ["'+p.branch+'"]')||w.includes("branches: ["+p.branch+"]"));
  ck("workflow literal branch satisfies current main fixture",w.includes("branches: ["+p.branch+"]"),{expected:"branches: ["+p.branch+"]",observed:w.split("\n").find(l=>l.includes("branches:"))?.trim(),expected_failure_on_frozen_8bcf:true});
  ck("workflow current admission actual environment no rewriting",w.includes('p["branch"]==os.environ["GITHUB_REF_NAME"]')&&w.includes('os.environ["GITHUB_RUN_ATTEMPT"]=="1"')&&!w.includes("GITHUB_REF_NAME="));
  for(const n of names){const leaf=pre[n].path.split("/").pop(),token='python3 -B "$CONTROL/'+leaf+'"';ck("workflow fixture before acquisition: "+leaf,w.split(token).length===2&&w.indexOf(token)<w.indexOf('python3 -B tools/verify.py --rules-only')&&w.indexOf(token)<w.indexOf('python3 -B "$CONTROL/prepare_original314.py"'));}
  ck("workflow native only after source intake",w.indexOf('python3 -B "$CONTROL/prepare.py"')<w.indexOf('python3 -u -B "$CONTROL/run.py"')&&w.indexOf('python3 -u -B "$CONTROL/run.py"')<w.indexOf('python3 -B "$CONTROL/accept.py"'));
  ck("workflow runtime exact compiler and checker",w.includes('digest(checker)==p["runtime"]["checker_sha256"]')&&w.includes('digest(compiler)==p["runtime"]["compiler_sha256"]')&&w.includes('query(["git","rev-parse","HEAD"],root)==p["runtime"]["checker_commit"]'));
  ck("workflow preserves failed evidence",w.includes("if: always()")&&w.includes("include-hidden-files: true")&&w.includes("retention-days: 90"));
  const out=B[".github/workflows/research-direct196-a-post36-stage1-outputs.yml"];
  ck("historical output workflow manual-only",out.includes("workflow_dispatch:")&&!out.includes("\n  push:"));
  return {schema:"p196.j3-root-integrated-static-review.v1",candidate:"8bcf1b56420ba74583fa41cf8c003994b4d2e2b6",status:"HOLD_ONE_CONFIRMED_FIXTURE_MISMATCH",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),native_execution:false,python_fixture_execution:false,counts_are_source_arithmetic:true};
}
