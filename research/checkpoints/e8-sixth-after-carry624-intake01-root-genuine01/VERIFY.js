function verifySixthRoot(B,H,G,D){
 const checks=[],A=B.artifacts,js=x=>JSON.stringify(H.canon(x)),obj=r=>JSON.parse(A[r].text),eq=(a,b)=>js(a)===js(b);
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const M="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",E="NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile";
 const map=obj("carry_map"),master=obj("sixth_master"),receipt=obj("carry_receipt"),plan=obj("carry_plan"),target=obj("sixth_target_receipt"),outer=obj("current_outer"),result=obj("current_result_plan"),proof=obj("sixth_proof_plan"),req=obj("sixth_required").records,dep=obj("dependencies"),api=obj("api"),contract=obj("contract");
 ck("fixed actual input identity",A.carry_map.pin.git_blob==="592fc2f53f830b8d4766803b9587c6ab602baf8d"&&A.carry_receipt.pin.git_blob==="4c411c1fda3c997d2008511c49ad8511ec2a4782"&&A.carry_plan.pin.git_blob==="6d98dd6fbbe6418815f3b98af53808ae5a61f55a");
 ck("original accepted roots reused",A.sixth_acceptance.pin.git_blob==="5f57f758b7028f99024129692010fd78ea577659"&&A.carry_acceptance.pin.git_blob==="08ce7ac639858d510691723c25cc0278d5014a82");
 ck("all624 exact source master input",Object.keys(map).length===624&&Object.keys(master.verified_import_bindings).length===624&&master.reused_source_object_pairs===624);
 for(const [name,r]of Object.entries(map))ck("unchanged complete624 dictionary "+name,eq(r,master.verified_import_bindings[name]));
 ck("new Sixth absent from existing forest",!Object.hasOwn(map,M));
 ck("all104 accepted dependency dictionaries",Object.keys(req).length===104);
 for(const [name,r]of Object.entries(req))ck("accepted supplier closure "+name,eq(r,map[name])&&eq(r,dep.complete_required104_records[name])&&(r.imports||[]).filter(n=>n.startsWith("P196.")).every(n=>Object.hasOwn(req,n)));
 ck("no original input union",eq(outer.accepted_parent,master.native_input_contract)&&eq(proof.native_input,master.native_input_contract));
 ck("correct Carry624 ancestry",receipt.ancestry.serial_native_edges===2&&receipt.ancestry.maximum_effective_ancestry_depth===18&&!Object.hasOwn(receipt,"chain_length"));
 ck("single already passed Sixth target",master.status==="passed"&&target.status==="passed"&&target.module===M&&eq(target.endpoints,[E]));
 ck("accepted source and opaque object only",A.sixth_source.pin.git_blob==="b304c3c54993e8542698863a5a7d742bd8d02435"&&target.source_sha256===A.sixth_source.pin.sha256&&target.object_sha256==="e7783e2a68e904ae854f4bf1c7c238502b08e65cf45651d818ff971378d57939");
 for(const stage of ["build","replay","endpoint_audit"])ck("prior accepted target "+stage,target[stage].exit_code===0&&target[stage].status==="passed"&&!target[stage].wall_timeout);
 ck("planned successor scope exact",result.transport_artifact.baseline_pair_count===624&&result.transport_artifact.accepted_pair_count===625&&eq(result.transport_artifact.accepted_target_order,[M])&&result.transport_artifact.master_status==="passed");
 ck("planned target proof receipt binding",result.transport_artifact.accepted_targets[M].receipt_sha256===A.sixth_target_receipt.pin.sha256&&result.transport_artifact.accepted_targets[M].source_sha256===target.source_sha256&&result.transport_artifact.accepted_targets[M].object_sha256===target.object_sha256);
 ck("same current helper in both actual source plans",plan.intake_sha256===A.carry_restore.pin.sha256&&proof.intake_sha256===A.carry_restore.pin.sha256&&A.carry_restore.pin.git_blob==="c6b42d5dfd25c7e5918db7cbe5920ff422b264eb");
 ck("transport helper exact c6b42 contract",A.carry_transport.pin.git_blob==="7616c6ee75a99366641e653bddb7cc6bd848b454"&&A.carry_transport.text.includes(A.carry_restore.pin.sha256));
 ck("mandatory historical helper retained",A.historical_helper.pin.git_blob==="c45838dcea434ff52728e78acfd5a5039999550d");
 ck("current result controls preserve source validator",result.intake_sha256===A.carry_restore.pin.sha256&&outer.result_intake.controller_sha256===A.carry_restore.pin.sha256&&outer.result_intake.plan.sha256===A.current_result_plan.pin.sha256);
 const defs=D(A.current_wrapper.text,G),df=n=>defs.find(x=>x.name===n).definition;
 const requirements=[
 ['actual_intake','all(modules[name] == item for name, item in old_modules.items())'],
 ['actual_intake','set(modules) == set(old_modules) | names and not set(old_modules) & names'],
 ['actual_intake','rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0'],
 ['actual_intake','ancestry["serial_native_edges"] == 3 and ancestry["maximum_effective_ancestry_depth"] == 19'],
 ['actual_intake','ancestry["forest"] == parent_receipt["ancestry"]["forest"]'],
 ['actual_intake','ancestry["root_input"] == parent_receipt["ancestry"]["root_input"]'],
 ['actual_intake','len(core["endpoints"]) == 1'],
 ['actual_intake','core["provenance"]["target_receipt_sha256"] == accepted["receipt_sha256"]'],
 ['result_contract','expected["native_run_id"] == "e8-native-fixed-carry624-sixth03-52173257909"'],
 ['result_contract','expected["parent_master_status"] == "passed"'],
 ['intake','"--parent-intake", str(c["root"] / "accepted624/intake")'],
 ['intake','need(not os.path.lexists(out), "Preserve previous intake attempt")'],
 ['restore','need(not os.path.lexists(delta), "Preserve previous Carry624 reconstruction")'],
 ['original_recovered','actual = helper.recovered(accepted, old_plan, utility)'],
 ['original_recovered','actual["forest_ancestry"]["serial_native_edges"] == 2'],
 ['original_recovered','actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 18']
 ];
 for(const [name,text]of requirements)ck("actual executable contract "+name+"/"+text,df(name).includes(text));
 ck("current wrapper complete API regenerated",eq(defs,api.complete_wrapper_declarations));
 ck("all31 signatures retained",defs.length===31&&api.wrapper_comparison.every(x=>x.header_identical)&&api.wrapper_comparison.filter(x=>x.body_identical).length===22);
 ck("unchanged resource caps",outer.limits.address_space_bytes===8589934592&&outer.limits.cpu_affinity_count===1&&outer.limits.cpu_seconds===1200&&outer.limits.wall_seconds===1260&&outer.limits.intake_wall_seconds===3600);
 const wf=A.current_workflow.text;
 ck("workflow binds current source identity",wf.includes(A.current_outer.pin.sha256)&&outer.runner.sha256===A.current_wrapper.pin.sha256&&outer.runner.bytes===A.current_wrapper.pin.bytes&&wf.includes("assert hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']")&&df("common").includes('need(pinned(controls, p["runner"]) == Path(__file__).resolve()'));
 ck("new wrapper and branch executable",wf.includes("research/e8-sixth-after-carry624-intake01")&&wf.includes("original_sixth_native_retried=False"));
 ck("no new proof consumer in this intake",!A.current_wrapper.text.includes("EightBulkPhaseNineSeventhProfile")&&!wf.includes("EightBulkPhaseNineSeventhProfile"));
 ck("runtime exact unique leaves",B.runtime.paths.length===131&&new Set(B.runtime.paths).size===131&&B.runtime.bindings.length===131);
 const bindings=new Map(B.runtime.bindings.map(x=>[x.path,x]));
 for(const a of B.aliases)ck("exact current runtime alias "+a.path,eq(bindings.get(a.path).pin,a.pin)&&G.textPin(a.text).git_blob===a.pin.git_blob);
 for(const path of B.runtime.generated_not_sparse_selected)ck("generated output not pre-existing input "+path,!B.runtime.paths.includes(path));
 ck("all future625 values null",Object.values(obj("scope").actual625).every(x=>x===null)&&Object.values(dep.actual625).every(x=>x===null)&&Object.values(contract.actual625).every(x=>x===null));
 ck("declared expected record is not actual output",dep.expected_added_record.status==="REQUIRED_RESULT_OF_UNCHANGED_INTAKE_NOT_AN_ACTUAL_EMITTED_MAP");
 ck("original archives already consumed",obj("sixth_original_binding").originals_and_own_log==="CONSUMED_FOREVER");
 ck("no proof actions in review",contract.authority.proof_replay===0&&contract.authority.new_original_requests===0&&contract.authority.ref_mutations===0);
 return{schema:"p196.e8.sixth-carry624.root-independent-checks.v1",status:"PASS",checks,count:checks.length,failures:checks.filter(x=>!x.pass),new_Lean_proofs:0,actual625:null};
}
