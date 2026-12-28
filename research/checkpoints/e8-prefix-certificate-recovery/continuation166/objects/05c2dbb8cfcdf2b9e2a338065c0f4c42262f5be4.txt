function verifyFifthRecordRepair(input, pins, pin, canon, extract) {
 const checks=[],eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),parse=k=>JSON.parse(input[k]),check=(id,ok,detail)=>checks.push({check:id,result:ok?"PASS":"FAIL",detail});
 for(const [k,t]of Object.entries(input))check("ordinary-input:"+k,eq(pin(t),pins[k]),pins[k]);
 const before=parse("profile_before"),after=parse("profile_after"),name=after.module,inv=parse("inverse"),api=parse("api");
 const fmap=parse("actual_fifth_map"),parent=parse("actual_parent_map"),carry=parse("original_carry_map"),master=parse("original_master"),native=parse("native_source_packet"),sourcePlan=parse("original_source_plan"),receipt=parse("actual_fifth_receipt"),req=parse("required104"),accepted=parse("accepted_fifth");
 const fixed="d788998ed6ac44d7ec5c3549ab48990e47ec417d",old="8a4befbde3cb808e83ac470d0ae6cdf4e139331d";
 const clone=x=>JSON.parse(JSON.stringify(x));const expected=clone(before);expected.fifth.expected_complete_record.provenance.native_source_binding.base_commit=fixed;
 check("profile-single-json-leaf",eq(expected,after),"Only expected_complete_record.provenance.native_source_binding.base_commit changes.");
 check("profile-byte-format",JSON.stringify(after,null,2)+"\n"===input.profile_after,"Exact baseline JSON serialization is retained.");
 check("historical-source-plan-base-preserved",sourcePlan.base_commit===old&&before.fifth.expected_complete_record.provenance.native_source_binding.base_commit===old,"Historical source plan stays unchanged.");
 check("actual-full-fifth-record",eq(after.fifth.expected_complete_record,fmap[name]),"Complete actual recovered record, including all provenance, must equal the corrected expectation.");
 check("baseline-record-rejection",!eq(before.fifth.expected_complete_record,fmap[name]),"The old full equality correctly rejected the mismatching expected record.");
 const sources=[["native-packet",native.base_commit],["master-context",master.native_context.source_bundle_base_commit],["recovered-receipt",receipt.native_source_verification.binding.base_commit],["unchanged-profile-context",before.fifth.original_native_context.source_bundle_base_commit],["original-validator",/^NATIVE_BASE_COMMIT = "([^"]+)"$/m.exec(input.original_validator)?.[1]]];
 for(const [label,value]of sources)check("native-base-authority:"+label,value===fixed,{value});
 check("bundle-prerequisite",eq(native.bundle.prerequisites,[fixed]),"The original bundle prerequisite equals the native base.");
 check("source-plan-is-distinct-authority",sourcePlan.base_commit!==native.base_commit,"Source-plan history is not relabelled as a native bundle base.");
 const pairs={profile:["profile_before","profile_after"],adapter:["adapter_before","adapter_after"],append_plan:["append_plan_before","append_plan_after"],output_packer:["output_packer_before","output_packer_after"]};
 check("inverse-four-groups",eq(inv.groups.map(x=>x.key),Object.keys(pairs)),"Profile, adapter, append plan, output packer only.");
 for(const group of inv.groups){const [bk,ak]=pairs[group.key],b=input[bk],a=input[ak];check("inverse-pins:"+group.key,eq(pin(b),group.before)&&eq(pin(a),group.after),"Exact full before/after bytes.");
 let forward=b,reverse=a;for(const s of [...group.spans].sort((x,y)=>y.before_start_utf16-x.before_start_utf16)){check("inverse-before-span:"+group.key+":"+s.before_start_utf16,b.slice(s.before_start_utf16,s.before_end_utf16)===s.before,"Pinned UTF-16 selected span.");forward=forward.slice(0,s.before_start_utf16)+s.after+forward.slice(s.before_end_utf16);}
 for(const s of [...group.spans].sort((x,y)=>y.after_start_utf16-x.after_start_utf16)){check("inverse-after-span:"+group.key+":"+s.after_start_utf16,a.slice(s.after_start_utf16,s.after_end_utf16)===s.after,"Pinned UTF-16 selected span.");reverse=reverse.slice(0,s.after_start_utf16)+s.before+reverse.slice(s.after_end_utf16);}
 check("complete-forward-and-inverse:"+group.key,forward===a&&reverse===b,"Complete bodies restored byte for byte; no unchecked projection.");
 check("fixed-byte-count:"+group.key,group.before.bytes===group.after.bytes,{before:group.before.bytes,after:group.after.bytes});
 }
 for(const key of ["adapter","output_packer"]){const b=extract(input[key+"_before"],pin),a=extract(input[key+"_after"],pin),decl=api.sources.find(x=>x.role===key);
 check("complete-api-reconstruction:"+key,eq(decl.functions,b.map((x,i)=>({qualified_name:x.qualified_name,status:"COMPLETE_HEADER_AND_BODY_IDENTICAL",before:x,after:a[i]}))),"Every full header/body and exact offset is reproduced.");
 check("definition-count:"+key,b.length===(key==="adapter"?39:17)&&a.length===b.length,"37 adapter top-level + 2 nested; 17 packer top-level.");
 for(let i=0;i<b.length;i++)check("unchanged-function:"+key+":"+b[i].qualified_name,b[i].header===a[i].header&&b[i].body===a[i].body&&b[i].start_utf16===a[i].start_utf16&&b[i].end_utf16===a[i].end_utf16,"Complete signature/body unchanged.");
 for(const x of a)check("header-boundary:"+key+":"+x.qualified_name,input[key+"_after"].slice(x.header_start_utf16,x.header_end_utf16)===x.header&&!x.header.endsWith("\n"),"Header offsets exclude any following LF or body.");
 }
 const currentAdapter=input.adapter_after,functions=extract(currentAdapter,pin);
 const validation=functions.find(x=>x.name==="validate_inputs").body;
 const snippets=[
 'parent = prior.recovered(roots["parent"], parent_plan, util, depth + 1)',
 'fifth = prior.recovered(roots["fifth"], fifth_plan, util, depth + 1)',
 'need(fifth["modules"][name] == profile["fifth"]["expected_complete_record"],',
 'need(parent_map[old_name] == record and fifth["modules"][old_name] == record,',
 'master["verified_import_bindings"] == carry',
 'need(len(modules) == 626 and all(modules[n] == record for n, record in parent_map.items()),',
 'subtree_snapshot(snapshots["parent"], "parent_intake") ==',
 'need(required["records"][dep] == carry[dep] == parent_map[dep],'
 ];
 for(const s of snippets)check("unchanged-required-validation:"+s,validation.includes(s),"Full original and parent guards remain selected.");
 const oldPlan=parse("append_plan_before"),newPlan=parse("append_plan_after"),planExpected=clone(oldPlan);planExpected.composition_profile.sha256=pin(input.profile_after).sha256;planExpected.intake_sha256=pin(input.adapter_after).sha256;
 check("append-plan-exact-digest-only",eq(planExpected,newPlan),"Two digest leaves only.");
 check("profile-fixed-byte-binding",newPlan.composition_profile.bytes===pin(input.profile_after).bytes,"Profile dimensions remain exact.");
 check("adapter-global-profile-count",(currentAdapter.match(new RegExp(pin(input.profile_after).sha256,"g"))||[]).length===2,"Both PROFILE_BINDING and PLAN_FIXED bind the current profile.");
 check("packer-intake-guard",input.output_packer_after.includes('INTAKE_SHA = "'+pin(input.adapter_after).sha256+'"'),"The packer guard binds only the corrected exact adapter.");
 for(const k of ["parent","original_native_input","runtime","limits","storage","parent_ancestry","derived_required_order","compatibility","helpers","composition","references"])check("unchanged-profile-contract:"+k,eq(before[k],after[k]),"Historical inputs, preservation, ancestry and ceilings unchanged.");
 check("carry624-size",Object.keys(carry).length===624,"Exact original native Carry input.");
 check("parent625-size",Object.keys(parent).length===625,"Existing admitted Sixth parent.");
 check("validation625-size",Object.keys(fmap).length===625,"Separate original Fifth validation branch.");
 check("only-sixth-extends-parent",eq(Object.keys(parent).filter(n=>!(n in carry)),[after.sixth_module]),"Parent has Carry624 plus accepted Sixth only.");
 check("only-fifth-extends-original-validation",eq(Object.keys(fmap).filter(n=>!(n in carry)),[name]),"Fifth native validation has Carry624 plus Fifth only.");
 check("fifth-absent-from-current-parent",!(name in parent),"No pre-existing Fifth record may be overwritten.");
 check("original-master-map-size",Object.keys(master.verified_import_bindings).length===624,"Original compiler input stays exactly Carry624.");
 for(const n of Object.keys(carry).sort())check("complete-original-record:"+n,eq(carry[n],parent[n])&&eq(carry[n],fmap[n])&&eq(carry[n],master.verified_import_bindings[n]),"All source/object/import/provenance fields agree in all four recorded contexts.");
 const done=new Set(),active=new Set(),order=[];function visit(n){if(!n.startsWith("P196.")||done.has(n))return;if(!carry[n]||active.has(n))throw Error("invalid dependency "+n);active.add(n);for(const k of carry[n].imports)visit(k);active.delete(n);done.add(n);order.push(n);}for(const n of fmap[name].imports)visit(n);
 check("required104-derived-order",eq(order,after.derived_required_order)&&order.length===104,"Reproduces the unchanged dependency_order algorithm on recorded import data.");
 check("required104-exact-membership",req.count===104&&eq([...order].sort(),Object.keys(req.records).sort())&&eq([...order].sort(),[...req.per_target[name]].sort()),"No added pending provider or map union.");
 for(const n of order)check("required104-full-record:"+n,eq(req.records[n],carry[n]),"Complete accepted supplier record is unchanged.");
 const c={pairs:624,source_plan_sha256:pins.original_carry_plan.sha256,intake_receipt_sha256:pins.original_carry_receipt.sha256,modules_sha256:pins.original_carry_map.sha256};
 check("native-input-contract",eq(c,master.native_input_contract)&&eq(c,sourcePlan.native_input),"Original Fifth proof context remains Carry624.");
 check("native-context-complete",eq(master.native_context,after.fifth.original_native_context),"No reconstructed or relabelled native context.");
 check("passed-original-proof",master.status==="passed"&&master.proof_gate_status==="passed"&&parse("original_target").status==="passed","Reuses admitted original proof records, without new proof credit.");
 check("no-original-proof-repeat",master.existing_pairs_compilation===false&&master.existing_pairs_replay===false,"Existing native evidence records no accepted proof repetition.");
 check("source-object-input-preservation",master.source_and_object_inputs_unchanged===true&&receipt.all_original_bytes_unchanged===true,"Original preserved input evidence.");
 check("accepted-fifth-source-object",accepted.source.sha256===fmap[name].source_sha256&&accepted.object.sha256===fmap[name].object_sha256,"Exact independently admitted Fifth pair; binary object not fetched.");
 check("source-plan-native-packet-pins",eq(accepted.actual_source_plan,pins.original_source_plan)&&eq(accepted.actual_native_source_packet,pins.native_source_packet),"Root acceptance identifies these original authorities.");
 check("selected-public-types",eq(after.fifth.public_types,before.fifth.public_types)&&fmap[name].endpoints.length===2,"Both accepted public endpoints and types retained.");
 check("master-and-original-plan-pins",eq(after.fifth.master,pins.original_master)&&eq(after.fifth.source_plan,pins.original_source_plan)&&eq(after.fifth.target_receipt,pins.original_target),"Complete original carrier identities retained.");
 const pp=parse("actual_parent_plan");
 check("runtime-and-limit-equality",eq(newPlan.runtime,sourcePlan.runtime)&&eq(newPlan.runtime,pp.runtime)&&eq(newPlan.limits,sourcePlan.limits)&&eq(newPlan.limits,pp.limits),"Unchanged runtime/compiler/checker and exact original ceilings.");
 check("runtime-compiler-checker",master.compiler_sha256===newPlan.runtime.compiler_sha256&&master.checker_sha256===newPlan.runtime.checker_sha256,"Original compiler/checker metadata binds exact plan.");
 check("parent-ancestry",eq(parse("actual_parent_receipt").ancestry,after.parent_ancestry),"Current admitted parent ancestry exact.");
 check("original-fifth-ancestry",receipt.ancestry.maximum_effective_ancestry_depth===19,"Unchanged depth guard.");
 const fd=parse("failed_receipt"),cmd=parse("command");
 check("observed-record-error",fd.status==="failed"&&fd.error==="ValueError('Original Fifth source/object/provenance record changed')"&&cmd.exit_code===1,"Recorded exact failure; no inferred CPU timeout.");
 check("observed-no-proof-actions",fd.compilers_invoked===0&&fd.checkers_invoked===0&&fd.graph_queries_invoked===0,"Metadata-only failure.");
 check("unselected-downstream-runtime",api.unresolved_runtime.wrapper===null&&api.unresolved_runtime.workflow===null&&api.unresolved_runtime.actual626_admission===null,"No retry, successor map, or admission is fabricated.");
 const failed=checks.filter(x=>x.result!=="PASS");return {schema:"p196.e8.fifth-after-sixth625-record-binding-repair02.static-checks.v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,actual626:null,actions:{compiler:0,checker:0,workflow:0,original_requests:0,ownlog_requests:0,opaque_body_reads:0,LOCAL_remote_GET:0,ref_mutations:0}};
}
