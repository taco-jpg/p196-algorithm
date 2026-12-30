function prepare(input,H){
 const {source,audit,api,closure,parent_source,leaf_source,old_closure}=input,checks=[];
 const test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const pin=(x,y)=>["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);
 test("entire_source_and_audit_pins",pin(H(source),api.source)&&pin(H(audit),api.audit));
 test("two_full_original_types",api.endpoints.length===2&&eq(api.endpoints.map(e=>H(e.raw_type).bytes),[153,218])&&api.endpoints.every(e=>pin(H(e.raw_type),e.raw_type_pin)&&source.includes(e.declaration+" := by")&&audit.includes("example"+e.raw_type+" := by\n  exact "+e.local_name+" "+e.arguments.join(" "))));
 test("thirteen_original_caller_inputs",api.endpoints.reduce((n,e)=>n+e.arguments.length,0)===13);
 const body=api.retained_parent.text.split(" : Prop :=\n")[1],added=api.definition.text.split(" : Prop :=\n")[1];
 test("complete_1064_parent_retained_literal",H(api.retained_parent.text).bytes===1064&&pin(H(api.retained_parent.text),api.retained_parent.pin)&&parent_source.includes(api.retained_parent.text)&&added===body+"\n    ∧ (b=1 → c=1)");
 test("complete_1091_definition_and_both_equivalence_audits",H(api.definition.text).bytes===1091&&pin(H(api.definition.text),api.definition.pin)&&source.includes(api.definition.text)&&audit.includes(body+" := Iff.rfl")&&audit.includes(added+" := Iff.rfl"));
 test("both_supplier_types_whole",parent_source.includes(api.used_pending_interfaces[0].declaration+" := by")&&leaf_source.includes(api.used_pending_interfaces[1].declaration+" := by"));
 test("same_e_K_and_all_physical_bits",source.includes("fourthForced,firstForced⟩")&&source.includes("fourthForced,firstForced,fifthForced⟩")&&source.includes("(k-1) K e (by omega) earlier forbidden")&&!source.includes("previous_columns"));
 test("old_constraints_only_select_s0_a0",source.includes("have forced := firstForced aOne")&&source.includes("have forced := fourthForced sOne")&&source.includes("simpa only [sZero,aZero,bOne,cZero] using sourceWord"));
 test("no_proof_escape",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(source+"\n"+audit));
 test("accepted_rows_and_original_pending_rows_literal",eq(closure.providers,old_closure.providers)&&eq(closure.pending_providers.slice(0,5),old_closure.pending_providers));
 const modules=new Map([...closure.providers,...closure.pending_providers].map(r=>[r.module,r])),seen=new Set(),active=new Set(),faults=[];
 function visit(m){if(["Std","Init","Lean"].includes(m))return;if(active.has(m)){faults.push("cycle:"+m);return;}if(seen.has(m))return;const r=modules.get(m);if(!r){faults.push("missing:"+m);return;}active.add(m);r.imports.forEach(visit);active.delete(m);seen.add(m);}
 closure.direct_imports.forEach(visit);
 test("107_accepted_seven_pending_114_reachable",closure.providers.length===107&&closure.pending_providers.length===7&&seen.size===114&&!faults.length,{reachable:seen.size,faults});
 const cells=[];
 for(let s=0;s<2;s++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let n=0;n<2;n++){
  const old=(s!==1||b<=c)&&(s!==1||c!==0||n===0)&&(s!==1||b===0)&&(a!==1||b===0);
  const next=old&&(b!==1||c===1);cells.push({s,a,b,c,n,old,next,removed:old&&!next});
 }
 test("only_s0_a0_b1_c0_removed_both_n",eq(cells.filter(x=>x.removed).map(({s,a,b,c,n})=>[s,a,b,c,n]),[[0,0,1,0,0],[0,0,1,0,1]])&&cells.filter(x=>x.next).length===16);
 test("both_n_retained_in_open_fifth14_arm",cells.filter(x=>x.s===0&&x.a===0&&x.b===1&&x.c===1).every(x=>x.next));
 test("native_pending",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_invocations===0);
 const failed=checks.filter(x=>!x.pass);return{schema:"P196_ROOT95_M1_FIFTH_BIT_AUTHOR_PREPARATION_V1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.length-failed.length,failed:failed.length,checks,logical_bit_cells:cells,qualifications:["Author source/API preparation only; no Lean or independent acceptance.","Logical bit cells are not actual-orbit occurrence claims.","No predecessor or physical carry is reselected; the fifth14 branch retains both n."],native_invocations:0,accepted_provider_replays:0,p196_resolved:false};
}
if(typeof module!=="undefined")module.exports={prepare};
