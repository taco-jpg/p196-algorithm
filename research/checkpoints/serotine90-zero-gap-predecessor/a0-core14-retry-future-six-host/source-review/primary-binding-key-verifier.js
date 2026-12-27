function verifyA0PrimaryBindingKeyCorrection(input,U) {
 const checks=[],expect=(name,ok,detail)=>{if(!ok)throw Error(name+": "+detail);checks.push({name,status:"PASS",detail});};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const eq=(a,b)=>U.equalLosslessValues(a,b);
 const D=input.inverse;
 expect("input",input.schema==="p196-a0-actual340-primary-binding-key-correction-input-v1"&&Object.values(input.operations).every(v=>v===0),"Source/data-only correction; no provider/native/ref or previous suite execution.");
 expect("prior-index",id(input.previous_index.raw).computed_git_blob==="6c9c58f0d3f72c80c2db8b12973a9382ef832486"&&eq(id(input.previous_index.raw),input.previous_index.record),"Complete frozen predecessor index remains explicit.");
 expect("four-pair-scope",D.full_pairs===4&&D.files.length===4&&D.stages===5&&D.positions===6,"Exactly four whole pairs, five positioned stages and six positions.");
 const P=JSON.parse(input.previous_index.raw);
 for(const [i,f]of D.files.entries()){
  expect("pair"+i+"-identity",eq(id(f.before.body),f.before.record)&&eq(id(f.after.body),f.after.record)&&P.publication.some(r=>r.path===f.path&&eq(r.record,f.before.record)),"Exact before/after source identities and publication predecessor.");
  let body=f.before.body;
  for(const s of f.stages){
   if(!eq(id(body),s.before)||s.offset_units!=="UTF16_CODE_UNITS")throw Error("stage before");
   const at=[];let p=0;while((p=body.indexOf(s.old,p))>=0){at.push(p);p+=s.old.length;}
   if(!eq(at,s.positions))throw Error("stage positions");
   for(const p of at.slice().reverse())body=body.slice(0,p)+s.new+body.slice(p+s.old.length);
   if(!eq(id(body),s.after))throw Error("stage after");
  }
  expect("pair"+i+"-forward",body===f.after.body,"Every literal replacement produces the selected complete body.");
  for(const s of f.stages.slice().reverse()){
   const at=s.positions.map((v,j)=>v+j*(s.new.length-s.old.length));
   for(const p of at.slice().reverse()){
    if(body.slice(p,p+s.new.length)!==s.new)throw Error("inverse span");
    body=body.slice(0,p)+s.old+body.slice(p+s.new.length);
   }
  }
  expect("pair"+i+"-inverse",body===f.before.body,"Exact complete frozen predecessor recovered.");
 }
 const file=n=>{const rows=D.files.filter(f=>f.path.endsWith(n));if(rows.length!==1)throw Error(n);return rows[0];};
 const h=file("/a0_retry_host.py"),s=file("/compact_companion.py"),w=file("/workflow.inactive.yml"),a=file("/run-activation.json");
 expect("literal-one-key",h.stages.length===1&&h.stages[0].old==='binding["A0_objects_installed_into_six"]'&&h.stages[0].new==='binding["A0_native_objects_installed_into_six"]'&&h.stages[0].positions.length===1,"Only the complete primary-binding dictionary lookup changes.");
 expect("exact-producer",id(input.producer.raw).computed_git_blob==="85f3c51ff5ee207818c04dbf5cb62d9afaa74800"&&eq(id(input.producer.raw),input.producer.record)&&id(input.producer_spec.raw).computed_git_blob==="25bfa42434c0dbbeaaca9eb0cc6a76445fd223d0","Actual340 producer bodies, rather than a guessed schema, determine the field.");
 const start=input.producer.raw.indexOf("\ndef collect(spec):");
 const finish=input.producer.raw.indexOf("\ndef ",start+1);
 const collect=input.producer.raw.slice(start,finish<0?undefined:finish);
 expect("actual-primary-constructor",start>=0&&collect.includes('"schema": "p196-original18-six-retry-future-a0-complete-custody-v1"')&&collect.includes('"A0_native_objects_installed_into_six": 0')&&!collect.includes('"A0_objects_installed_into_six":'),"The actual primary collector emits the native-qualified zero field.");
 const unchanged=['manifest["A0_objects_installed_into_six"]','result["A0_objects_installed_into_six"]','validation["A0_objects_installed_into_six"]'];
 expect("other-dictionaries-literal",unchanged.every(k=>h.before.body.split(k).length===2&&h.after.body.split(k).length===2)&&!h.after.body.includes('binding["A0_objects_installed_into_six"]'),"Manifest, host-result and validation names stay literal; only the wrong primary lookup disappears.");
 expect("spec-component-literal",eq(id(input.unchanged_spec.raw),input.unchanged_spec.record)&&input.unchanged_spec.record.computed_git_blob==="7c60319f73cd3ba9e51d1e5d734a7ecc8d805cdd"&&id(input.unchanged_component_index.raw).computed_git_blob==="e5059f7b70523a85d23d9532d0a2f3509509a577","Actual340 authority, repaired A0 component, prior costs, scope and every source/audit remain unchanged.");
 expect("selector-propagation",s.stages.length===1&&s.stages[0].old==="HOST = "+JSON.stringify(h.before.record)&&s.stages[0].new==="HOST = "+JSON.stringify(h.after.record),"Selector changes only the exact selected host record.");
 expect("workflow-propagation",w.stages.length===2&&w.stages[0].old===h.before.record.computed_git_blob&&w.stages[0].new===h.after.record.computed_git_blob&&w.stages[1].old===s.before.record.computed_git_blob&&w.stages[1].new===s.after.record.computed_git_blob&&w.stages[1].positions.length===2,"Only the host and two selector pin references change in the workflow.");
 const before=JSON.parse(a.before.body),after=JSON.parse(a.after.body);
 const fields=new Set(["controller_git_blob","selector_git_blob","workflow_git_blob"]);
 expect("inactive-propagation",Object.keys(before).length===Object.keys(after).length&&Object.keys(before).filter(k=>!fields.has(k)).every(k=>eq(before[k],after[k]))&&after.controller_git_blob===h.after.record.computed_git_blob&&after.selector_git_blob===s.after.record.computed_git_blob&&after.workflow_git_blob===w.after.record.computed_git_blob,"Only dependent inactive source identities propagate.");
 expect("current-still-unbound",after.state==="INACTIVE_SOURCE_ONLY"&&after.base_commit===null&&after.root_host_review===null&&after.fresh_carrier_clearance===null&&after.parent_artifact_id===17961220286,"Current execution remains inactive; no intake or activation is implied.");
 return {schema:"p196-a0-actual340-primary-binding-key-correction-checks-v1",status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks,selected:{host:h.after.record,spec:input.unchanged_spec.record,selector:s.after.record,workflow:w.after.record,activation:a.after.record},inverse:{pairs:4,stages:5,positions:6},old_suites_rerun:0,provider_requests:0,native_runs:0,ref_changes:0,python_ast_execution:0,qualification:"Repairs one concrete saved-producer dictionary mismatch. No original or synthetic runtime success is claimed."};
}
