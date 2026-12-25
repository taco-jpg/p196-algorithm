function deriveBindingMetadata(args, H, byteLength) {
  const checks = [];
  const ok = (v, label) => { if (!v) throw Error(label); checks.push(label); };
  const clone = v => JSON.parse(JSON.stringify(v));
  function json(v, sort, depth=0, compact=false) {
    if (v === null || typeof v === "boolean" || typeof v === "string") return JSON.stringify(v);
    if (typeof v === "number") { ok(Number.isSafeInteger(v), "integer metadata value"); return String(v); }
    const arr = Array.isArray(v), keys = arr ? v.map((_,i)=>i) : Object.keys(v);
    if (!arr && sort) keys.sort();
    if (!keys.length) return arr ? "[]" : "{}";
    const values = keys.map(k => (arr ? "" : JSON.stringify(k)+(compact?":":": ")) + json(v[k],sort,depth+1,compact));
    if (compact) return (arr?"[":"{")+values.join(",")+(arr?"]":"}");
    const pad = " ".repeat(2*(depth+1)), close = " ".repeat(2*depth);
    return (arr?"[\n":"{\n")+pad+values.join(",\n"+pad)+"\n"+close+(arr?"]":"}");
  }
  const canonical = v => json(v,true,0,true);
  const serialize = (v,sort=true) => json(v,sort)+"\n";
  const desc = (path,text) => ({path,bytes:byteLength(text),sha256:H(text)});
  const one = (source,before,after,label) => {
    const count = source.split(before).length-1;
    ok(count===1,"one source occurrence "+label);
    const result=source.replace(before,after);
    ok(result.split(after).length-1===1,"one inverse occurrence "+label);
    ok(result.replace(after,before)===source,"exact source inverse "+label);
    return {result,edit:{label,before,after,occurrences:1}};
  };
  const I=args.inputs;
  const plan=JSON.parse(I["assembly_plan.unbound.json"].text);
  const originalPlan=clone(plan);
  const availableSpecs=JSON.parse(I["available_proof_specifications.unbound.json"].text);
  const manifest=JSON.parse(I["available_evidence_manifest.unbound.json"].text);
  const known=JSON.parse(I["known_input_inventory.json"].text);
  const contract=JSON.parse(I["integration_review_contract.unbound.json"].text);
  const spec=clone(args.jointSpec);
  const acceptance=JSON.parse(args.acceptance.text),integration=JSON.parse(args.integration.text);
  ok(spec.acceptance_state==="FULL_PASS_EXISTING_EVIDENCE","actual independent Joint acceptance present");
  ok(canonical(Object.keys(spec).sort())===canonical(Object.keys(availableSpecs[4]).sort()),"exact Joint specification keys");
  for(const [k,v] of Object.entries(availableSpecs[4]))
    if(v!==null&&k!=="acceptance_state")ok(canonical(spec[k])===canonical(v),"fixed Joint field "+k);
  for(const k of ["primary_sha256","source_sha256","object_sha256","official_receipt_sha256","invocation_receipt_sha256"])
    ok(acceptance[k]===spec[k],"actual acceptance selector "+k);
  ok(acceptance.status==="PASS_PROFILE_STRENGTHENED_WITNESS_ORIGINAL_VERIFICATION_ACCEPTANCE","actual Root acceptance status");
  const wanted=clone(contract.required_when_actual);wanted.primary_sha256.joint_witness=spec.primary_sha256;
  ok(canonical(integration)===canonical(wanted),"exact actual integration contract");
  ok(canonical(manifest.specs)===canonical(availableSpecs),"available specification bytes correspond");
  const specs=clone(availableSpecs.slice(0,4)).concat([spec]);
  const files=clone(args.jointFiles);
  ok(canonical(Object.keys(files).sort())===canonical(Object.keys(manifest.proofs.joint_witness).sort()),"exact sixteen Joint role names");
  for(const [role,old]of Object.entries(manifest.proofs.joint_witness)){
    const row=files[role];
    ok(canonical(Object.keys(row).sort())===canonical(["path","bytes","sha256","transport"].sort()),"exact Joint descriptor "+role);
    for(const [k,v]of Object.entries(old))if(v!==null)ok(row[k]===v,"unchanged Joint evidence field "+role+"/"+k);
    ok(row.transport.kind==="raw"&&row.transport.carrier.sha256===row.sha256&&row.transport.carrier.bytes===row.bytes,"original raw carrier "+role);
    manifest.proofs.joint_witness[role]={path:row.path,bytes:row.bytes,sha256:row.sha256};
  }
  const carrierRow=(path,input)=>({
    path,bytes:input.bytes,sha256:input.sha256,
    transport:{kind:"raw",carrier:{path:"carriers/"+input.git_blob,git_blob:input.git_blob,bytes:input.bytes,sha256:input.sha256}}
  });
  const integrationRow=carrierRow(manifest.integration_review.path,args.integration);
  manifest.integration_review={path:integrationRow.path,bytes:integrationRow.bytes,sha256:integrationRow.sha256};
  manifest.status="BOUND_ACTUAL_FULL_EVIDENCE";manifest.specs=specs;
  const payloads=known.evidence.map(r=>({path:r.path,bytes:r.bytes,sha256:r.sha256}));
  payloads.push(...Object.values(manifest.proofs.joint_witness),manifest.integration_review);
  ok(payloads.length===105&&new Set(payloads.map(x=>x.path)).size===105,"complete unique105 runtime roles");
  manifest.payloads=payloads.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  const manifestText=serialize(manifest);
  let guard=args.guard.text;
  const guardEdits=[];
  const values={
    FROZEN_MANIFEST_SHA256:H(manifestText),FROZEN_MANIFEST_BYTES:byteLength(manifestText),
    SHARED_CONTROL_RESULT_SHA:manifest.controls.projections.files.receipt.sha256,
    SHARED_CONTROL_INVOCATION_SHA:manifest.controls.projections.files.invocation.sha256,
    SHARED_CONTROL_ACTUAL_REVIEW_SHA:manifest.controls.projections.files.actual_review.sha256,
    INTEGRATION_REVIEW_SHA:manifest.integration_review.sha256
  };
  for(const [name,value]of Object.entries(values)){
    const z=one(guard,name+" = None\n",name+" = "+(typeof value==="number"?String(value):JSON.stringify(value))+"\n","guard/"+name);
    guard=z.result;guardEdits.push(z.edit);
  }
  const blocks=[...guard.matchAll(/SPECS = json\.loads\(r'''[\s\S]*?'''\)/g)];
  ok(blocks.length===1,"one guard specification block");
  const z=one(guard,blocks[0][0],"SPECS = json.loads(r'''"+json(specs,false)+"''')","guard/SPECS");
  guard=z.result;guardEdits.push(z.edit);
  let inverse=guard;for(const e of [...guardEdits].reverse())inverse=inverse.replace(e.after,e.before);
  ok(inverse===args.guard.text,"seven guard edits exact full inverse");
  const paths={
    guard:"dfa196_search/profile_strengthened_gate.py",
    manifest:"dfa196_search/profile_strengthened_proof/frozen_evidence_manifest.json",
    binding:"dfa196_search/direct36_strengthened_profile_binding.json",
    driver:"dfa196_search/run_actual196_direct36_strengthened_profile.py",
    pin:"strengthened_binding/runtime_pin.json"
  };
  const pin={
    schema:"p196-profile-strengthened-proof-pin-v1",status:"FULL_KERNEL_PASS",project:"ProfileStrengthenedWitness",
    module_count:5,endpoint_count:29,states:36,
    order:"cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection",
    runtime_accepted:true,guard:desc(paths.guard,guard),evidence_manifest:desc(paths.manifest,manifestText)
  };
  const binding=JSON.parse(args.binding.text),originalBinding=clone(binding),remainder=clone(binding);
  delete remainder.profile_strengthened_gate;
  ok(H(canonical(remainder))==="1834fd90fa4d391bd9ba3a83db6a3734dff305bf8ddaac991d1d6671e04f3d44","unchanged binding canonical remainder");
  binding.profile_strengthened_gate=pin;
  const recoveredBinding=clone(binding);recoveredBinding.profile_strengthened_gate=originalBinding.profile_strengthened_gate;
  ok(canonical(recoveredBinding)===canonical(originalBinding),"binding only new proof pin");
  const bindingText=serialize(binding),enable=JSON.parse(I["references/constructor_enablement.json"].text);
  let driver=args.driver.text;const driverEdits=[];
  ok(enable.allowed_driver_edits.length===3,"three fixed driver substitutions");
  for(const row of enable.allowed_driver_edits){
    ok(row.occurrences===1,"single driver occurrence contract");
    const after=(row.after??row.after_template).replace("__BOUND_GUARD_SHA256__",H(guard)).replace("__BOUND_BINDING_SHA256__",H(bindingText));
    const z=one(driver,row.before,after,"constructor");driver=z.result;driverEdits.push(z.edit);
  }
  inverse=driver;for(const e of [...driverEdits].reverse())inverse=inverse.replace(e.after,e.before);
  ok(inverse===args.driver.text,"exact complete driver inverse");
  const texts={runtime_manifest:manifestText,guard,binding:bindingText,driver,pin:serialize(pin)};
  const generated={
    runtime_manifest:desc(paths.manifest,texts.runtime_manifest),
    guard:desc(paths.guard,texts.guard),binding:desc(paths.binding,texts.binding),
    driver:desc(paths.driver,texts.driver),pin:desc(paths.pin,texts.pin)
  };
  plan.status="BOUND_GENUINE_JOINT_AND_INTEGRATION_READY_FOR_METADATA_COPY";
  plan.output_root="/tmp/p196_strengthened_runtime_assembly_joint_51787225792_first_0001";
  plan.joint_spec=spec;plan.joint_files=files;
  plan.joint_acceptance_review={
    file:carrierRow("acceptance/joint_independent_review.json",args.acceptance),
    selectors:Object.fromEntries(["status","primary_sha256","source_sha256","object_sha256","official_receipt_sha256","invocation_receipt_sha256"].map(k=>[k,[k]])),
    status:acceptance.status
  };
  plan.integration_review=integrationRow;plan.expected_generated=generated;
  const allowed=["status","output_root","joint_spec","joint_files","joint_acceptance_review","integration_review","expected_generated"];
  const recoveredPlan=clone(plan);for(const k of allowed)recoveredPlan[k]=originalPlan[k];
  ok(serialize(recoveredPlan,false)===I["assembly_plan.unbound.json"].text,"exact original plan recovered by seven allowed fields");
  const planText=serialize(plan,false),planHash=H(planText);
  const runnerChange=one(I["assemble_runtime_gate.py.template"].text,"FINAL_PLAN_SHA256 = None\n","FINAL_PLAN_SHA256 = '"+planHash+"'\n","runner/final-plan");
  const carriers=new Map();
  const roles=[...known.core_sources,...known.evidence,...Object.values(files),integrationRow,plan.joint_acceptance_review.file];
  for(const r of roles){
    const c=r.transport.carrier,old=carriers.get(c.path);
    ok(!old||canonical(old)===canonical(c),"consistent original carrier "+c.path);
    carriers.set(c.path,clone(c));
  }
  const carrierInventory=[...carriers.values()].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  const changedFields=Object.keys(plan).filter(k=>canonical(plan[k])!==canonical(originalPlan[k]));
  ok(canonical(changedFields.sort())===canonical([...allowed].sort()),"only seven allowed plan fields changed");
  ok(plan.actual_copy===null&&plan.native_enablement_context===null&&plan.native_query===null,"actual execution fields remain null");
  return {
    plan,planText,runnerText:runnerChange.result,texts,manifest,pin,generated,carrierInventory,
    derivation:{
      schema:"p196-strengthened-runtime-actual-binding-delta-v1",status:"SOURCE_BOUND_ACTUAL_COPY_NOT_EXECUTED",
      plan_fields:allowed,plan_original_sha256:H(I["assembly_plan.unbound.json"].text),
      plan_sha256:planHash,runner:runnerChange.edit,
      runner_template_sha256:H(I["assemble_runtime_gate.py.template"].text),runner_sha256:H(runnerChange.result),
      guard:guardEdits,driver:driverEdits,binding_only_new_pin:true,
      binding_remainder_sha256:H(canonical(remainder)),all_inverses_exact:true,
      target_calls:0,actual_copy_calls:0
    },
    validation:{status:"PASS_BOUND_METADATA_AND_SOURCE_DERIVATION",checks:checks.length,check_results:checks.map(name=>({name,pass:true})),actual_copy_calls:0,target_calls:0}
  };
}
