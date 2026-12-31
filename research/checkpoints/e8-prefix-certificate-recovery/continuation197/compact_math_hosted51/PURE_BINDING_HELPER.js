(function makeNative51Binder(pin) {
"use strict";
const E={"control":{"git_blob":"444f320fee95c52a2e11bcfdbefafc55ba98c280","bytes":197449,"sha256":"de2475b3bd8fec460d631f359a0e4853226f525ede2ac8f9b8d5ee992d041b57"},"gate":{"git_blob":"fd36642cda51a157336dd3963b6d56d55f749228","bytes":7251,"sha256":"52796c1fbf450d30402fe22dd3e887dd6b73b6da8ab95fcee9b60c59a40fc412"},"run_id":52948857875,"provider_count":179,"archive_count":33,"original_seconds":19800,"unmeasured_seconds":1281};
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const clone=x=>JSON.parse(JSON.stringify(x));
const need=(ok,m)=>{if(!ok)throw Error(m);};
const isSha=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
const isPin=x=>x&&isSha(x.git_blob)&&Number.isSafeInteger(x.bytes)&&x.bytes>=0&&typeof x.sha256==="string"&&/^[0-9a-f]{64}$/.test(x.sha256);
const json=x=>JSON.stringify(x,null,2)+"\n";
function exactText(text,want,label) {
 need(typeof text==="string"&&same(pin(text),want),label+" exact whole text");
 return text;
}
function replaceOne(text,before,after) {
 need(text.split(before).length-1===1,"Unique held gate budget");
 return text.replace(before,after);
}
function bindPreparation(input) {
 need(input&&typeof pin==="function","Pure pin function and source inputs required");
 const held=JSON.parse(exactText(input.heldControlText,E.control,"Held control"));
 const gate=exactText(input.heldGateText,E.gate,"Held gate");
 need(held.preparation_parent===null&&held.original_budget===null&&held.intervening_factor32_solver===null,"Held facts must remain null");
 need(held.providers.length===E.provider_count&&held.archives.length===E.archive_count,"Accepted pool");
 need(new Set(held.providers.map(x=>x.module)).size===E.provider_count,"Unique accepted modules");
 need(held.provider_compile_calls===0&&held.provider_replay_calls===0,"Copy-only providers");
 need(held.cases.length===3&&held.cases.every(x=>!held.providers.some(p=>p.module===x.module)),"Three new cases");
 need(held.independent_cases.every(x=>x.imports_other_queued_modules.length===0),"Independent case queue");
 need(typeof input.postSolverBudgetText==="string"&&typeof input.postSolverLifecycleText==="string","Actual original receipts required");
 const budget=JSON.parse(input.postSolverBudgetText),lifecycle=JSON.parse(input.postSolverLifecycleText),facts=clone(input.facts);
 need(lifecycle&&typeof lifecycle==="object"&&!Array.isArray(lifecycle),"Original lifecycle JSON");
 need(facts&&isSha(facts.preparation_parent)&&isSha(facts.preparation_parent_tree),"Actual postsolver parent");
 need(facts.solver_run_id===E.run_id&&isSha(facts.solver_head),"Original Factor32 identity");
 need(facts.run_status==="completed"&&facts.all_jobs_completed===true&&facts.cleanup_conclusion==="success"&&facts.owned_ref_absent===true,"Full original lifecycle and exact-ref cleanup");
 need(facts.original_budget_reconciled===true&&facts.active_reservation_count===0&&facts.native51_previously_entered===false,"Root closed-ledger qualification");
 need(isPin(facts.lifecycle_pin)&&same(facts.lifecycle_pin,pin(input.postSolverLifecycleText)),"Exact original lifecycle source");
 need(isPin(facts.budget_pin)&&same(facts.budget_pin,pin(input.postSolverBudgetText)),"Exact postsolver ledger source");
 need(budget.original_seconds===E.original_seconds&&budget.reserved_unmeasured_seconds===E.unmeasured_seconds,"Original allowance and retained unmeasured reserve");
 need(Number.isSafeInteger(budget.next_debit_seconds)&&budget.next_debit_seconds>=0&&Number.isSafeInteger(budget.next_remaining_seconds)&&budget.next_remaining_seconds>=3780,"Original per-case three-stage threshold");
 need(budget.next_debit_seconds+budget.next_remaining_seconds===E.original_seconds,"Unchanged original allowance");
 need(Array.isArray(budget.active_original_reservations)&&budget.active_original_reservations.length===0,"No active original reservation");
 const selectedGate=replaceOne(gate,'prior["next_remaining_seconds"]==None','prior["next_remaining_seconds"]=='+String(budget.next_remaining_seconds));
 const gatePin=pin(selectedGate),factsText=json(facts),factsPin=pin(factsText);
 const control=clone(held);
 control.preparation_parent=facts.preparation_parent;
 control.original_budget=clone(budget);
 control.files["native_gate.py"]=gatePin;
 control.files["POSTSOLVER_BUDGET.json"]=facts.budget_pin;
 control.files["FACTOR32_ORIGINAL_LIFECYCLE.json"]=facts.lifecycle_pin;
 control.files["NATIVE51_POSTSOLVER_BINDING_FACTS.json"]=factsPin;
 control.intervening_factor32_solver={run_id:E.run_id,head:facts.solver_head,lifecycle:facts.lifecycle_pin,budget:facts.budget_pin,binding_facts:factsPin};
 control.binding_status="ROOT_BOUND_SOURCE_ONLY_NO_NATIVE_ENTRY";
 const controlText=json(control),controlPin=pin(controlText);
 const changes=[
  {path:["preparation_parent"],before:null,after:control.preparation_parent},
  {path:["original_budget"],before:null,after:control.original_budget},
  {path:["files","native_gate.py"],before:held.files["native_gate.py"],after:gatePin},
  ...["POSTSOLVER_BUDGET.json","FACTOR32_ORIGINAL_LIFECYCLE.json","NATIVE51_POSTSOLVER_BINDING_FACTS.json"].map(k=>({path:["files",k],before_exists:false,after:control.files[k]})),
  {path:["intervening_factor32_solver"],before:null,after:control.intervening_factor32_solver},
  {path:["binding_status"],before:held.binding_status,after:control.binding_status}
 ];
 const reversed=clone(control);
 for(const change of [...changes].reverse()){let o=reversed;for(const key of change.path.slice(0,-1))o=o[key];const last=change.path.at(-1);if(change.before_exists===false)delete o[last];else o[last]=clone(change.before);}
 need(json(reversed)===input.heldControlText,"Whole control inverse");
 need(replaceOne(selectedGate,'prior["next_remaining_seconds"]=='+String(budget.next_remaining_seconds),'prior["next_remaining_seconds"]==None')===gate,"Whole gate inverse");
 need(same(control.original_budget,budget)&&same(control.providers,held.providers)&&same(control.archives,held.archives)&&same(control.cases,held.cases),"No ledger arithmetic or source selection change");
 const review={
  schema:"root197-native51-final-binding-review-v1",
  status:"BOUND_SOURCE_ONLY_ROOT_OWNS_ENTRY",
  held_control:E.control,held_gate:E.gate,selected_control:controlPin,selected_gate:gatePin,
  preparation_parent:facts.preparation_parent,preparation_parent_tree:facts.preparation_parent_tree,
  original_lifecycle:facts.lifecycle_pin,original_budget:facts.budget_pin,
  solver_run_id:E.run_id,solver_head:facts.solver_head,changes,
  exact_gate_change:{before:'prior["next_remaining_seconds"]==None',after:'prior["next_remaining_seconds"]=='+String(budget.next_remaining_seconds)},
  control_whole_inverse:true,gate_whole_inverse:true,provider_count:E.provider_count,archive_count:E.archive_count,
  source_cases:control.cases,provider_compile_calls:0,provider_replay_calls:0,
  input_receipts_are_root_qualified:true,external_receipts_independently_fetched_by_helper:false,
  budget_debit_performed:false,workflow_or_ref_actions:0,native_calls:0
 };
 const reviewText=json(review);
 return {
  controlText,controlPin,gateText:selectedGate,gatePin,reviewText,reviewPin:pin(reviewText),
  files:[
   {name:"CONTROL.json",text:controlText,pin:controlPin},
   {name:"native_gate.py",text:selectedGate,pin:gatePin},
   {name:"POSTSOLVER_BUDGET.json",text:input.postSolverBudgetText,pin:facts.budget_pin},
   {name:"FACTOR32_ORIGINAL_LIFECYCLE.json",text:input.postSolverLifecycleText,pin:facts.lifecycle_pin},
   {name:"NATIVE51_POSTSOLVER_BINDING_FACTS.json",text:factsText,pin:factsPin}
  ],
  review_must_remain_outside_control_file_map:true,
  preparation_message:control.preparation_message,activation_message:control.activation_message,
  packet_path:control.packet_path,workflow_path:control.workflow_path,branch:control.branch,
  activation_template:{schema:"root197-native51-activation-v1",status:"HELD_NO_NATIVE_ENTRY",preparation_commit:null,control:controlPin,workflow:null,case_ids:control.cases.map(x=>x.id),branch:control.branch}
 };
}
return Object.freeze({expected:clone(E),bindPreparation});
})
