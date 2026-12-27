function checkHead13FinalBinding(load,H){
const checks=[],check=(name,pass)=>{checks.push({name,pass:!!pass});},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const old=JSON.parse(load("head13/inputs_template").raw),cur=JSON.parse(load("head13/final_inputs").raw),inv=JSON.parse(load("head13/final_inputs_inverse").raw),ready=JSON.parse(load("head13/ready_inputs").raw);
const allowed=new Set(inv.operations.map(x=>x.key));
check("exact15 changed top-level input fields",allowed.size===15);
for(const k of Object.keys(old))if(!allowed.has(k))check("unchanged template field:"+k,eq(old[k],cur[k]));
check("ready remains false",cur.ready===false);
check("actual stage commit",cur.source_stage_commit===load("head13/stage_commit").value.sha);
check("actual stage tree",cur.source_stage_tree===load("head13/stage_commit").value.tree.sha);
for(const [field,key] of [["controller","head13/controller_compat"],["tests","head13/fixture"],["restoration","head13/restoration"],["controller_review","head13/root_compat_review"],["restoration_review","head13/root_core_review"]])check("exact current binding:"+field,eq(cur[field],load(key).pin));
check("fixture independent review",eq(cur.source_packet.fixture_independent_review,load("head13/root_fixture_review").pin));
check("fixture validation review",eq(cur.author_validation.fixture_peer,load("head13/root_fixture_review").pin));
for(const [key,val] of Object.entries({subjects:2,original_dependencies:57,accepted191_dependencies:50,other_original_dependencies:7,total_modules:59,new_source_axiom_commands:6,planned_current_source_first_invocations:2,old_source_compiles:0,old_proof_replays:0,canonical_acceptance:false,ledger_adoption:false}))check("scope:"+key,cur.scope[key]===val);
check("37 mandatory synthetic cases",cur.required_synthetic_tests===37);
check("no current fixture execution",cur.author_validation.current_fixture_invocations===0);
check("no current native execution",cur.author_validation.current_native_invocations===0);
check("all20 metadata bindings unchanged",Object.keys(cur.staged_metadata_bindings).length===20&&eq(old.staged_metadata_bindings,cur.staged_metadata_bindings));
check("both source pins unchanged",eq(old.source_packet.current_sources,cur.source_packet.current_sources));
check("Data zero and Cover six prints",cur.source_packet.current_sources[0].axiom_commands.length===0&&cur.source_packet.current_sources[1].axiom_commands.length===6);
const b=JSON.parse(load("head13/final_inputs").raw);for(const x of [...inv.operations].reverse()){if(x.had_before)b[x.key]=x.before;else delete b[x.key]}
check("whole input inverse",JSON.stringify(b,null,2)+"\n"===load("head13/inputs_template").raw);
const expected=JSON.parse(load("head13/final_inputs").raw);expected.ready=true;
check("ready only JSON inverse",eq(expected,ready));
check("ready only complete bytes",load("head13/final_inputs").raw.replace('"ready": false','"ready": true')===load("head13/ready_inputs").raw);
check("workflow single digest inverse",load("head13/final_workflow").raw.replace(load("head13/final_inputs").pin.sha256,load("head13/inputs_template").pin.sha256)===load("head13/workflow_template").raw);
check("ready workflow hash only",load("head13/final_workflow").raw.replace(load("head13/final_inputs").pin.sha256,load("head13/ready_inputs").pin.sha256)===load("head13/ready_workflow").raw);
for(const x of load("head13/operative_inputs").value.inputs)check("operative complete pin:"+x.path,!!x.pin.git_blob&&x.pin.bytes>0&&/^[a-f0-9]{64}$/.test(x.pin.sha256));
return {schema:"p196-head13-final-literal-binding-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},fixture_invocations:0,controller_invocations:0,native_invocations:0,canonical_acceptance:false};
}