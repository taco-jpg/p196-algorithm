function reviewGuard2(load){
const H=new Function(load("hash_helpers")+";return{textPin};")();
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const checks=[];const check=(name,ok)=>checks.push({name,passed:!!ok});
const inter=load("guard2_interface"),man=load("guard2_manifest"),sel=load("guard2_selection"),auth=load("guard2_authority"),rest=load("guard2_restoration"),bundle=load("guard2_source_bundle"),types=load("guard2_public_types");
for(const [key,field]of [["guard2_controller","controller"],["guard2_inverse","controller_inverse"],["guard2_workflow","workflow"],["guard2_manifest","manifest"],["guard2_selection","selection"],["guard2_authority","authority"],["guard2_activation_template","activation_template"]])check("exact author "+field,same(H.textPin(load(key+"_raw")),inter.author[field]));
check("whole controller inverse checked",load("guard2_inverse_actual_check").forward&&load("guard2_inverse_actual_check").reverse);
function fn(raw,name){const start=raw.indexOf("\ndef "+name+"(");if(start<0)return null;const rest=raw.slice(start+1),m=rest.slice(1).search(/\n(?:def |class |if __name__)/);return m<0?rest:rest.slice(0,m+1);}
for(const name of load("guard2_inverse").preserved_function_names)check("unchanged function "+name,fn(load("guard2_controller_raw"),name)===fn(load("guard_frozen_controller_raw"),name));
check("eight build entries",man.build_order.length===8);
check("same selection order",same(man.build_order,sel.build_order));
check("same authority source order",same(auth.source_ids,man.build_order.map(r=>r.source.git_blob)));
check("eight exact source texts",bundle.rows.length===8);
const available=new Set(rest.rows.map(r=>r.module));
for(const r of man.build_order){const b=bundle.rows.find(x=>x.module===r.module);
check(r.module+" exact bytes",b&&same(H.textPin(b.full_source),r.source));
check(r.module+" imports",b&&same([...b.full_source.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),r.imports));
check(r.module+" topo",r.imports.every(x=>x==="Std"||x==="Lean"||available.has(x)));
check(r.module+" ordered audit lines",b&&same(b.full_source.split("\n").filter(x=>x.trim().startsWith("#print axioms ")).map(x=>x.trim()),r.literal_ordered_audits));
check(r.module+" no proof placeholders",b&&!/\b(?:sorry|admit|native_decide|sorryAx)\b/.test(b.full_source));available.add(r.module);}
check("68 source audit declarations",man.build_order.reduce((s,r)=>s+r.audits.length,0)===68);
check("95 public types",types.core.rows.length+types.new_modules.reduce((s,x)=>s+x.rows.length,0)===95);
check("seven type drivers",types.drivers.length===7);
check("same exact limits",same(auth.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&same(man.limits,auth.limits)&&same(sel.limits,auth.limits));
const actual=load("guard_original_artifacts").artifacts.find(x=>x.id===rest.artifact.id);
check("original artifact size/digest",actual&&actual.size_in_bytes===rest.artifact.bytes&&actual.digest==="sha256:"+rest.artifact.sha256);
check("seven actual restored rows",rest.rows.length===7);
for(const r of rest.rows){const old=load("guard_fresh_cache").rows.find(x=>x.module===r.module);
check(r.module+" copied object",old&&same(r.object,old.fresh.object));
check(r.module+" source",old&&same(r.source,old.fresh.source));
check(r.module+" process count zero",r.source_compiler_calls_in_followup===0);
check(r.module+" actual PASS",r.original_receipt.status==="PASS");
for(const [role,path]of Object.entries(r.archive_members)){const member=load("guard_custody_files")[path];check(r.module+" original member "+role,member&&same(member.pin,r.member_pins[role]));}}
check("failed table proof excluded",!auth.source_ids.includes("f47861afdeb799f37ce11157d702b2640a9b2f52")&&!man.build_order.some(x=>x.module.endsWith("TransducerTablesChecks")));
check("no historical ledger mutation",auth.historical_registry_or_ledger_writes===0);
check("no prior providers compiled",auth.restored_provider_compiler_invocations===0);
check("single-source invocation policy",auth.source_invocations_per_identity_in_this_run===1&&auth.automatic_retry_allowed===false);
check("separate checker not claimed",auth.separate_official_object_checker===false);
return checks;}