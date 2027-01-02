return function(H,T,inputRaw,raw){
"use strict";
const I=JSON.parse(inputRaw);let checks=0;const refusals=[];
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b);
const need=(ok,label)=>{checks++;if(!ok)throw Error("fresh54-source: "+label);};
const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const keys=(x,ys)=>obj(x)&&eq(Object.keys(x).sort(),ys.slice().sort());
const p=x=>H.pin(x);
const j=role=>JSON.parse(raw[role]);
const clone=x=>JSON.parse(JSON.stringify(x));
need(I.schema==="p196.common06.fresh54-source-gate-input.v1"&&I.native_authority===null&&I.original_endpoint_requests===0&&!I.remote_ref_writes,"inert source input");
need(keys(raw,Object.keys(I.roles)),"exact complete role domain");
for(const [role,identity]of Object.entries(I.roles))need(typeof raw[role]==="string"&&eq(p(raw[role]),identity),"whole exact role "+role);
const S=j("runtime/common06_selection.json"),C=j("caller_input"),F=j("interface"),A=j("actual"),closure=j("closure"),header=j("headers");
need(S.schema==="p196.common06.fresh-native-selection.v1"&&eq(S.counts,{modules:54,changed_modules:2,unchanged_dependencies:52,public_queries:23,original_queries:3}),"exact54/2/52/23/3");
need(S.actual_source.commit==="c590eceef73e45c1d9cade0d4d3c5c90bc6d8be8"&&S.actual_source.tree==="2b3d7036efe7b75baa1a516a36b41882a4623c2b"
 &&S.source_parent.commit==="7b50e30d2e19c40f50f14d58946005016a89f851","actual isolated repair source");
need(S.actual_source.files===146904&&S.canonical_correspondence.source.commit==="762c013262b849649be6f33f5887ad9e69fbd24b","exact canonical correspondence qualified");
for(const [field,value]of Object.entries({commit:A.lanes.baseline.commit,tree:A.lanes.baseline.tree,files:A.lanes.baseline.files,lean_tree:A.lanes.baseline.lean_tree,p196_tree:A.lanes.baseline.P196_tree}))
 need(S.actual_source[field]===value,"actual source field "+field);
need(eq(S.actual_source_receipt,p(raw.actual))&&eq(S.independent_actual_review,p(raw.independent_actual_review)),"whole actual and peer review");
need(eq(S.source_pair,p(raw.source_pair))&&eq(S.source_checker_result,p(raw.source_result)),"exact repair source proof");
need(eq(S.topological_order,closure.topological_order)&&eq(S.target_modules,closure.roots)&&eq(S.external_modules,["Lean","Std"]),"same whole dependency closure");
const modules=new Map(),visited=new Set(),publics=[],queries=[];
for(const row of S.modules){need(!modules.has(row.module),"unique module");modules.set(row.module,row);
 need(row.path==="lean/"+row.module.replaceAll(".","/")+".lean"&&eq(p(raw["source/"+row.path]),row.source),"whole selected current module");
 const previous=closure.rows.find(x=>x.module===row.module);need(previous&&eq(previous.after,row.source)&&eq(previous.imports,row.imports),"exact closed dependency source tuple");
 if(S.target_modules.includes(row.module)){
  const h=header.rows.find(x=>x.path===row.path).after;
  need(eq(row.public_headers,h.declarations.map(d=>({kind:d.kind,name:d.name,header:d.header}))),"all complete public headers");
  need(eq(row.original_queries,h.queries),"all original print-axioms commands");
  const ns=h.namespaces[0].split(" ")[1];
  need(eq(row.public_declarations,h.declarations.map(d=>ns+"."+d.name)),"all qualified public query names");
  publics.push(...row.public_declarations);queries.push(...row.original_queries);
 }
}
for(const module of S.topological_order){const row=modules.get(module);need(row&&!visited.has(module),"exact ordered closure");
 for(const dep of row.imports)need(S.external_modules.includes(dep)||visited.has(dep),"supplier before consumer");visited.add(module);}
need(visited.size===54&&publics.length===23&&new Set(publics).size===23&&queries.length===3,"complete current source domains");
for(const [path,identity]of Object.entries(S.fixed_inputs))need(eq(p(raw["source/"+path]),identity),"literal fixed project input");
need(I.source_roles.length===57&&I.runtime_roles.length===29,"complete57 input and29 controls");
const oldSelection=j("runtime/antecedent-width-one/width_one_selection.json");
for(const key of ["toolchain","lean_commit","lean_native_sha256","checker","installer","resource_policy","object_bounds"])
 need(eq(S[key],oldSelection[key]),"literal original runtime policy "+key);
for(const name of ["public_common.py","public_native_call.py","public_products.py","lean_source.py"])
 need(raw["runtime/"+name]===raw["runtime/antecedent-width-one/"+name],"literal shared utility "+name);
for(const row of oldSelection.modules)need(eq(p(raw["runtime/antecedent-width-one-source/"+row.path]),row.source),"whole literal old fixture source");
for(const [path,identity]of Object.entries(oldSelection.fixed_inputs))need(eq(p(raw["runtime/antecedent-width-one-source/"+path]),identity),"whole literal old fixture project input");
const pairRoles={selection:"runtime/common06_selection.json",contract:"runtime/common06_contract.py",driver:"runtime/common06_native.py",
 current_cases:"runtime/test_common06.py",selected_diagnostics:"runtime/export_diagnostics.py",workflow:"workflow",
 caller_input:"caller_input",renderer:"renderer",interface:"interface"};
let spans=0;
function apply(text,rows){const units=Array.from(text);let at=0,out="";
 for(const r of rows){need(Number.isSafeInteger(r.start)&&Number.isSafeInteger(r.end)&&at<=r.start&&r.start<=r.end&&r.end<=units.length,"bounded ordered span");
  need(units.slice(r.start,r.end).join("")===r.before,"exact entire span before");
  out+=units.slice(at,r.start).join("")+r.after;at=r.end;}return out+units.slice(at).join("");}
for(const key of ["pairs","caller_pairs"])for(const pair of j(key).pairs){
 need(eq(p(pair.before_raw),pair.before)&&eq(p(pair.after_raw),pair.after),"whole source pair identities");
 need(apply(pair.before_raw,pair.spans)===pair.after_raw&&apply(pair.after_raw,pair.inverse_spans)===pair.before_raw,"complete whole source forward/inverse");
 need(pair.after_raw===raw[pairRoles[pair.role]],"exact selected pair afterimage");spans+=pair.spans.length;
}
need(j("pairs").pairs.length===6&&j("caller_pairs").pairs.length===3,"six mechanism plus three caller pairs");
const functions=j("functions"),fs=j("function_spans"),beforeDriver=raw["runtime/antecedent-width-one/width_one_native.py"],driver=raw["runtime/common06_native.py"];
need(eq(fs.program,p(raw.build))&&eq(fs.before_source,p(beforeDriver))&&eq(fs.after_source,p(driver)),"actual AST provenance and complete sources");
const extracted={};
for(const [side,source]of [["before",beforeDriver],["after",driver]]){
 const units=Array.from(source);extracted[side]={};
 for(const [name,row]of Object.entries(fs[side])){
  need(Number.isSafeInteger(row.start)&&Number.isSafeInteger(row.end)&&row.start>=0&&row.end>row.start&&row.end<=units.length,"bounded whole AST function span");
  const body=units.slice(row.start,row.end).join("");need(eq(p(body),row.identity),"complete AST function identity");
  need(body.trimStart().startsWith("def "+name.split(".").pop()+"("),"AST declaration name");extracted[side][name]=body;
 }}
for(const [name,identity]of Object.entries(functions.literal))
 need(extracted.before[name]===extracted.after[name]&&eq(p(extracted.after[name]),identity),"literal entire method "+name);
const critical=["prepare","command","git","checker_source","runtime_unchanged","call_evidence","current_compilation_calls","complete_phase_evidence","check_after","shim","write_executable","diagnostics"];
for(const name of critical)need(Object.hasOwn(functions.literal,"Runtime."+name),"critical unchanged full runtime function "+name);
need(Object.keys(functions.literal).length===16&&Object.keys(fs.before).length===Object.keys(fs.after).length,"all complete Runtime function domains");
for(const [name,pair]of Object.entries(functions.changed))need(eq(p(extracted.before[name]),pair.before)&&eq(p(extracted.after[name]),pair.after),"whole changed function accounted");
const contract=raw["runtime/common06_contract.py"],exporter=raw["runtime/export_diagnostics.py"],test=raw["runtime/test_common06.py"];
const driverPins=JSON.parse(driver.match(/^PINS=(.*)$/m)[1]);
need(keys(driverPins,Object.keys(C.runtime_files).filter(name=>name!=="common06_native.py")),"complete driver control checksum domain");
for(const [name,identity]of Object.entries(driverPins))need(eq(identity,p(raw["runtime/"+name])),"whole driver dependency checksum");
need(eq(JSON.parse(contract.match(/^SELECTION_PIN = (.*)$/m)[1]),p(raw["runtime/common06_selection.json"])),"whole selection checksum");
need(eq(JSON.parse(test.match(/^CONTRACT_PIN=(.*)$/m)[1]),p(contract)),"whole current fixture checksum");
for(const fragment of ['D.require_empty_native_cache(self.repo)','len(compilation)==54','set(D.sources(self.selection))',
 'for index,module in enumerate(self.selection["topological_order"])','final_objects==objects','P.census(self.repo/',
 'len(all_names)==len(set(all_names))==23','D.accept_calls(','time.monotonic()<=deadline',
 'complete_official_replay_phase_bundle=replay_bundle_pin'])need(extracted.after["Runtime.verify"].includes(fragment),"fresh54 required verifier join "+fragment);
for(const fragment of ['FILE_MAX=4194304','WIRE_MAX=8388608','MAX_FILES=128','CHUNK=16384',
 'complete_official_replay_phase_bundle','bundle["file_count"]==162','base64.b64decode(record["base64"],validate=True)',
 'sum(len(row) for row in wire)<=WIRE_MAX'])need(exporter.includes(fragment),"bounded full selected export "+fragment);
const local=j("local_result");
need(local.status==="PASSED"&&local.actual_cases===96&&local.source_bytes_unchanged===true&&!local.native_execution&&local.original_endpoint_requests===0,"actual unfiltered local96 result");
need(eq(local.source_measurement_before,p(raw.local_before))&&eq(local.source_measurement_after,p(raw.local_after))
 &&raw.local_before===raw.local_after,"whole local before/after equality");
const measured=j("local_before");for(const role of [...I.runtime_roles,...I.source_roles]){
 const path=role.startsWith("runtime/")?"package/"+role.slice(8):"source54/"+role.slice(7);
 need(eq(measured[path],I.roles[role]),"actual case execution measured input "+role);}
for(const [label,count,key]of [["antecedent36",36,"runtime/antecedent-width-one/test_canonical_delta.py"],
 ["antecedent28",28,"runtime/antecedent-width-one/test_width_one.py"],["current32",32,"runtime/test_common06.py"]]){
 const report=j("local/"+label+".json"),observation=local.observations.find(r=>r.label===label);
 const names=[...raw[key].matchAll(/^    def (test[0-9]+_[A-Za-z0-9_]+)\(/gm)].map(m=>m[1]).sort();
 need(names.length===count&&report.status==="PASSED"&&report.expected===count&&report.ran===count&&eq(report.methods,names)
      &&eq(report.cases,names.map(name=>({name,status:"PASS"})))&&report.errors===0&&report.failures===0&&report.skipped===0,"every actual unfiltered method "+label);
 need(observation.accepted===true&&observation.returncode===0&&eq(observation.source,p(raw[key]))
      &&eq(observation.report,p(raw["local/"+label+".json"]))
      &&eq(observation.stdout,p(raw["local/"+label+".stdout"]))&&eq(observation.stderr,p(raw["local/"+label+".stderr"])),"complete process report and streams "+label);
 need(observation.command.includes("-I")&&observation.command.includes("-B")&&!observation.command.includes("-k"),"unfiltered isolated actual command "+label);
}
need(eq(F.renderer,p(raw.renderer))&&eq(F.input,p(raw.caller_input))&&eq(F.workflow_template,p(raw.workflow)),"whole interface family pins");
for(const [name,identity]of Object.entries(C.runtime_files))need(eq(identity,p(raw["runtime/"+name]))&&eq(F.static_files[name],identity),"whole caller static source");
const bodies=Object.fromEntries(I.runtime_roles.map(role=>[role.slice(8),raw[role]]));
const factory=new Function(raw.renderer)()(H,T,raw.caller_input,bodies,raw.workflow);
need(factory.inspect().static_files===29&&factory.inspect().new_CI_files===32&&factory.inspect().preflight_paths===57,"actual inert source inspector");
const rows={"README.md":{mode:"100644",type:"blob",git_blob:p("fixture readme\n").git_blob,bytes:15},
 ".github/workflows/literal.yml":{mode:"100644",type:"blob",git_blob:p("fixture workflow\n").git_blob,bytes:17},
 ".github/existing/value.json":{mode:"100644",type:"blob",git_blob:p("{}\n").git_blob,bytes:3}};
const built=T.build(rows),basis={commit:"1".repeat(40),tree:built.ids[""],files:3,rows};
const basisRaw=JSON.stringify(basis),reviewRaw=JSON.stringify({schema:"QUALIFIED_LOCAL_TEST_REVIEW_ONLY",native_authority:false});
const R={schema:"p196.common06.Root-binding.v1",selection_status:"ROOT_SELECTED_FRESH_COMMON06_PROOF_CHECK",issuer:"Root",
 repository:C.repository,branch:C.branch,selection:C.selection,source:C.source,expected_source_parents:[C.source_parent.commit],
 source_actual:C.source_actual,source_adoption:p("fixture only source adoption"),source_review:C.source_review,
 source_correspondence:C.source_pair,source_checker_result:C.source_checker_result,independent_source_review:C.independent_source_review,
 ci_parent:{commit:basis.commit,tree:basis.tree,files:basis.files},ci_basis:p(basisRaw),expected_ci_parents:[basis.commit,C.source.commit],
 expected_run_number:1,expected_attempt:1,workflow_name:C.workflow_name,issued_at:"2026-01-01T00:00:00Z",expires:"2026-01-02T00:00:00Z",
 resource_policy:C.resource_policy,historical_endpoint_requests:0,historical_object_reuse:0,inherited_replay_credit:0,
 failed_common06_product_reuse:false,private_restore:false,remote_ref_writes:false,whole_repository_native_acceptance:null,
 native_gate_review:p(reviewRaw),gate_input:p(raw.caller_input),workflow_counter_observation:p("fixture only 404 counter")};
const run=(root,b=clone(basis),review=reviewRaw)=>{
 const br=JSON.stringify(b);root=clone(root);root.ci_basis=p(br);
 const rr=JSON.stringify(root);return factory.render(rr,p(rr),br,p(br),review);};
const positive=run(R);
need(positive.operations.length===32&&positive.target.files===35&&positive.source.commit===basis.commit,"qualified inert32A composition");
need(eq(positive.target.ordered_parents,[basis.commit,C.source.commit])&&positive.native_execution===null&&positive.Root_native_acceptance===null,"explicit qualified model no native authority");
const after=T.apply(rows,positive.operations),back=T.apply(after,positive.operations,true);
need(eq(back,rows)&&T.build(after).ids[""]===positive.target.tree,"qualified real native forward/inverse");
function refuse(label,fn){let error=null;try{fn();}catch(e){error=String(e.message||e);}need(error!==null,"refusal must fail "+label);refusals.push({name:label,status:"REFUSED",error});}
const rootChanges=[
 ["issuer",x=>x.issuer="NotRoot"],["schema",x=>x.schema="old"],["extra root field",x=>x.extra=true],
 ["branch",x=>x.branch="main"],["source commit",x=>x.source.commit="f".repeat(40)],
 ["source parent",x=>x.expected_source_parents=["f".repeat(40)]],["CI parent order",x=>x.expected_ci_parents.reverse()],
 ["boolean file count",x=>x.ci_parent.files=true],["source actual",x=>x.source_actual=p("wrong")],
 ["source review",x=>x.source_review=p("wrong")],["source pair",x=>x.source_correspondence=p("wrong")],
 ["source checker",x=>x.source_checker_result=p("wrong")],["independent source review",x=>x.independent_source_review=p("wrong")],
 ["gate input",x=>x.gate_input=p("wrong")],["workflow name",x=>x.workflow_name="old"],
 ["boolean run",x=>x.expected_run_number=true],["attempt two",x=>x.expected_attempt=2],
 ["missing observation",x=>x.workflow_counter_observation=null],["extended time",x=>x.expires="2027-01-01T00:00:00Z"],
 ["invalid time",x=>x.issued_at="not UTC"],["resource drift",x=>x.resource_policy.cpu_seconds_per_native_call++],
 ["endpoint counter",x=>x.historical_endpoint_requests=1],["object credit",x=>x.historical_object_reuse=1],
 ["replay credit",x=>x.inherited_replay_credit=1],["failed partial",x=>x.failed_common06_product_reuse=true],
 ["private restore",x=>x.private_restore=true],["ref authority",x=>x.remote_ref_writes=true],
 ["whole repo authority",x=>x.whole_repository_native_acceptance=true]];
for(const [label,change]of rootChanges)refuse(label,()=>{const r=clone(R);change(r);return run(r);});
refuse("missing complete basis row",()=>{const b=clone(basis);delete b.rows["README.md"];return run(R,b);});
refuse("altered sized basis leaf under exact selected whole pin",()=>{const b=clone(basis);b.rows["README.md"].bytes++;
 const rr=JSON.stringify(R);return factory.render(rr,p(rr),JSON.stringify(b),p(basisRaw),reviewRaw);});
refuse("negative sized basis leaf",()=>{const b=clone(basis);b.rows["README.md"].bytes=-1;return run(R,b);});
refuse("boolean sized basis leaf",()=>{const b=clone(basis);b.rows["README.md"].bytes=true;return run(R,b);});
refuse("unsafe complete basis path",()=>{const b=clone(basis);b.rows["../bad"]=b.rows["README.md"];delete b.rows["README.md"];return run(R,b);});
refuse("changed independent review body",()=>run(R,clone(basis),reviewRaw+"\n"));
refuse("wrong externally selected Root pin",()=>factory.render(JSON.stringify(R),p("wrong"),basisRaw,p(basisRaw),reviewRaw));
refuse("wrong externally selected basis pin",()=>factory.render(JSON.stringify(R),p(JSON.stringify(R)),basisRaw,p("wrong"),reviewRaw));
refuse("duplicate Root key",()=>{const rr=JSON.stringify(R).replace('"issuer":"Root"','"issuer":"Root","issuer":"Root"');return factory.render(rr,p(rr),basisRaw,p(basisRaw),reviewRaw);});
refuse("trailing Root data",()=>{const rr=JSON.stringify(R)+"{}";return factory.render(rr,p(rr),basisRaw,p(basisRaw),reviewRaw);});
refuse("missing exact runtime file",()=>{const b={...bodies};delete b["common06_contract.py"];return new Function(raw.renderer)()(H,T,raw.caller_input,b,raw.workflow);});
refuse("changed runtime body",()=>{const b={...bodies};b["common06_native.py"]+="\n";return new Function(raw.renderer)()(H,T,raw.caller_input,b,raw.workflow);});
refuse("changed workflow sparse scope",()=>new Function(raw.renderer)()(H,T,raw.caller_input,bodies,raw.workflow.replace("/lean/lean-toolchain","/lean/absent")));
refuse("existing exact destination",()=>{const b=clone(basis);b.rows[C.workflow_path]={mode:"100644",type:"blob",git_blob:p("old workflow").git_blob,bytes:12};
 const bt=T.build(b.rows);b.files=4;b.tree=bt.ids[""];const r=clone(R);r.ci_parent.tree=b.tree;r.ci_parent.files=4;return run(r,b);});
return JSON.stringify({schema:"p196.common06.fresh54-source-check.v1",status:"PASSED_SOURCE_AND_QUALIFIED_MODELS",
 input:p(inputRaw),whole_roles:Object.keys(I.roles).length,whole_bytes:Object.values(I.roles).reduce((s,r)=>s+r.bytes,0),
 source_conditions:checks,complete_pairs:9,forward_spans:spans,literal_driver_functions:16,critical_literal_methods:12,
 actual_local_cases:96,qualified_inert_refusals:refusals,qualified_model_additions:32,
 model_output:p(JSON.stringify(positive)),source:S.actual_source,native_modules:54,public_queries:23,
 genuine_Root:null,actual_CI_installation:null,native_execution:false,original_endpoint_requests:0,remote_ref_writes:false},null,2)+"\n";
};
