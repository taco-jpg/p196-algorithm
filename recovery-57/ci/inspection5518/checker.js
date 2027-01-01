return function(H,T,rawByRole,mode="check"){
const FIXED={"physical_constructor":{"bytes":37004,"sha256":"bf07c3223ee30540c05e8a0820029b34a0ec1efec07bf18ddc5e70827c99d64e","git_blob":"15b0133a7ff8fc70f18c8d5c337cf942784ac257"},"physical_inputs":{"bytes":1327570,"sha256":"592221236eb7071f9897896275a88bb503013e67b0f73d1b1687253ea113d178","git_blob":"22cc9b08282091ddea6d6a3ef97188a26bae9e30"},"physical_binding":{"bytes":647546,"sha256":"0553f360cab065277da8dec4d235b65b6abf50f317fd2bd8f7806fa9b741e489","git_blob":"3c315cc53f03f6b538faf0625a2caa535d6069e7"},"origin_inputs":{"bytes":427088,"sha256":"559fb2331a00059eba330bee0efb4f9355e194bcd96336e5fce7149f0b93ca03","git_blob":"9b680d3a440cee91188cb6f096ada70eb8a5e581"},"integration_constructor":{"bytes":28519,"sha256":"506f21fe1ae16c4ba417c62405aa6a833fbd2ce05d673d1e42ee0c42aa7c25c4","git_blob":"e2a86f4aa498f6a494b6db986a36ba1763dee6f1"},"CI_frontier":{"bytes":50150,"sha256":"c98f4d96618e13034912bfb0de93d3d2f92d70e367edff09dc1f57e40515cde4","git_blob":"02ba0446665eda513a901a944a0a65908bacbe2a"},"CI_constructor":{"bytes":10881,"sha256":"8c609aee7d63c6d20f5719ab87d4ba7ec00b795addab09d23523d7df0531540d","git_blob":"70e4dbef4d045456925c89a5271e54086e16192a"},"collector_pair":{"bytes":54370,"sha256":"55b03d1220aa73c36e8295cdcbbd4c475df7a9545aeaa62319837ad0752f47a1","git_blob":"840dab0a28bc99d6dfe4a719a28f20330c621ba6"}};
const EXPECTED={"integration":{"bytes":32167,"sha256":"0bc4aa59a1023abbb0bbaba47815780c51ce3977eebda592e76ebf6fbc39dc48","git_blob":"88a45920b58c008d392442eee0f6170f0bd61b2d"},"CI":{"bytes":173968,"sha256":"6e7e888f977a09be48aa6640bc56ff5b9370bd83509e29eb75fbad4086790cd0","git_blob":"b013636ca09c7ebe55e83e3118c4f32333370dcd"}};

const checks=[],models=[],memo=new Map(),clone=x=>JSON.parse(JSON.stringify(x)),enc=x=>JSON.stringify(x,null,2)+"\n";
const same=(a,b)=>{if(a===null||b===null)return a===b;if(typeof a!==typeof b)return false;if(typeof a!=="object")return(typeof a!=="number"||Number.isFinite(a)&&Number.isFinite(b))&&a===b;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&Object.keys(a).length===a.length&&Object.keys(b).length===b.length&&a.every((x,i)=>Object.hasOwn(b,i)&&same(x,b[i]));const aa=Object.keys(a).sort(),bb=Object.keys(b).sort();return aa.length===bb.length&&aa.every((k,i)=>k===bb[i]&&same(a[k],b[k]));};
const pin=raw=>{if(!memo.has(raw))memo.set(raw,H.pin(raw));return memo.get(raw);},HP={...H,pin};
function need(ok,label){if(!ok)throw Error(label);checks.push(label);}
function exact(raw,p,label){need(typeof raw==="string"&&same(pin(raw),p),label);}
need(same(Object.keys(rawByRole).sort(),Object.keys(FIXED).sort()),"EXACT_EIGHT_REPRODUCIBLE_INPUT_ROLES");
for(const [role,p]of Object.entries(FIXED))exact(rawByRole[role],p,"WHOLE_ROLE_"+role);
function unpack(raw,label){const v=JSON.parse(raw),out={};for(const [role,r]of Object.entries(v.records)){exact(r.complete_utf8,r.identity,label+"_"+role);out[role]=r.complete_utf8;}return out;}
const R=unpack(rawByRole.physical_inputs,"BASE26"),O=unpack(rawByRole.origin_inputs,"ORIGIN6");
need(Object.keys(R).length===26&&Object.keys(O).length===6,"COMPLETE32_NESTED_SOURCE_ROLES");
const integrate=new Function(rawByRole.integration_constructor)(),ciConstruct=new Function(rawByRole.CI_constructor)();
const built=integrate(HP,T,rawByRole.physical_constructor,R,rawByRole.physical_binding,O,"build");
exact(enc(built.result),EXPECTED.integration,"EXACT322_INTEGRATION_REPRODUCTION");
const ci=ciConstruct(HP,T,rawByRole.CI_frontier,built,"build");
exact(enc(ci),EXPECTED.CI,"EXACT458_CI_PLAN_REPRODUCTION");
const CP=JSON.parse(rawByRole.collector_pair);
let body=CP.before.complete_utf8;
exact(body,CP.before.identity,"WHOLE_COLLECTOR_BEFORE");exact(CP.after.complete_utf8,CP.after.identity,"WHOLE_COLLECTOR_AFTER");
need(CP.sequential_spans.length===5,"FIVE_BOUNDED_COLLECTOR_SPANS");
for(const s of CP.sequential_spans){need(body.slice(s.offset,s.offset+s.before.length)===s.before,"COLLECTOR_FORWARD_PREIMAGE");body=body.slice(0,s.offset)+s.after+body.slice(s.offset+s.before.length);}
need(body===CP.after.complete_utf8&&body===O["collector-template.py"],"WHOLE_COLLECTOR_FORWARD");
for(const s of [...CP.sequential_spans].reverse()){need(body.slice(s.offset,s.offset+s.after.length)===s.after,"COLLECTOR_INVERSE_PREIMAGE");body=body.slice(0,s.offset)+s.before+body.slice(s.offset+s.after.length);}
need(body===CP.before.complete_utf8,"WHOLE_COLLECTOR_INVERSE");
const contract=JSON.parse(built.files["receipt-contract.json"]),configuration=JSON.parse(built.files["configuration.json"]);
const marker=built.files["summarize_format_inspection.py"].match(/^CONTRACT = (\{[^\n]*\})$/m);
need(marker&&same(JSON.parse(marker[1]),pin(built.files["receipt-contract.json"])),"NO_STALE_TEMPLATE_CONTRACT");
const c=contract.origin75,fixture=Object.fromEntries(built.fixture_installation.files.map(x=>[x.path,x.identity]));
need(same(fixture["public_manifest_rebind_core.py"],c.core)&&same(c.core,built.result.core)
 &&same(c.core,contract.format_input_files["public_manifest_rebind_core.py"])
 &&same(c.core,contract.selector_input_files["public_manifest_rebind_core.py"]),"SAME_WHOLE_CORE_IN_EVERY_FRESH_CASE_DOMAIN");
need(configuration.commands[3].stage==="origin75-profile12"&&configuration.commands[3].argv[4]===JSON.parse(O["caller-source.json"]).installation.complete_utf8,"ACTUAL_INLINE_CORRECTED_CALLER");
need(same(contract.expected_outer_labels.slice(4,11),configuration.commands.map((x,i)=>String(i+5).padStart(3,"0")+"-"+x.stage)),"ACTUAL_SEVEN_CHILD_PHASE_LABELS");
need(built.result.required_fresh_cases.total===190&&c.input_count===18&&c.input_bytes===642843&&built.fixture_installation.total_files===20,"FINITE_CASE_AND_FIXTURE_TOTALS");
need(built.fileMap.origin75_fixture.total_bytes===660703&&built.workflow.includes('if fixture_total!=660703:')&&built.workflow.includes('total+=fixture_total')&&built.workflow.includes('if total>2147483648:'),"WHOLE_FIXTURE_BYTES_ENTER_UNCHANGED_TOTAL_CAP");
need(built.workflow.includes('"origin75-12.json"')&&built.workflow.includes('contents: read')&&!built.workflow.includes('contents: write'),"BOUNDED_DIAGNOSTICS_AND_READ_ONLY_PERMISSIONS");
for(const p of built.pairs){let z=p.before.complete_utf8;for(const s of p.sequential_spans){need(z.slice(s.offset,s.offset+s.before.length)===s.before,"INTEGRATED_PAIR_PREIMAGE");z=z.slice(0,s.offset)+s.after+z.slice(s.offset+s.before.length);}need(z===p.after.complete_utf8,"INTEGRATED_PAIR_COMPLETE_AFTER");for(const s of [...p.sequential_spans].reverse())z=z.slice(0,s.offset)+s.before+z.slice(s.offset+s.after.length);need(z===p.before.complete_utf8,"INTEGRATED_PAIR_WHOLE_INVERSE");}
function refuse(name,fn,label){let observed=null;try{fn();}catch(e){observed=String(e);}need(observed!==null&&observed.includes(label),"REFUSAL_"+name);models.push({name,status:"EXPECTED_REFUSAL",label});}
for(const role of Object.keys(O)){
 const changed={...O,[role]:O[role]+" "};
 refuse("changed-source-role-"+role,()=>integrate(HP,T,rawByRole.physical_constructor,R,rawByRole.physical_binding,changed,"build"),"WHOLE_"+role);
}
refuse("missing-origin-source-role",()=>{const x={...O};delete x["Root-selection.json"];integrate(HP,T,rawByRole.physical_constructor,R,rawByRole.physical_binding,x,"build");},"EXACT_SIX_ORIGIN_INTEGRATION_ROLES");
refuse("wrong-physical-binding",()=>integrate(HP,T,rawByRole.physical_constructor,R,rawByRole.physical_binding+" ",O,"build"),"EXACT_ADOPTED5518_PHYSICAL_BINDING");
refuse("wrong-current-CI-frontier",()=>ciConstruct(HP,T,rawByRole.CI_frontier+" ",built),"EXACT_COMPLETE_CURRENT_CI_FRONTIER");
const staleCore={...built,files:{...built.files,"public_manifest_rebind_core.py":R["public_manifest_rebind_core.py"]}};
refuse("stale54-core-after-caller-join",()=>ciConstruct(HP,T,rawByRole.CI_frontier,staleCore),"EXACT_INTEGRATED_BODY_public_manifest_rebind_core.py");
const staleWorkflow={...built,workflow:built.workflow.replace("contents: read","contents: write")};
refuse("changed-write-scope-workflow",()=>ciConstruct(HP,T,rawByRole.CI_frontier,staleWorkflow),"EXACT_INTEGRATED_WORKFLOW");
const extraBody={...built,files:{...built.files,"unselected.py":"print(1)\n"}};
refuse("extra-unselected-operative-body",()=>ciConstruct(HP,T,rawByRole.CI_frontier,extraBody),"EXACT_GENERATED_BODY_DOMAIN");
const missingFixture={...built,fixture_installation:clone(built.fixture_installation)};missingFixture.fixture_installation.files.pop();
refuse("missing-map-from-sibling-fixture",()=>ciConstruct(HP,T,rawByRole.CI_frontier,missingFixture),"EXACT_INTEGRATED_SIBLING_INSTALLATION");
const ordered={...built,files:Object.fromEntries(Object.entries(built.files).reverse())};
const orderedCI=ciConstruct(HP,T,rawByRole.CI_frontier,ordered);
need(orderedCI.expected.tree===ci.expected.tree&&same(orderedCI.operations,ci.operations),"FILE_OBJECT_KEY_ORDER_DOES_NOT_CHANGE_PHYSICAL_CI_PLAN");
models.push({name:"complete-generated-file-object-reordered",status:"PASS_EXACT_OPERATION_AND_TREE_EQUIVALENCE"});
const good={schema:"p196.exact75-origin.actual12.v1",status:"PASS",testsRun:12,expected_ids:c.case_ids,started_ids:c.case_ids,passed_ids:c.case_ids,
 errors:0,failures:0,skipped:0,expected_failures:0,unexpected_successes:0,
 details:{errors:[],failures:[],skipped:[],expected_failures:[],unexpected_successes:[]},
 test_map:c.test_map,complete_input_count:18,inputs_before:c.input_files,inputs_after:c.input_files,
 staged_inputs_before:c.input_files,staged_inputs_after:c.input_files,literal_predecessor_cases:0,new_cases:12,current_origin_selection:null,native_execution:null};
function reportModel(p){
 const counters=["errors","failures","skipped","expected_failures","unexpected_successes"];
 return p.schema==="p196.exact75-origin.actual12.v1"&&p.status==="PASS"&&Number.isInteger(p.testsRun)&&p.testsRun===12
 &&same(p.expected_ids,c.case_ids)&&same(p.started_ids,c.case_ids)&&same(p.passed_ids,c.case_ids)
 &&counters.every(k=>Number.isInteger(p[k])&&p[k]===0&&same(p.details?.[k],[]))
 &&same(p.test_map,c.test_map)&&Number.isInteger(p.complete_input_count)&&p.complete_input_count===18
 &&["inputs_before","inputs_after","staged_inputs_before","staged_inputs_after"].every(k=>same(p[k],c.input_files))
 &&Number.isInteger(p.literal_predecessor_cases)&&p.literal_predecessor_cases===0&&Number.isInteger(p.new_cases)&&p.new_cases===12
 &&p.current_origin_selection===null&&p.native_execution===null;
}
need(reportModel(good),"QUALIFIED_GOOD_EXACT12_SCHEMA_MODEL");models.push({name:"complete-exact12-schema",status:"PASS_QUALIFIED_JS_MODEL_NOT_PYTHON"});
const mutations=[
 ["boolean-case-count",p=>{p.testsRun=true;}],["missing-case",p=>p.passed_ids.pop()],["skipped-case",p=>{p.skipped=1;}],
 ["hidden-error-details",p=>p.details.errors.push("synthetic error")],["stale-map-pin",p=>{p.test_map.git_blob="0".repeat(40);}],
 ["changed-staged-input",p=>{p.staged_inputs_after["public_manifest_rebind_core.py"].bytes++;}],
 ["extra-input-field",p=>{p.inputs_after.extra={bytes:0,git_blob:"0".repeat(40),sha256:"0".repeat(64)};}],
 ["runtime-owner-promotion",p=>{p.current_origin_selection={approved:true};}],["native-promotion",p=>{p.native_execution=true;}]
];
for(const [name,fn]of mutations){const p=clone(good);fn(p);need(!reportModel(p),"QUALIFIED_REFUSAL_"+name);models.push({name,status:"EXPECTED_QUALIFIED_JS_SCHEMA_REFUSAL_NOT_PYTHON"});}
const result={schema:"p196.final5518.origin75-inspection.package-source-result.v1",status:"PASS_EXACT_SOURCE_ONLY",inputs:FIXED,
 integration:EXPECTED.integration,CI_plan:EXPECTED.CI,conditions:checks.length,checks,
 reused_physical_conditions:built.result.predecessor_conditions,integration_conditions:built.result.conditions,CI_conditions:ci.conditions,
 qualified_models:models.length,models,target:built.result.target,tracked_paths:124129,CI_base:ci.base,CI_expected:ci.expected,CI_counts:ci.counts,
 actual_case_counts:null,current_owner_admission:null,formatting_authority:null,actual_inspection:null,actual_proposal:null,current_map_fit:null,
 native_acceptance:false,full39_acceptance:false,ref_updates:0,original_endpoint_requests:0,
 qualification:"This exact source reproduction and finite JS model suite establishes input, caller, pin, schema, body-inverse and native-directory-plan correspondence. Python190, actual CI materialization, current-map inspection, owner checks and unapproved proposal remain pending. Schema models are explicitly not Python execution."};
if(mode==="build")return {result,built,CI:ci};if(mode!=="check")throw Error("UNKNOWN_PACKAGE_MODE");return enc(result);
};