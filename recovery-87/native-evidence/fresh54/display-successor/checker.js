return function(H,T,inputRaw,rawByRole){
"use strict";
let checks=0;const refusals=[];
const need=(v,label)=>{checks++;if(!v)throw Error(label);};
const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
const eq=(a,b)=>canonical(a)===canonical(b);
const encode=v=>JSON.stringify(v,null,2)+"\n";
const clone=v=>JSON.parse(JSON.stringify(v));
const I=JSON.parse(inputRaw);
need(I.schema==="p196.common06.diagnostic-display-review-input.v1"&&I.genuine_Root===null&&I.native_execution===false,"Unselected narrow source interface");
const roleKeys=[...Object.keys(I.roles),...Object.keys(I.literal_runtime_files).map(n=>"runtime:"+n),"antecedent_source_result"].sort();
need(eq(Object.keys(rawByRole).sort(),roleKeys),"Exact complete selected role domain");
for(const [name,p]of Object.entries(I.roles))need(eq(H.pin(rawByRole[name]),p),"Whole role "+name);
for(const [name,p]of Object.entries(I.literal_runtime_files))need(eq(H.pin(rawByRole["runtime:"+name]),p),"Whole literal runtime "+name);
need(eq(H.pin(rawByRole.antecedent_source_result),I.antecedent_source_result),"Whole retained original source result");
const P=JSON.parse(rawByRole.pairs);
need(P.schema==="p196.common06.diagnostic-display-ten-minute-pairs.v1"&&P.pairs.length===4,"Four complete whole pairs");
need(P.runtime_source_changes===0&&P.native_limits_changed===false&&P.stream_caps_changed===false&&P.native_acceptance===false,"No native or process-policy change");
const expected=["workflow-template.yml","CALLER_INPUT.json","renderer.js","INTERFACE.json"];
need(eq(P.pairs.map(p=>p.path),expected),"Exact four-path order");
for(const p of P.pairs){
  need(p.before_raw===rawByRole["before:"+p.path]&&p.after_raw===rawByRole["after:"+p.path],"Whole pair bytes "+p.path);
  need(eq(H.pin(p.before_raw),p.before)&&eq(H.pin(p.after_raw),p.after),"Whole pair pins "+p.path);
}
const oldY=rawByRole["before:workflow-template.yml"],newY=rawByRole["after:workflow-template.yml"];
const oldBlock="      - name: Print complete bounded selected diagnostics\n        if: always()\n        timeout-minutes: 2\n";
const newBlock=oldBlock.replace("timeout-minutes: 2\n","timeout-minutes: 10\n");
need(oldY.split(oldBlock).length===2&&newY.split(newBlock).length===2,"One exact final diagnostic-display step");
need(oldY.replace(oldBlock,newBlock)===newY&&newY.replace(newBlock,oldBlock)===oldY,"Whole workflow forward and inverse");
need(H.pin(newY).bytes===H.pin(oldY).bytes+1,"One extra ASCII digit only");
need(eq([...oldY.matchAll(/timeout-minutes: (\d+)/g)].map(m=>+m[1]),[360,350,6,3,2]),"Original complete timeout domain");
need(eq([...newY.matchAll(/timeout-minutes: (\d+)/g)].map(m=>+m[1]),[360,350,6,3,10]),"Only display allowance advances");
need(newY.includes("          ulimit -v 524288\n          ulimit -t 90\n          ulimit -s 65536\n"),"Unchanged exporter process limits");
const oldI=JSON.parse(rawByRole["before:CALLER_INPUT.json"]),newI=JSON.parse(rawByRole["after:CALLER_INPUT.json"]);
let forward=clone(oldI);forward.workflow_template=H.pin(newY);
need(eq(forward,newI),"Only input workflow whole pin changes");
let backward=clone(newI);backward.workflow_template=oldI.workflow_template;
need(eq(backward,oldI),"Exact input inverse");
for(const key of Object.keys(oldI).filter(k=>k!=="workflow_template"))need(eq(oldI[key],newI[key]),"Literal input field "+key);
const oldR=rawByRole["before:renderer.js"],newR=rawByRole["after:renderer.js"];
const line=/^  const INPUT=\{[^\n]+\};$/m;
need((oldR.match(line)||[]).length===1&&(newR.match(line)||[]).length===1,"One complete renderer metadata constant");
const parseLine=r=>JSON.parse(r.match(line)[0].slice("  const INPUT=".length,-1));
need(eq(parseLine(oldR),H.pin(rawByRole["before:CALLER_INPUT.json"]))&&eq(parseLine(newR),H.pin(rawByRole["after:CALLER_INPUT.json"])),"Complete selected renderer input pins");
need(oldR.replace(line,newR.match(line)[0])===newR&&newR.replace(line,oldR.match(line)[0])===oldR,"All executable renderer bytes literal and full inverse");
const oldF=JSON.parse(rawByRole["before:INTERFACE.json"]),newF=JSON.parse(rawByRole["after:INTERFACE.json"]);
forward=clone(oldF);
for(const [key,name]of [["input","CALLER_INPUT.json"],["renderer","renderer.js"],["workflow_template","workflow-template.yml"]])forward[key]=H.pin(rawByRole["after:"+name]);
need(eq(forward,newF),"Only three dependent interface pins change");
backward=clone(newF);for(const key of ["input","renderer","workflow_template"])backward[key]=oldF[key];
need(eq(backward,oldF),"Complete interface inverse");
for(const key of Object.keys(oldF).filter(k=>!["input","renderer","workflow_template"].includes(k)))need(eq(oldF[key],newF[key]),"Literal interface field "+key);
need(eq(newF.evidence_export,oldF.evidence_export)&&newF.evidence_export.file_limit===4194304&&newF.evidence_export.wire_limit===8388608&&newF.evidence_export.file_count_limit===128,"Unchanged complete export limits");
need(eq(newF.case_domains,{literal_antecedent:36,literal_width_one:28,separate_common06:32}),"Exact unchanged96 cases");
need(eq(newF.native_domain,{changed_modules:2,fresh_compilations:54,official_same_object_replays:54,public_type_and_axiom_queries:23,retained_original_queries:3,unchanged_dependencies:52}),"Unchanged complete native54/23 domain");
need(newF.ordered_parents[1]==="c590eceef73e45c1d9cade0d4d3c5c90bc6d8be8"&&newF.expected_additions===32,"Same fixed source and additive caller");
const bodies=Object.fromEntries(Object.keys(I.literal_runtime_files).map(n=>[n,rawByRole["runtime:"+n]]));
const oldFactory=new Function(oldR)()(H,T,rawByRole["before:CALLER_INPUT.json"],bodies,oldY);
const factory=new Function(newR)()(H,T,rawByRole["after:CALLER_INPUT.json"],bodies,newY);
const oldInspection=oldFactory.inspect(),newInspection=factory.inspect();
backward=clone(newInspection);backward.input=oldInspection.input;
need(eq(backward,oldInspection),"Actual inert inspection differs only by selected input pin");
function refuse(name,fn){let failed=false;try{fn();}catch(e){failed=true;}need(failed,"Required actual inert refusal "+name);refusals.push(name);}
refuse("new_renderer_old_input",()=>new Function(newR)()(H,T,rawByRole["before:CALLER_INPUT.json"],bodies,newY));
refuse("old_renderer_new_input",()=>new Function(oldR)()(H,T,rawByRole["after:CALLER_INPUT.json"],bodies,newY));
refuse("new_input_old_workflow",()=>new Function(newR)()(H,T,rawByRole["after:CALLER_INPUT.json"],bodies,oldY));
refuse("changed_display_allowance",()=>new Function(newR)()(H,T,rawByRole["after:CALLER_INPUT.json"],bodies,newY.replace("timeout-minutes: 10","timeout-minutes: 11")));
refuse("changed_job_limit",()=>new Function(newR)()(H,T,rawByRole["after:CALLER_INPUT.json"],bodies,newY.replace("timeout-minutes: 360","timeout-minutes: 361")));
refuse("missing_runtime",()=>{const b={...bodies};delete b[Object.keys(b)[0]];return new Function(newR)()(H,T,rawByRole["after:CALLER_INPUT.json"],b,newY);});
refuse("changed_runtime",()=>{const b={...bodies};b[Object.keys(b)[0]]+="\n";return new Function(newR)()(H,T,rawByRole["after:CALLER_INPUT.json"],b,newY);});
refuse("missing_genuine_Root",()=>factory.render("{}",null,"{}",null,"{}"));
refuse("invented_empty_Root",()=>factory.render("{}",H.pin("{}"),"{}",H.pin("{}"),"{}"));
refuse("wrong_external_Root_pin",()=>factory.render("{}",H.pin("[]"),"{}",H.pin("{}"),"{}"));
return encode({schema:"p196.common06.display-ten-minute-source-result.v1",status:"PASS_SOURCE_ONLY",checks,
  qualified_inert_refusals:refusals,whole_roles:roleKeys.length,pairs:4,operative_workflow_edits:1,
  literal_runtime_files:29,literal_case_domain:96,display_step_minutes:10,job_wall_minutes:360,
  native_process_limits_changed:false,stream_limits_changed:false,source:newF.source,
  input:H.pin(rawByRole["after:CALLER_INPUT.json"]),renderer:H.pin(newR),workflow:H.pin(newY),interface:H.pin(rawByRole["after:INTERFACE.json"]),
  antecedent_source_result:I.antecedent_source_result,genuine_Root:null,native_execution:false,ref_writes:0,original_endpoint_requests:0});
};
