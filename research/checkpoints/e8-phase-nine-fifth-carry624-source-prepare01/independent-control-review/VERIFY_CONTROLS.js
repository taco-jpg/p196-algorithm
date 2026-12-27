function verifyFifthControls(P,H,G){
 const checks=[]; const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(name,pass,evidence)=>{checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});};
 const pin=(s)=>G.textPin(s); const p3=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 const pairs={driver:[P.roles.baseline_driver,P.roles.driver],workflow:[P.roles.baseline_workflow,P.roles.workflow]};
 for(const [name,[old,cur]] of Object.entries(pairs)){
  const v=P.inverse.text[name]; ck(name+": original and current pins",eq(old.pin,v.old_pin)&&eq(cur.pin,v.new_pin));
  let s=old.text, count=0;
  for(let gi=0;gi<v.groups.length;gi++){
   const g=v.groups[gi],offs=g.old_offsets_utf16; count+=offs.length;
   ck(name+": forward group "+gi+" count",offs.length===g.count&&g.new_offsets_utf16.length===g.count);
   for(let j=0;j<offs.length;j++) ck(name+": forward group "+gi+" region "+j,s.slice(offs[j],offs[j]+g.old_text.length)===g.old_text,{offset_utf16:offs[j],label:g.label});
   for(const o of [...offs].sort((a,b)=>b-a)) s=s.slice(0,o)+g.new_text+s.slice(o+g.old_text.length);
   for(let j=0;j<g.new_offsets_utf16.length;j++) ck(name+": successor region "+gi+"/"+j,s.slice(g.new_offsets_utf16[j],g.new_offsets_utf16[j]+g.new_text.length)===g.new_text);
  }
  ck(name+": complete forward reconstruction",s===cur.text,{groups:v.groups.length,regions:count});
  for(let gi=v.groups.length-1;gi>=0;gi--){
   const g=v.groups[gi];
   for(let j=0;j<g.new_offsets_utf16.length;j++) ck(name+": inverse group "+gi+" region "+j,s.slice(g.new_offsets_utf16[j],g.new_offsets_utf16[j]+g.new_text.length)===g.new_text);
   for(const o of [...g.new_offsets_utf16].sort((a,b)=>b-a)) s=s.slice(0,o)+g.old_text+s.slice(o+g.new_text.length);
  }
  ck(name+": complete reverse reconstruction",s===old.text);
  ck(name+": exact group and region counts",v.groups.length===(name==="driver"?45:14)&&count===(name==="driver"?50:90));
 }
 const jnames={outer_plan:["baseline_outer","outer"],static_inputs:["baseline_static","static"],source_descriptor:["baseline_descriptor","descriptor"],proof_plan:["baseline_proof_plan","proof_plan"]};
 for(const [name,[oldRole,newRole]] of Object.entries(jnames)){
  const v=P.inverse.json[name],old=P.roles[oldRole],cur=P.roles[newRole];
  ck(name+": complete endpoint pins and bodies",eq(old.pin,v.old_pin)&&eq(cur.pin,v.new_pin)&&eq(old.json,v.old_json)&&eq(cur.json,v.new_json));
  ck(name+": exact key-order evidence",eq(Object.keys(old.json),v.old_key_order)&&eq(Object.keys(cur.json),v.new_key_order));
  let o=JSON.parse(JSON.stringify(old.json));
  for(const [i,g]of v.groups.entries()){
   ck(name+": old root "+i,Object.hasOwn(o,g.key)===g.old_present&&(!g.old_present||eq(o[g.key],g.old_value)),{key:g.key});
   if(g.new_present)o[g.key]=g.new_value;else delete o[g.key];
  }
  ck(name+": complete forward root transformation",eq(o,cur.json));
  for(const [i,g]of [...v.groups].reverse().entries()){
   ck(name+": current inverse root "+i,Object.hasOwn(o,g.key)===g.new_present&&(!g.new_present||eq(o[g.key],g.new_value)),{key:g.key});
   if(g.old_present)o[g.key]=g.old_value;else delete o[g.key];
  }
  ck(name+": complete inverse root transformation",eq(o,old.json));
  ck(name+": fixed changed-root count",v.groups.length==={outer_plan:5,static_inputs:4,source_descriptor:9,proof_plan:8}[name]);
 }
 const old=P.roles.baseline_driver.text,cur=P.roles.driver.text;
 const defs=s=>[...s.matchAll(/^def ([a-zA-Z_][a-zA-Z0-9_]*)\([^\n]*\):$/gm)].map(m=>({name:m[1],header:m[0],offset:m.index}));
 const od=defs(old),nd=defs(cur); ck("all 42 actual function names and headers",od.length===42&&eq(od.map(x=>[x.name,x.header]),nd.map(x=>[x.name,x.header])));
 ck("complete API function enumeration",eq(P.api.functions.map(x=>x.name),nd.map(x=>x.name)));
 for(const f of P.api.functions){
  for(const [which,text]of [["before",old],["after",cur]]){
   const x=f[which];ck(f.name+": "+which+" full exact slice",text.slice(x.start_utf16,x.end_utf16)===x.text&&eq(pin(x.text),p3(x)));
   ck(f.name+": "+which+" actual declaration boundary",defs(text).some(x=>x.name===f.name&&x.offset===f[which].start_utf16));
  }
  ck(f.name+": exact API signature",f.old_header===f.new_header&&f.old_header===od.find(x=>x.name===f.name).header&&f.signature_unchanged===true);
  ck(f.name+": exact whole-body classification",(f.before.text===f.after.text)===f.whole_unchanged);
 }
 const changed=P.api.functions.filter(x=>!x.whole_unchanged).map(x=>x.name);
 ck("exact six changed bodies",eq(changed,["common","validate_static","validate_primitive_plan","prepare","checked_staging","freeze"]));
 ck("36 unchanged whole functions including entrypoint",P.api.functions.filter(x=>x.whole_unchanged).length===36&&P.api.functions.find(x=>x.name==="main").whole_unchanged);
 function literals(s){
  const upto=s.slice(0,s.indexOf("\ndef need")); const ms=[...upto.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)],out={};
  for(let i=0;i<ms.length;i++){
   const m=ms[i];let val=upto.slice(m.index+m[0].length,i+1<ms.length?ms[i+1].index:upto.length).trim();
   if(m[1]==="PLAN_KEYS"){out[m[1]]=[...val.matchAll(/"([^"]+)"/g)].map(x=>x[1]);continue;}
   val=val.replace(/"(?:\\.|[^"\\])*"|\b(?:True|False|None)\b/g,t=>t[0]==='"'?t:({True:"true",False:"false",None:"null"})[t]);
   out[m[1]]=JSON.parse(val);
  }return out;
 }
 const C=literals(cur),B=literals(old);
 const allowed=P.inverse.text.driver.groups.filter(g=>g.label.startsWith("fixed global ")).map(g=>g.label.slice(13));
 for(const key of Object.keys(B)) ck("constant "+key+": exact selected or unchanged",allowed.includes(key)||eq(B[key],C[key]));
 ck("16 exact changed fixed globals",allowed.length===16&&eq(allowed,["BRANCH","WORKFLOW","SCHEMA","C11","STATIC_INPUTS","INPUT_CHECKPOINT","STAGING","BUNDLE_BINDINGS","NEW_PLAN","EVIDENCE_PREFIX","LOCAL_BRANCH","COHORT_ID","TARGET_ORDER","TARGET_BINDINGS","EXPECTED_COUNTS","EXPECTED_SCOPE"]));
 ck("current outer complete keys",eq(Object.keys(P.roles.outer.json).sort(),C.PLAN_KEYS.slice().sort()));
 for(const [key,value] of [["repository",C.REPO],["branch",C.BRANCH],["workflow_path",C.WORKFLOW],["schema",C.SCHEMA],["helpers",C.HELPERS],["artifacts",C.ARTIFACTS],["source",C.SOURCE_BINDING],["original_intake",C.ORIGINAL_INTAKE],["accepted_input",C.ACCEPTED],["staging",C.STAGING],["limits",C.LIMITS]]){
  ck("outer constant "+key,eq(P.roles.outer.json[key],value));
 }
 ck("outer runner exactly current driver",eq(P.roles.outer.json.runner,{path:C.C11+"/hosted_primitive_two_prepare.py",sha256:P.roles.driver.pin.sha256,bytes:P.roles.driver.pin.bytes}));
 ck("workflow exact outer SHA",P.roles.workflow.text.includes("FOUNDATION_PLAN_SHA256: '"+P.roles.outer.pin.sha256+"'"));
 ck("fixed historical Sixth exclusion guard",cur.includes('admission["excluded"] ==\n         "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"')&&!cur.includes('admission["excluded"] == TARGET_ORDER[0]'));
 ck("historical exception retained",cur.includes("FAILED_CORE_CONSUMER_SOURCE_PREPARATION_PRESERVED"));
 ck("exact one target two endpoints",C.TARGET_ORDER.length===1&&Object.keys(C.TARGET_BINDINGS).length===1&&C.EXPECTED_COUNTS.printed_endpoints===2&&C.STAGING.required_project_dependency_count===104);
 ck("complete raw source forbidden-token guard retained",cur.includes('need(not re.search(r"\\b(sorry|admit|axiom|native_decide|implemented_by)\\b", text)'));
 ck("current workflow first attempt and original guard preserved",P.roles.workflow.text.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&P.roles.workflow.text.includes("assert os.environ['GITHUB_EVENT_NAME']=='push'")&&cur.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 ck("native gate and resources unchanged",eq(C.LIMITS,B.LIMITS)&&eq(C.ORIGINAL_NATIVE_LIMITS,B.ORIGINAL_NATIVE_LIMITS)&&C.NEW_GATE===B.NEW_GATE&&C.INPUT_VALIDATOR_SHA===B.INPUT_VALIDATOR_SHA&&eq(C.NATIVE_RESULT_INTAKE,B.NATIVE_RESULT_INTAKE)&&eq(C.SOURCE_CONTROL_BINDINGS,B.SOURCE_CONTROL_BINDINGS));
 const wf=P.roles.workflow.text,checkout="e8-phase-nine-fifth-carry624-checkout";
 ck("every current source checkout consumer aligned",wf.includes("path: "+checkout)&&wf.split(' --source-repo "$GITHUB_WORKSPACE/').slice(1).every(x=>x.startsWith(checkout+'"'))&&P.api.functions.find(x=>x.name==="common").after.text.includes('controls / "'+checkout+'"'));
 ck("workflow corrected Carry prefix only",!wf.includes("EightCarry08AfterCarry624Intake01")&&wf.includes("EightCarry08AfterTail623Intake01/52141792589"));
 const sparse=wf.match(/          sparse-checkout: \|\n((?:            .*\n)+)/);
 const selectors=sparse?sparse[1].trim().split("\n").map(x=>x.trim().replace(/^\//,"")):[];
 ck("129 unique literal sparse selectors",selectors.length===129&&new Set(selectors).size===129&&!selectors.some(x=>x.includes("*")||x.includes("..")));
 const maint=P.roles.static.json.maintenance_files.map(x=>C.C11+"/"+x.path);
 for(const p of maint)ck("current maintenance selected "+p,selectors.includes(p));
 const functions=Object.fromEntries(P.api.functions.map(x=>[x.name,x.after.text]));
 ck("source preparation no accepted compile or replay",functions.restore===P.api.functions.find(x=>x.name==="restore").before.text&&functions.source_maintenance===P.api.functions.find(x=>x.name==="source_maintenance").before.text&&C.EXPECTED_SCOPE.accepted_sources_replayed===false&&C.EXPECTED_SCOPE.accepted_sources_recompiled===false);
 return {schema:"p196.e8-phase-nine-fifth-preparer-independent-control-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks,constants:C,baseline_constants:B,selectors,changed_functions:changed,failures:checks.filter(x=>!x.pass)};
}
