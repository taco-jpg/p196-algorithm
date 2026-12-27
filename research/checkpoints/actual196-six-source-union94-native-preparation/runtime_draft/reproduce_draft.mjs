import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here),read=n=>fs.readFileSync(path.join(here,n),"utf8");
const D=Function(fs.readFileSync(path.join(root,"source_assembly/streaming_digests.js"),"utf8")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",fs.readFileSync(path.join(root,"source_assembly/hash_text.js"),"utf8")+"\nreturn hashText;")(D);
const a=JSON.parse(read("ADAPTATION.json")),old=read("EIGHT_BUILD_TEMPLATE.js"),draft=read("build_six_runtime.js"),checks=[];
const check=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error(id);};
check("exact-template-pin",JSON.stringify(H(old))===JSON.stringify(a.template_pin));
let current=old;
for(const e of a.ordered_literal_edits){check("frame-count-"+e.id,current.split(e.before).length-1===e.count);current=current.split(e.before).join(e.after);}
for(let i=0;i<a.actual_authority_guard_frames.length;i++){const f=a.actual_authority_guard_frames[i];check("authority-frame-"+i,current.split(f.before).length===2);current=current.replace(f.before,f.after);}
check("exact-factory-reconstruction",current===draft);
check("exact-factory-pin",JSON.stringify(H(draft))===JSON.stringify(a.current_draft_pin));
const build=Function(draft+"\nreturn buildSixRuntime;")();
check("factory-syntax",typeof build==="function");
const models=[
 {name:"missing-authority",authority:undefined,error:"blocked on the actual exact-three"},
 {name:"pending-custody",authority:{portable_custody_ready:false,actual_restorer_and_plan_bound:false},error:"blocked on the actual exact-three"},
 {name:"missing-actual-origins",authority:{portable_custody_ready:true,actual_restorer_and_plan_bound:true},error:"Missing actual restorer origin"}
];
for(const m of models){let caught="";try{build({prefix:"metadata-model",baseline:{support:{}},preparation:{},extra3_authority:m.authority},H,{});}catch(e){caught=String(e.message);}check("reject-"+m.name,caught.includes(m.error));}
check("future-unbound",a.future_eight_result===null&&a.future_eight_retirement===null&&a.future_activation===null);
check("zero-actions",Object.values(a.operations).every(n=>n===0));
process.stdout.write(JSON.stringify({status:"DRAFT_FACTORY_CHECKED_EXTRA3_AUTHORITY_PENDING",checks_passed:checks.length,checks_failed:0,negative_authority_models:models.length,runtime_outputs_emitted:0,complete_runtime_claim:false,python_executions:0,lean_executions:0,original_requests:0,ref_mutations:0})+"\n");
