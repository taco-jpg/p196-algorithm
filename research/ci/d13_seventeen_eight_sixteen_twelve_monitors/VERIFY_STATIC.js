function verifySupport3Preparation(){
const H=eval("("+load("p196_hash_utf8_function")+")"),checks=[],clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ck=(name,ok,details)=>{checks.push({name,pass:!!ok,...details===undefined?{}:{details}});if(!ok){store("q21_support_native_static_checks",checks);throw Error(name);}};
const c=load("q21_support_native_caller"),old=load("q21_support_native_baseline_caller"),ctx=load("q21_support_native_context550"),known=load("q21_support_native_context549"),cp=load("q21_support_native_copy_plan"),oldcp=load("q21_support_native_baseline_copy_plan"),manifest=load("q21_support_manifest"),core=load("q21_support_native_core_acceptance"),entry=load("q21_support_native_actual_core_entry").accepted_module,coreCtx=load("q21_support_native_actual_core_context"),group=load("q21_support_native_actual_core_group"),h=load("q21_support_actual_core_handoff");
const coreName="P196.UniformSixRelaxationProbe.Query21W12ObservedInlets";
ck("known549 identity",Object.keys(known.modules).length===549&&Object.keys(known.files).length===1278);
ck("new550 context dimensions",Object.keys(ctx.modules).length===550&&Object.keys(ctx.files).length===1280);
for(const[m,row]of Object.entries(known.modules))ck("known549 row preserved:"+m,eq(ctx.modules[m],row));
for(const[name,pin]of Object.entries(known.files))ck("known1278 file preserved:"+name,eq(ctx.files[name],pin));
ck("only accepted Core21 added",eq(Object.keys(ctx.modules).filter(m=>!(m in known.modules)),[coreName]));
ck("actual entry unchanged",eq(entry,core.entry)&&eq(core.entry,ctx.modules[coreName])&&eq(coreCtx.modules[coreName],entry));
ck("actual input source/object pin",h.source.sha256===entry.source_sha256&&h.source.bytes===entry.source_bytes&&h.new_object.sha256===entry.object_sha256&&h.new_object.bytes===entry.object_bytes);
ck("actual original run and receipt",h.run_id===51904456921&&h.receipt_commit==="0381a2736edc5079959ddcd274c69b500104638b"&&entry.provenance.run_id===h.run_id&&entry.provenance.receipt_commit===h.receipt_commit);
ck("actual original5 audits",Object.keys(entry.provenance.axioms).length===5&&h.audits===5&&entry.provenance.build_exit_code===0&&entry.provenance.replay_exit_code===0&&entry.provenance.endpoint_audit_exit_code===0);
ck("copy core source allowed",entry.new_compilation===false&&entry.provenance.strict_object_and_replayed_object_identical===true);
ck("no Core20 substituted",!("P196.UniformSixRelaxationProbe.Query20W12ObservedInlets" in ctx.modules));
ck("runtime preserved",eq(ctx.runtime,known.runtime));
for(const[m,row]of Object.entries(coreCtx.modules))if(ctx.modules[m])ck("original core input shared triple:"+m,row.source_sha256===ctx.modules[m].source_sha256&&row.object_sha256===ctx.modules[m].object_sha256&&eq(row.imports,ctx.modules[m].imports));
for(const[name,pin]of Object.entries(old.public_files))ck("all old public pins exact:"+name,eq(c.public_files[name],pin));
ck("public counts",Object.keys(old.public_files).length===8369&&Object.keys(c.public_files).length===8441);
ck("new source data fully bound",eq(c.modules,ctx.modules)&&c.verified_dependency_count===550&&c.target_order.length===3);
ck("no accepted target recompile",c.target_order.every(m=>!(m in ctx.modules))&&c.dependency_compilation_permitted===false&&c.dependency_replay_repeated===false&&c.main_mutation_permitted===false);
ck("actual core metadata not null",c.pending_core_slot===null&&cp.pending_core_slot===null&&eq(c.w12_core_acceptance,core));
ck("copyplan gate-required status",cp.status==="ACTUAL_W12_CORE_BOUND_PREPARED");
ck("three actual groups",cp.groups.length===3&&eq(cp.groups.slice(0,2),oldcp.groups.slice(0,2)));
ck("new group full exact",eq(cp.groups[2].group,group)&&eq(cp.groups[2].group_pin,core.group_pin));
ck("copyplan actual group receipt",group.original_receipt_commit===h.receipt_commit&&group.original_source_commit===h.source_commit&&group.original_master_status==="passed");
ck("group selections exact",eq(cp.groups.map(x=>Object.keys(x.group.modules).length===1&&Array.isArray(x.group.modules)?x.group.modules:Object.keys(x.group.modules)),cp.added_order.map(x=>[x])));
for(const key of ["base547_caller","base547_helper","base_context547","known_context549","original_context326","base547_staged_target_order"])ck("unchanged copyplan base:"+key,eq(cp[key],oldcp[key]));
ck("base547 delegation unchanged",eq(c.base547_original_caller,old.base547_original_caller)&&eq(c.base547_restoration_helper,old.base547_restoration_helper));
ck("base547 and326 exact",eq(c.base547_context,old.base547_context)&&eq(c.original326_context,old.original326_context)&&eq(c.known549_context,old.known549_context));
ck("copyplan cohort current",eq(cp.cohorts[c.lane].target_order,c.target_order));
ck("current context pin",c.accepted_context.sha256===load("q21_support_native_context550_identity").sha256&&cp.accepted_context.sha256===c.accepted_context.sha256);
const expected=clone(ctx.files),ready=new Set(Object.keys(ctx.modules)),selected=[];
for(const kind of ["finite","physical","encoded"]){
 const item=manifest[kind],m=item.module,t=c.targets[m],src=load("q21_support_"+kind+"_text"),audit=load("q21_support_"+kind+"_audit_text");
 ck("exact target order:"+kind,c.target_order[selected.length]===m);
 ck("exact source:"+kind,H(src).sha256===t.source_sha256&&H(src).bytes===t.source_bytes&&t.source_blob===item.source.blob);
 ck("fresh source path:"+kind,t.source==="sources/"+m.replaceAll(".","/")+".lean"&&t.object==="lib/"+m.replaceAll(".","/")+".olean");
 ck("source import header:"+kind,eq([...src.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),t.imports));
 ck("dependency order:"+kind,t.imports.filter(x=>x.startsWith("P196.")).every(x=>ready.has(x)));
 const audits=[...src.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1].includes(".")?x[1]:t.audit_namespace+"."+x[1]);
 ck("exact build selectors:"+kind,eq(audits,t.endpoints)&&eq(t.endpoints,item.endpoints.map(x=>t.audit_namespace+"."+x)));
 ck("exact standalone selectors:"+kind,eq([...audit.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),t.endpoints));
 expected[t.source]={sha256:t.source_sha256,bytes:t.source_bytes};ready.add(m);selected.push(m);
}
ck("exact1283 input files",Object.keys(c.files).length===1283&&eq(c.files,expected));
ck("27 exact endpoints",Object.values(c.targets).reduce((a,t)=>a+t.endpoints.length,0)===27);
const reached=new Set();function visit(m){if(c.targets[m]){for(const dep of c.targets[m].imports)if(dep.startsWith("P196."))visit(dep);return;}ck("available import:"+m,!!ctx.modules[m]);if(reached.has(m))return;reached.add(m);for(const dep of ctx.modules[m].imports)if(dep.startsWith("P196."))visit(dep);}
c.target_order.forEach(visit);ck("149 exact reachable imports",reached.size===149&&eq([...reached].sort(),c.target_reachable_project_dependencies));
for(const[m,row]of Object.entries(ctx.modules)){
 ck("accepted imports closed:"+m,row.imports.filter(x=>x.startsWith("P196.")).every(dep=>ctx.modules[dep]));
 for(const k of ["source","object"])ck("accepted input file:"+m+":"+k,c.files[row[k]].sha256===row[k+"_sha256"]);
}
const cd=load("q21_support_native_controller_delta");
for(const name of ["wrapper","gate","report","publisher"]){const d=cd.files[name],before=load("q21_support_native_baseline_"+name+"_text"),after=load("q21_support_native_"+name+"_text");let s=before;
 ck("control baseline:"+name,H(before).sha256===d.baseline.sha256&&H(before).bytes===d.baseline.bytes);
 for(let i=0;i<d.edits.length;i++){const e=d.edits[i];ck("control count:"+name+":"+i,s.split(e.before).length-1===e.occurrences);s=s.split(e.before).join(e.after);}
 ck("control exact forward:"+name,s===after);
 for(const e of d.edits.slice().reverse()){ck("control inverse count:"+name+":"+e.label,s.split(e.after).length-1===e.occurrences);s=s.split(e.after).join(e.before);}
 ck("control exact inverse:"+name,s===before);
}
const gate=load("q21_support_native_gate_text"),bg=load("q21_support_native_baseline_gate_text"),wrapper=load("q21_support_native_wrapper_text"),bw=load("q21_support_native_baseline_wrapper_text"),wf=load("q21_support_native_workflow_text"),report=load("q21_support_native_report_text"),pub=load("q21_support_native_publisher_text");
for(const f of cd.gate_functions_before_main){const p="def "+f.name+"(",a=gate.indexOf(p),b=bg.indexOf(p),ae=gate.indexOf("\ndef ",a+1),be=bg.indexOf("\ndef ",b+1);ck("unchanged gate function:"+f.name,gate.slice(a,ae<0?gate.length:ae)===bg.slice(b,be<0?bg.length:be));}
const marker="    for entry in groups:\n        group = entry['group']\n        group_modules = list(group['modules'])";
let a=wrapper.indexOf(marker),b=bw.indexOf(marker);
if(a<0||b<0){a=wrapper.indexOf("        root = Path(group['original_output'])");b=bw.indexOf("        root = Path(group['original_output'])");}
const end="    assert set(recovered) == ADDED",section=wrapper.slice(a,wrapper.indexOf(end,a)),oldsection=bw.slice(b,bw.indexOf(end,b));
ck("whole original group validator unchanged",a>=0&&b>=0&&section===oldsection);
ck("8187-byte entire validator exact",section.length===8187&&H(section).sha256===cd.original_group_validator.sha256&&section===oldsection);
ck("status literal exact",gate.includes("assert c['status'] == '"+c.status+"'")&&wf.includes('assert c["status"]=="'+c.status+'"'));
ck("wrapper and gate SHA bindings",c.controller_sha256===H(gate).sha256&&c.restoration_helper.sha256===H(wrapper).sha256);
ck("workflow caller SHA",wf.includes("pins: '"+H(load("q21_support_native_caller_text")).sha256+"'"));
for(const[k,name]of [["report","make_report.py"],["publisher","publish_lane.py"],["controller_delta","CONTROLLER_DELTA.json"]])ck("workflow exact hash:"+k,wf.includes('assert digest(root/"'+name+'")=="'+H(load("q21_support_native_"+k+"_text")).sha256+'"'));
ck("consistent current branch",c.branch==="research/d13-seventeen-eight-sixteen-twelve-monitors-ci"&&wf.includes("branches: ["+c.branch+"]")&&pub.includes("'"+c.branch+"'"));
ck("new package consistent",gate.includes(load("q21_support_native_package"))&&wf.includes(load("q21_support_native_package"))&&report.includes(load("q21_support_native_package")));
ck("same current output prefix",[gate,wf,report,pub].every(x=>x.includes("d13-seventeen-eight-sixteen-twelve-monitors-"))&&cp.current_output_prefix==="d13-seventeen-eight-sixteen-twelve-monitors-");
const out="/home/runner/work/_temp/"+cp.current_output_prefix+c.lane,roots=new Set();function rootsOf(x){if(!x||typeof x!=="object")return;for(const[k,v]of Object.entries(x))if(k==="original_output"&&typeof v==="string")roots.add(v);else rootsOf(v);}rootsOf(c);rootsOf(cp);
ck("fresh root isolation",!roots.has(out),{current:out,old_roots:roots.size});ck("new groups roots distinct",new Set(cp.groups.map(g=>g.group.original_output)).size===3);
ck("native attempt only1",gate.includes("GITHUB_RUN_ATTEMPT'] == '1'")&&gate.includes("EXECUTION_GUARD.json').open('x')"));
ck("all proof resource constants preserved",gate.includes("(1200, 1200)")&&gate.includes("wall=1210")&&gate.includes("8 * 1024**3")&&gate.includes("'-j1', '-DwarningAsError=true'")&&gate.includes("LEAN_NUM_THREADS='1'"));
ck("no publication widening",eq(c.publication_helper,old.publication_helper)&&pub.includes("for attempt in range(1, 4)")&&pub.includes("no proof retry is permitted"));
ck("pending slots resolved",cp.pending_core_slot===null&&c.pending_core_slot===null&&c.w12_core_acceptance.module===coreName);
for(const row of load("q21_support_native_staged_rows"))ck("new staged public pin:"+row.path,eq(c.public_files[row.path],{sha256:row.sha256,bytes:row.bytes}));
ck("source-only preparation actions",c.current_preparation.actual_native_invocations===0&&c.current_preparation.guard===null&&core.custody_repeated===false);

const callerDelta=load("q21_support_native_caller_delta"),parsePath=p=>p===""?[]:p.split("/").slice(1).map(s=>s.replaceAll("~1","/").replaceAll("~0","~"));
function applyValue(o,op,inv){let p=o,ks=parsePath(op.path),key=ks.pop();for(const k of ks)p=p[k];if(inv){if(op.op==="add")delete p[key];else p[key]=clone(op.old_value);}else{if(op.op==="remove")delete p[key];else p[key]=clone(op.value);}}
function applyOrder(o,records){for(const rec of records){let p=o;for(const k of parsePath(rec.path))p=p[k];const pairs=rec.keys.map(k=>[k,p[k]]);for(const k of Object.keys(p))delete p[k];for(const[k,v]of pairs)p[k]=v;}}
let reproduced=clone(old);for(const op of callerDelta.operations)applyValue(reproduced,op,false);applyOrder(reproduced,callerDelta.forward_key_orders);
ck("257-operation exact caller forward",callerDelta.operations.length===257&&JSON.stringify(reproduced,null,2)+"\n"===load("q21_support_native_caller_text"));
for(const op of callerDelta.operations.slice().reverse())applyValue(reproduced,op,true);applyOrder(reproduced,callerDelta.inverse_key_orders);
ck("257-operation exact caller inverse",JSON.stringify(reproduced,null,2)+"\n"===load("q21_support_native_baseline_caller_text"));
let w=load("q21_support_native_baseline_workflow_text");const wd=load("q21_support_native_workflow_delta");
for(const g of wd.groups){ck("workflow region before:"+g.label,H(w).sha256===g.input.sha256);w=w.split(g.before).join(g.after);ck("workflow region after:"+g.label,H(w).sha256===g.output.sha256);}
ck("7-group workflow exact forward",wd.groups.length===7&&w===wf);
for(const g of wd.groups.slice().reverse())for(let n=g.positions.length-1;n>=0;n--){const pos=g.positions[n]+n*(g.after.length-g.before.length);ck("workflow reverse position:"+g.label+":"+n,w.slice(pos,pos+g.after.length)===g.after);w=w.slice(0,pos)+g.before+w.slice(pos+g.after.length);}
ck("workflow exact inverse",w===load("q21_support_native_baseline_workflow_text"));

store("q21_support_native_static_checks",checks);store("q21_support_native_static_summary",{checks:checks.length,failed:checks.filter(x=>!x.pass).length,accepted_modules:550,accepted_files:1280,staged_input_files:1283,accepted_imports:149,targets:3,audits:27,new_public_paths:72,old_public_pins:8369,current_public_pins:8441,group_validator_extracted:H(section)});
return load("q21_support_native_static_summary");
}
