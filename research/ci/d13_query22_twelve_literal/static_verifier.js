function verifyLiteral22Prepared(){
 const out=[]; const ck=(label,pass,details)=>out.push({label,pass:!!pass,...(details===undefined?{}:{details})});
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const H=eval("("+load("p196_hash_utf8_function")+")");
 const c=load("literal22_native_CALLER"),base=load("literal22_native_BASE_CALLER"),ctx=load("literal22_native_CONTEXT331"),config=load("literal22_native_CONFIG_BOUND"),art=load("literal22_native_ARTIFACTS"),aliases=load("literal22_native_ALIASES").aliases;
 ck("caller-current-identity",H(load("literal22_native_CALLER_text")).sha256===load("literal22_native_CALLER_identity").sha256);
 ck("current-status",c.status==="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT");
 ck("branch-lane",c.branch===config.branch&&c.lane===config.lane);
 ck("one-target",eq(c.target_order,config.target_order)&&Object.keys(c.targets).length===1);
 ck("module-context",eq(c.modules,ctx.modules)&&Object.keys(c.modules).length===331&&c.verified_dependency_count===331);
 ck("file-count",Object.keys(c.files).length===843&&Object.keys(ctx.files).length===842);
 for(const[n,r]of Object.entries(base.modules))ck("old-caller-module:"+n,eq(c.modules[n],r));
 for(const[n,r]of Object.entries(base.files))ck("old-caller-file:"+n,eq(c.files[n],r));
 for(const[n,r]of Object.entries(base.public_files))ck("old-public-pin:"+n,eq(c.public_files[n],r));
 for(const[n,r]of Object.entries(ctx.files))ck("current-context-file:"+n,eq(c.files[n],r));
 for(const[path,r]of Object.entries(aliases))ck("original-alias:"+path,c.public_files[path]?.sha256===r.sha256&&c.public_files[path]?.bytes===r.bytes);
 for(const [name,r]of Object.entries(art))ck("new-artifact-pin:"+name,c.public_files[r.path]?.sha256===r.sha256&&c.public_files[r.path]?.bytes===r.bytes);
 ck("old-public-count",Object.keys(base.public_files).length===4568); ck("new-public-count",Object.keys(c.public_files).length===4735);
 for(const[k,v]of Object.entries(c.public_files))ck("safe-public-path:"+k,!k.startsWith("/")&&!k.split("/").includes("..")&&/^[0-9a-f]{64}$/.test(v.sha256)&&Number.isSafeInteger(v.bytes)&&v.bytes>=0);
 const module=c.target_order[0],t=c.targets[module],raw=load("literal22_ACTUAL_SOURCE_text"),imports=[...raw.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),prints=[...raw.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 ck("source-identity",H(raw).sha256===t.source_sha256&&H(raw).bytes===t.source_bytes&&t.source_blob===config.source.blob);
 ck("exact-imports",eq(imports,t.imports));ck("exact18selectors",prints.length===18&&eq(prints.map(n=>n.startsWith(t.audit_namespace+".")?n:t.audit_namespace+"."+n),t.endpoints));
 ck("target-new",!ctx.modules[module]); ck("target-relative-paths",t.source==="sources/"+module.replaceAll(".","/")+".lean"&&t.object==="lib/"+module.replaceAll(".","/")+".olean");
 ck("target-source-file",c.files[t.source]?.sha256===t.source_sha256&&c.files[t.source]?.bytes===t.source_bytes&&!c.files[t.object]);
 const reached=new Set();const visit=n=>{if(c.targets[n]){for(const x of c.targets[n].imports)if(x.startsWith("P196."))visit(x);return;}if(reached.has(n))return;if(!c.modules[n])throw Error("Missing import "+n);reached.add(n);for(const x of c.modules[n].imports)if(x.startsWith("P196."))visit(x);};visit(module);
 ck("sorted-closure184",reached.size===184&&eq([...reached].sort(),c.target_reachable_project_dependencies)&&c.target_reachable_project_dependency_count===184);
 for(const[n,r]of Object.entries(c.modules)){ck("import-closure:"+n,r.imports.every(x=>!x.startsWith("P196.")||!!c.modules[x]));for(const k of ["source","object"])ck("module-file:"+n+":"+k,c.files[r[k]]?.sha256===r[k+"_sha256"]);}
 ck("no-dependency-proofs",c.dependency_compilation_permitted===false&&c.dependency_replay_repeated===false&&c.main_mutation_permitted===false);
 ck("exact-helper",c.restoration_helper.sha256===load("literal22_native_WRAPPER_identity").sha256&&c.restoration_helper.path===config.package+"/restore_accepted331.py");
 ck("exact-gate",c.controller_sha256===load("literal22_native_GATE_identity").sha256);
 ck("exact-publisher",eq(c.publication_helper,base.publication_helper));
 ck("context-pin",c.accepted_context.sha256===load("literal22_native_CONTEXT331_identity").sha256);
 const cd=load("literal22_native_CALLER_DELTA"),J=eval("("+load("x07_apply_json_delta_helper")+")");
 ck("caller234operations",cd.operations.length===234);ck("caller-forward",eq(J(base,cd.operations,false),c));ck("caller-inverse",eq(J(c,cd.operations,true),base));
 const inverseText=(current,ops)=>{let text=current;for(const op of [...ops].reverse()){const pos=op.positions.map((p,i)=>p+i*(op.after.length-op.before.length));for(const p of [...pos].reverse()){if(text.slice(p,p+op.after.length)!==op.after)throw Error("Inverse mismatch "+op.name);text=text.slice(0,p)+op.before+text.slice(p+op.after.length);}}return text;};
 for(const[k,d,b]of [["WRAPPER",load("literal22_native_WRAPPER_DELTA"),"BASE_WRAPPER"],["WORKFLOW",load("literal22_native_WORKFLOW_DELTA"),"BASE_WORKFLOW"],...Object.entries(load("literal22_native_CONTROLLER_DELTA")).filter(([k])=>["gate","report","publisher"].includes(k)).map(([k,d])=>[k.toUpperCase(),d,"BASE_"+k.toUpperCase()])]){
  ck("text-inverse:"+k,inverseText(load("literal22_native_"+k+"_text"),d.operations)===load("literal22_native_"+b+"_text"));
 }
 const fn=(src,n)=>{const start=src.indexOf("def "+n+"(");if(start<0)return null;const tail=src.slice(start),next=tail.slice(1).search(/^def /m);return next<0?tail:tail.slice(0,next+1);};
 const gate=load("literal22_native_GATE_text"),bg=load("literal22_native_BASE_GATE_text");
 for(const n of load("literal22_native_CONTROLLER_DELTA").unchanged_gate_functions)ck("unchanged-proof-function:"+n,fn(gate,n)===fn(bg,n));
 ck("validate-plan-count-only",fn(gate,"validate_plan")===fn(bg,"validate_plan").replace("== 329","== 331"));
 const plan=load("literal22_native_COPY_PLAN_BOUND"),groups=plan.accepted_after326_groups;
 ck("copy5groups",groups.length===5&&eq(groups.slice(0,3),load("literal22_native_BASE_OLD_COPY_PLAN").groups));
 ck("copy5modules",groups.reduce((s,g)=>s+g.group.modules.length,0)===5);
 ck("current-output-distinct",groups.every(g=>g.group.original_output!==config.current_output));
 const wf=load("literal22_native_WORKFLOW_text");
 for(const sha of [load("literal22_native_CALLER_identity").sha256,load("literal22_native_REPORT_identity").sha256,load("literal22_native_PUBLISHER_identity").sha256,load("literal22_native_CONTROLLER_DELTA_identity").sha256])ck("workflow-pin:"+sha,wf.includes(sha));
 ck("workflow-single-push",wf.includes("branches: ["+config.branch+"]")&&wf.includes("cancel-in-progress: false")&&!wf.includes("workflow_dispatch:"));
 ck("limits-retained",wf.includes("ulimit -v 8388608")&&wf.includes('LEAN_NUM_THREADS: "1"'));
 ck("guard-absent",config.guard_state==="ABSENT"&&config.ref_actions===0);
 ck("source-binding203",load("literal22_native_SOURCE_BINDING").checks===203);
 return {schema:"p196-query22-literal-native-static-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",checks_count:out.length,checks:out,failures:out.filter(x=>!x.pass),source:config.source,counts:config.counts,caller:load("literal22_native_CALLER_identity"),prior_preorder_caller_draft_preserved:load("literal22_native_PREPARATION_REPAIR01_identity"),host_syntax:"UNAVAILABLE_NO_FRESH_AST_OR_YAML_CLAIM",activity:{helper_calls:0,compiler_calls:0,checker_calls:0,monitor_calls:0,formatter_calls:0,object_acquisitions:0,native_calls:0,ref_actions:0}};
}
