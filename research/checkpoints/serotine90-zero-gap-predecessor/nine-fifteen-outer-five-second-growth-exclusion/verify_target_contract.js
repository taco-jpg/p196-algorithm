// Static source/contract verifier. Supply readBlob(sha) returning an immutable UTF-8 Git blob.
// It never runs Python, Lean, Lake, any controller, a proof, or a finite census.
async function verify(readBlob) {
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


const pins={
  "baseline": "900d0c3118065dae376ef09aca01a44d25fcef19",
  "inventory": "b6466f30efe72eac06aa501504d8896c95038ee0",
  "constants": "bcf5a160a70fb00386b12ee91273a24274956710",
  "sourceContract": "b5523e1cf95c6aa231e710f0ed760f34959f9d7c",
  "registry": "f2be64e5a8374d42ce9c5471db4205a0fd569f74",
  "auditContract": "3676352b74e221807a0eae34301bae69ae50558e",
  "custody": "936a2be3411a128635040f32897f7d005fc74e7c",
  "journal": "6fbdfdfad96f0e70a5bffa95bba7f8f83e25a784",
  "actualAcceptance": "28ef5860e9406023fb0f691840f070b4604195c8"
};
const cache={}, checkedBlobs=[], checks=[];
async function read(pin){if(!(pin in cache)){const s=await readBlob(pin);if(typeof s!=="string"||git(s)!==pin)throw new Error("Git byte identity differs: "+pin);cache[pin]=s;checkedBlobs.push({git_blob:pin,utf8_bytes:bytes(s).length});}return cache[pin];}
function ok(name, condition, evidence){checks.push({name,pass:!!condition,evidence});if(!condition)throw new Error("Static check failed: "+name);}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const sorted=x=>[...x].sort();
const leaves=x=>x===null||typeof x!=="object"?[x]:Object.values(x).flatMap(leaves);
function resultOf(h){const st=[];let q=false,e=false;for(let i=0;i<h.length;i++){const c=h[i];if(q){if(e)e=false;else if(c==="\\")e=true;else if(c==='"')q=false;continue;}if(c==='"')q=true;else if("([{".includes(c))st.push(c);else if(")]}".includes(c))st.pop();else if(c===":"&&!st.length)return h.slice(i+1).trim();}throw new Error("Result delimiter absent");}
function binders(h){const t=h.replace(/^theorem\s+\S+/,""),out=[];let i=0;while(i<t.length){while(/\s/.test(t[i]??""))i++;if(t[i]===":")break;if(!"({[".includes(t[i]??""))throw new Error("Unexpected binder token "+t.slice(i,i+30));const open=t[i],stack=[open],start=i++;while(i<t.length&&stack.length){const ch=t[i++];if("({[".includes(ch))stack.push(ch);else if(")}]".includes(ch))stack.pop();}const inside=t.slice(start+1,i-1),colon=inside.indexOf(":");if(colon<0)throw new Error("Missing binder colon");if(open==="(")out.push(...inside.slice(0,colon).trim().split(/\s+/));}return out;}
function globals(s){const ms=[...s.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)],o={};for(let i=0;i<ms.length;i++){const end=ms[i+1]?.index??s.length;const v=s.slice(ms[i].index,end);o[ms[i][1]]=v;}return o;}
function functions(s){const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,ms[i+1]?.index??s.length)]));}
const base=await read(pins.baseline), inv=JSON.parse(await read(pins.inventory)), constText=await read(pins.constants);
const cg=globals(constText),k=Object.fromEntries(Object.entries(cg).map(([n,s])=>[n,JSON.parse(s.slice(s.indexOf(" = ")+3).trim())]));
const contract=JSON.parse(await read(pins.sourceContract)),registry=JSON.parse(await read(pins.registry)),audit=JSON.parse(await read(pins.auditContract)),custody=JSON.parse(await read(pins.custody)),journal=JSON.parse(await read(pins.journal)),acceptance=JSON.parse(await read(pins.actualAcceptance));
const bg=globals(base),oldKeys=JSON.parse(bg.APPLICATION_ACCEPTED_KEYS.slice(bg.APPLICATION_ACCEPTED_KEYS.indexOf(" = ")+3)), oldModules=JSON.parse(bg.APPLICATION_ACCEPTED_MODULES.slice(bg.APPLICATION_ACCEPTED_MODULES.indexOf(" = ")+3));
const rows=inv.fresh_topological,all=rows.flatMap(r=>r.selected_public_endpoints),modules=rows.map(r=>r.module),endpoints=all.map(r=>r.endpoint);
ok("Exact13 topological module sequence",same(k.APPLICATION_MODULES,modules)&&modules.length===13,new Set(modules).size);
ok("Exact20 selected endpoint sequence",same(k.APPLICATION_AUDITS,endpoints)&&new Set(endpoints).size===20,endpoints);
ok("Complete373 explicit arguments",same(Object.values(k.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),[12,23,22,26,0,30,12,21,23,26,0,28,12,19,12,27,28,28,12,12])&&all.reduce((n,r)=>n+r.explicit_arguments,0)===373,373);
ok("Standard import allowance unchanged",same(k.APPLICATION_STANDARD_IMPORTS,["Std","Lean"]),k.APPLICATION_STANDARD_IMPORTS);
const sourceRows=[],headerRows=[],sourceTexts={};
for(const row of rows){
 const src=await read(row.source),apiRaw=await read(row.api),aud=await read(row.full_imported_audit),api=JSON.parse(apiRaw);sourceTexts[row.module]=src;
 const im=[...src.matchAll(/^import\s+([^\n\r]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const pr=[...src.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(m=>m[1].includes(".")?m[1]:row.module+"."+m[1]);
 const expectedDeps=row.direct_imports.filter(x=>modules.includes(x));
 const srow={module:row.module,source_bytes:bytes(src).length,source_pin:row.source,api_pin:row.api,audit_pin:row.full_imported_audit,imports_exact:same(im,row.direct_imports)&&same(im,k.APPLICATION_IMPORTS[row.module]),source_prints_exact:same(pr,k.APPLICATION_SOURCE_AUDITS[row.module]),fresh_dependencies_exact:same(expectedDeps,k.APPLICATION_FRESH_DEPENDENCIES[row.module]),api_source_pin:leaves(api).includes(row.source),example_count:[...aud.matchAll(/^example(?:\s|:)/gm)].length};
 sourceRows.push(srow);
 for(const ep of row.selected_public_endpoints){
  const names=binders(ep.complete_public_type),example=ep.complete_public_type.replace(/^theorem\s+\S+/,"example");
  headerRows.push({endpoint:ep.endpoint,arguments:names.length,source_exact:src.split(ep.complete_public_type+" := by").length-1===1,api_exact:leaves(api).includes(ep.complete_public_type),imported_example_exact:aud.split(example+" := by").length-1===1,constant_exact:k.APPLICATION_PUBLIC_TYPES[ep.endpoint]===ep.complete_public_type,result_exact:k.APPLICATION_RESULT_TYPES[ep.endpoint]===resultOf(ep.complete_public_type),argument_order_exact:names.length===ep.explicit_arguments&&(!ep.ordered_arguments||same(names,ep.ordered_arguments))});
 }
}
ok("All39 original source/API/audit byte identities",sourceRows.length===13&&sourceRows.every(r=>r.source_bytes===rows.find(s=>s.module===r.module).source_utf8_bytes),sourceRows.map(r=>({module:r.module,source_bytes:r.source_bytes})));
ok("All13 direct source imports exact",sourceRows.every(r=>r.imports_exact),13);
ok("All13 source axiom declaration lists exact",sourceRows.every(r=>r.source_prints_exact),sourceRows.map(r=>({module:r.module,prints:k.APPLICATION_SOURCE_AUDITS[r.module]})));
ok("All13 selected API source bindings exact",sourceRows.every(r=>r.api_source_pin),13);
ok("All20 source headers byte exact",headerRows.every(r=>r.source_exact),20);
ok("All20 full API headers exact",headerRows.every(r=>r.api_exact),20);
ok("All20 imported example headers byte exact",headerRows.every(r=>r.imported_example_exact),20);
ok("All20 public header constants exact",headerRows.every(r=>r.constant_exact),20);
ok("All20 result types extracted without specialization",headerRows.every(r=>r.result_exact),20);
ok("All20 explicit binder orders retained",headerRows.every(r=>r.argument_order_exact),headerRows.map(r=>({endpoint:r.endpoint,arguments:r.arguments})));
ok("Thirteen full imported files contain exactly20 examples",sourceRows.every(r=>r.example_count===k.APPLICATION_ENDPOINTS[r.module].length)&&sourceRows.reduce((n,r)=>n+r.example_count,0)===20,sourceRows.map(r=>r.example_count));
ok("Fresh DAG derives from actual imports",sourceRows.every(r=>r.fresh_dependencies_exact)&&modules.every((m,i)=>k.APPLICATION_FRESH_DEPENDENCIES[m].every(d=>modules.indexOf(d)<i)),k.APPLICATION_FRESH_DEPENDENCIES);
const graph={...Object.fromEntries(inv.accepted_dependencies.map(r=>[r.module,r.direct_imports])),...k.APPLICATION_IMPORTS},seen=new Set(),todo=[...modules];
while(todo.length){const m=todo.pop();if(seen.has(m)||k.APPLICATION_STANDARD_IMPORTS.includes(m))continue;if(!graph[m])throw new Error("Unresolved module "+m);seen.add(m);todo.push(...graph[m]);}
const imported=[...seen].filter(x=>!modules.includes(x));
ok("Actual closure is13 fresh plus29 accepted",seen.size===42&&imported.length===29&&same(sorted(imported),sorted(k.APPLICATION_IMPORTED_MODULES)),{total:seen.size,imported:imported.length});
const missing=imported.filter(m=>!oldModules.includes(m)),missingSorted=sorted(custody.rows.map(r=>r.module));
ok("Preserved34 map covers25 imports and misses exact4",oldModules.length===34&&missing.length===4&&imported.filter(m=>oldModules.includes(m)).length===25&&same(sorted(missing),missingSorted),missingSorted);
ok("Covered25 accepted keys use original map",imported.filter(m=>oldModules.includes(m)).every(m=>k.APPLICATION_IMPORTED_KEYS[m]===oldKeys[m]),25);
ok("Four additional accepted keys cite saved actual1359 acceptance",custody.rows.every(r=>r.key===(acceptance.fresh_replay_keys[r.module]??acceptance.imported_module_keys[r.module])&&k.APPLICATION_IMPORTED_KEYS[r.module]===r.key),custody.rows.map(r=>({module:r.module,key:r.key})));
ok("Additional custody is explicitly uncomposed",contract.status==="FRESH_TARGET_ONLY_FOUR_ACCEPTED_ADMISSIONS_PENDING"&&contract.counts.composed_restored_scope===null&&contract.counts.additional_accepted_admissions_required===4,contract.counts);
ok("Historical live ledger and absence map are unchanged",contract.genuine_current_live_ledger_bytes===6535&&contract.historical_foundation_only_absence_map_changed===false,6535);
const reg=registry[k.APPLICATION_PROJECT];
ok("Registry owner is exact target project",same(Object.keys(registry),[k.APPLICATION_PROJECT])&&reg.id===k.APPLICATION_PROJECT,k.APPLICATION_PROJECT);
ok("Registry roots/modules are exact13",same(reg.roots,modules)&&same(reg.modules,modules),13);
ok("Registry endpoint ownership is exact20",same(reg.endpoints,endpoints)&&same(reg.endpoint_modules,Object.fromEntries(rows.flatMap(r=>r.selected_public_endpoints.map(e=>[e.endpoint,r.module])))),20);
ok("Imported audit path/hash/order contract exact",same(audit.inputs,k.APPLICATION_IMPORTED_AUDIT_INPUTS)&&audit.inputs.every((r,i)=>r.module===rows[i].module&&r.git_blob===rows[i].full_imported_audit&&r.path===k.APPLICATION_PACKET+"/imported_audits/"+r.module.split(".").at(-1)+".lean.txt"),13);
ok("Complete header boundary rejects the known prefix collision",audit.header_match_rule.substring_only_test_rejected===true&&audit.header_match_rule.regression.length===1&&audit.header_match_rule.regression[0].rawSubstringCount===2&&audit.header_match_rule.regression[0].completeHeaderAndProofDelimiterCount===1,audit.header_match_rule.regression);
ok("Audit totals and explicit ordered373 contract exact",audit.total_files===13&&audit.total_examples===20&&audit.argument_total===373&&same(audit.argument_counts,Object.values(k.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)),audit.argument_counts);
ok("Resource contract retains restore/native/memory and changes imported budget only",same(contract.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,virtual_memory_kib:8388608,lean_num_threads:1,prospective_job_minutes:60}),contract.resource_limits);
const support=inv.additional_public_support[0],geom=rows.find(r=>r.module.endsWith(".ZeroGapNineFifteenFiveRowGeometry"));
ok("Required public21 helper retains complete header",support.explicit_arguments===21&&sourceTexts[geom.module].split(support.full_public_type).length-1===1&&!sourceTexts[geom.module].includes("private "+support.full_public_type),support.qualified);
ok("Public21 helper remains outside selected20 audits",!endpoints.includes(support.qualified)&&!k.APPLICATION_SOURCE_AUDITS[geom.module].includes(support.qualified),support.qualified);
const oldFresh=JSON.parse(bg.APPLICATION_MODULES.slice(bg.APPLICATION_MODULES.indexOf(" = ")+3));
ok("No current seven-source root imported",oldFresh.every(m=>!seen.has(m)),oldFresh);
ok("No positive control added to fresh13",modules.every(m=>!m.endsWith("Control")),modules.length);
let forward=base;
for(const st of journal.stages){ok("Literal stage "+st.stage+" "+st.name,git(forward)===st.before_git_blob&&forward.slice(st.offset_utf16,st.offset_utf16+st.before.length)===st.before&&st.occurrences===1,st.name);forward=forward.slice(0,st.offset_utf16)+st.after+forward.slice(st.offset_utf16+st.before.length);if(git(forward)!==st.after_git_blob)throw new Error("Stage output differs "+st.name);}
ok("Complete18-stage forward overlay identity",journal.stages.length===18&&git(forward)===journal.target_overlay.computed_git_blob,journal.target_overlay.computed_git_blob);
let inverse=forward;for(const st of journal.stages.slice().reverse()){if(inverse.slice(st.offset_utf16,st.offset_utf16+st.after.length)!==st.after)throw new Error("Inverse location differs");inverse=inverse.slice(0,st.offset_utf16)+st.before+inverse.slice(st.offset_utf16+st.after.length);}
ok("Whole inverse recovers exact900d source",inverse===base,pins.baseline);
const bf=functions(base),ff=functions(forward);
ok("All47 existing function bodies remain byte exact",Object.keys(bf).length===47&&same(Object.keys(bf),Object.keys(ff))&&Object.entries(bf).every(([n,s])=>ff[n]===s),47);
const fg=globals(forward);
ok("Historical producer/custody globals remain byte exact",journal.unchanged_historical_globals.every(n=>bg[n]===fg[n]),journal.unchanged_historical_globals);
ok("No runnable composed controller or base claimed",journal.target_overlay.stored_as_executable_controller===false&&contract.base_commit===null&&contract.controller_or_native_execution===false,journal.status);
return {schema:"p196-thirteen-source-target-contract-static-checks-v1",status:"PASS_TARGET_CONTRACT_ONLY_ADMISSION_PENDING",checks,pass:checks.length,fail:0,checked_blobs:checkedBlobs,source_rows:sourceRows,header_rows:headerRows,scope:contract.counts,actions:{controller_execution:0,lean_or_lake_execution:0,proof_or_census_execution:0,provider_log_or_archive_acquisition:0,ref_or_workflow_mutation:0}};
}
