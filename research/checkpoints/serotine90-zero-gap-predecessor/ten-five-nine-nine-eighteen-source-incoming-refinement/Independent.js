"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}


function verifyEighteenTargetLayer(a) {
 const checks=[],details={};
 const check=(name,ok,data={})=>{if(!ok)throw Error(name+": "+JSON.stringify(data));checks.push({name,status:"PASS",...data});};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const objectEqual=(a,b)=>{const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));};
 const c=JSON.parse(a.contract),inv=JSON.parse(a.inventory),types=JSON.parse(a.fulltypes),lit=JSON.parse(a.literalTypes),aud=JSON.parse(a.auditBodies),cl=JSON.parse(a.closure),d=JSON.parse(a.targetInverse);
 const modules=c.source_inventory.map(x=>x.module),all=c.source_inventory.flatMap(x=>x.endpoints),ends=all.map(x=>x.qualified);
 const cs={};for(const line of a.constants.split("\n")){const m=/^([A-Z][A-Z_0-9]*)\s*=/.exec(line);if(m)cs[m[1]]=literalAssignment(a.constants,m[1]);}
 check("Exact eighteen ordered modules",equal(cs.APPLICATION_MODULES,modules)&&modules.length===18&&new Set(modules).size===18);
 check("Exact29 ordered endpoints and321 explicit arguments",all.length===29&&all.reduce((n,e)=>n+e.arity,0)===321&&equal(c.ordered_argument_counts,all.map(x=>x.arity))&&equal(cs.APPLICATION_AUDITS,ends));
 check("Only the distinct eighteen-source registry",equal(Object.keys(JSON.parse(a.registry)),[c.project]));
 const reg=JSON.parse(a.registry)[c.project];
 check("Exact registry roots and endpoint owners",equal(reg.roots,modules)&&equal(reg.modules,modules)&&equal(reg.endpoints,ends)&&objectEqual(reg.endpoint_modules,Object.fromEntries(c.source_inventory.flatMap(x=>x.endpoints.map(e=>[e.qualified,x.module])))));
 check("Distinct packet and runtime with baseNULL",cs.APPLICATION_PACKET===c.packet&&cs.APPLICATION_RUNTIME===c.runtime&&cs.APPLICATION_PROJECT===c.project&&cs.APPLICATION_WORKFLOW===c.workflow&&!c.packet.includes("combined-incoming")&&c.base_commit===null);
 check("Exact target source pin map",objectEqual(cs.APPLICATION_BLOBS,Object.fromEntries(c.source_inventory.map(x=>[x.module,x.source_git_blob]))));
 check("Complete literal header result and arity maps",objectEqual(cs.APPLICATION_PUBLIC_TYPES,Object.fromEntries(all.map(e=>[e.qualified,e.header])))&&objectEqual(cs.APPLICATION_RESULT_TYPES,Object.fromEntries(all.map(e=>[e.qualified,e.result])))&&objectEqual(cs.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,Object.fromEntries(all.map(e=>[e.qualified,e.arity]))));
 check("Full types snapshot29 and321",equal(types.ordered_modules,modules)&&equal(types.ordered_endpoints,ends)&&types.total_explicit_arguments===321&&objectEqual(types.full_public_types,cs.APPLICATION_PUBLIC_TYPES)&&objectEqual(types.full_result_types,cs.APPLICATION_RESULT_TYPES)&&objectEqual(types.explicit_argument_counts,cs.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)&&types.public_source_or_audit_edits===0);
 const proofSources=[],auditSources=[],orderErrors=[];

 for(const x of c.source_inventory){
  const source=a.sources[x.module],record=aud.records.find(r=>r.module===x.module),i=modules.indexOf(x.module);
  if(git(source)!==x.source_git_blob||utf8(source).length!==x.source_utf8_bytes)throw Error("Source identity "+x.module);
  const imports=[...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  if(!equal(imports,x.direct_imports)||!equal(imports,cs.APPLICATION_IMPORTS[x.module]))throw Error("Direct imports "+x.module);
  const fresh=imports.filter(m=>modules.includes(m));
  if(!equal(fresh,cs.APPLICATION_FRESH_DEPENDENCIES[x.module]))throw Error("Fresh DAG "+x.module);
  for(const dep of fresh)if(modules.indexOf(dep)>=i)orderErrors.push([x.module,dep]);
  const prints=[...source.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1].includes(".")?m[1]:x.module+"."+m[1]);
  if(!equal(prints,cs.APPLICATION_SOURCE_AUDITS[x.module])||!equal(x.endpoints.map(e=>e.qualified),cs.APPLICATION_ENDPOINTS[x.module]))throw Error("Print/audit map "+x.module);
  if(git(record.source)!==x.full_audit.git_blob||utf8(record.source).length!==x.full_audit.utf8_bytes)throw Error("Audit identity "+x.module);
  if([...record.source.matchAll(/^example(?:\s|:)/gm)].length!==x.endpoints.length)throw Error("Example count "+x.module);
  if(!record.source.startsWith("import "+x.module+"\n"))throw Error("Imported module "+x.module);
  for(const e of x.endpoints){
   if(!source.includes(e.header+" := by"))throw Error("Actual source boundary "+e.qualified);
   const example=e.header.replace(/^theorem\s+\S+/,"example");
   if(!record.source.includes(example+" := by"))throw Error("Imported full type "+e.qualified);
   const call="exact "+e.qualified+(e.args.length?" "+e.args.join(" "):"");
   const shortCall="exact "+e.name+(e.args.length?" "+e.args.join(" "):"");
   const flat=record.source.replace(/\s+/g," ");
   if(!flat.includes(call)&&!(record.source.includes("open "+x.module+"\n")&&flat.includes(shortCall)))throw Error("Imported application "+e.qualified);
   if(e.arity!==e.args.length)throw Error("Arguments "+e.qualified);
  }
  const input=cs.APPLICATION_IMPORTED_AUDIT_INPUTS[i];
  if(input.module!==x.module||input.path!==x.full_audit.path||input.git_blob!==x.full_audit.git_blob||!equal(input.endpoints,x.endpoints.map(e=>e.qualified))||!equal(input.explicit_arguments,x.endpoints.map(e=>e.arity)))throw Error("Imported receipt map "+x.module);
  proofSources.push({module:x.module,source:x.source_git_blob,imports,prints:prints.length,endpoints:x.endpoints.length});
  auditSources.push({module:x.module,git_blob:record.git_blob,bytes:utf8(record.source).length,arity:x.endpoints.map(e=>e.arity)});
 }
 check("All18 actual sources and18 actual audit identities match",proofSources.length===18&&auditSources.length===18,{sources:18,audit_files:18});
 check("All29 source and imported complete literal boundaries",true,{source_delimiter:"header + ' := by'",full_examples:29,explicit_arguments:321});
 check("All actual applications retain argument order",true,{full_applications:29,closed_zero_argument:all.filter(e=>e.arity===0).map(e=>e.qualified)});
 check("Exact distinct source-print map",true,{ordered_counts:proofSources.map(x=>x.prints),total:proofSources.reduce((n,x)=>n+x.prints,0)});
 check("Target ordering respects actual imports",orderErrors.length===0,{orderErrors});
 check("All support definition literals match selected source",lit.full_support_definitions.every(x=>a.sources[x.module].includes(x.definition)),{definitions:lit.full_support_definitions.length});
 const projected=inv.source_inventory.map(x=>{const y=JSON.parse(JSON.stringify(x));y.source_checkpoint_path=y.source_checkpoint_path.replace(inv.target_packet,c.packet);y.full_audit.path=y.full_audit.path.replace(inv.target_packet,c.packet);return y;});
 check("Inventory adaptation changes only checkpoint prefix",equal(projected,c.source_inventory));
 check("Literal inventory maps are preserved",objectEqual(lit.public_types,Object.fromEntries(c.source_inventory.map(x=>[x.module,x.endpoints.map(e=>e.header)])))&&objectEqual(lit.result_types,Object.fromEntries(c.source_inventory.map(x=>[x.module,x.endpoints.map(e=>e.result)])))&&objectEqual(lit.explicit_argument_counts,Object.fromEntries(c.source_inventory.map(x=>[x.module,x.endpoints.map(e=>e.arity)]))));

 const nodes=cl.source_nodes,sourceMap=Object.fromEntries(nodes.map(n=>[n.module,n]));
 for(const n of nodes){
  const s=a.sources[n.module];
  if(git(s)!==n.source_git_blob||utf8(s).length!==n.source_utf8_bytes)throw Error("Closure source "+n.module);
  const im=[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  if(!equal(im,n.direct_imports))throw Error("Closure imports "+n.module);
 }
 const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);const node=sourceMap[m];if(!node)throw Error("Missing closure node "+m);for(const dep of node.direct_imports)if(dep.startsWith("P196."))visit(dep);}
 modules.forEach(visit);
 const old=[...reached].filter(x=>!modules.includes(x)).sort();
 check("Recursive project closure21 with exactly3 old imports",reached.size===21&&old.length===3&&equal(old,cs.APPLICATION_IMPORTED_MODULES.slice().sort())&&equal(old,cl.actual_old_imports.slice().sort()),{actual_old:old,total_project_nodes:reached.size});
 const reuse=c.source_inventory.filter(x=>x.compiled_reuse);
 check("Only three original223 complete compiled sets reused",equal(reuse.map(x=>x.source_git_blob),["3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463","51674ac49fd926b3cdd62649a6c601e46b3fb310","953e2a9c29e662ca596912aa62629669be44cda3"])&&c.source_inventory.every(x=>x.current_build_required===!x.compiled_reuse)&&c.source_inventory.every(x=>x.first_kernel_replay==="PENDING"&&x.native_acceptance===false));
 check("Reused DAG depends only on old or earlier reused sources",reuse.every(x=>x.direct_imports.every(m=>old.includes(m)||reuse.some(y=>y.module===m))));
 check("Exact45/315/316/24 plus21 reuse and336/441 epochs",c.scope.old_restored_modules===45&&c.scope.old_products===315&&c.scope.old_owners===24&&c.scope.old_installed_files_including_ledger===316&&c.scope.prior_compiled_modules===3&&c.scope.remaining_builds===15&&c.scope.first_kernel_replays===18&&c.scope.reused_pending_products===21&&c.scope.protected_products_before_build===315+21&&c.scope.final_products===315+18*7&&c.scope.retained_old_not_imported_modules===42);
 let stages=0,positions=0;const pairs=[];
 for(const f of d.files){
  if(git(f.baseline)!==f.before_git_blob||git(f.selected)!==f.after_git_blob||utf8(f.baseline).length!==f.before_utf8_bytes||utf8(f.selected).length!==f.after_utf8_bytes)throw Error("Inverse file identity "+f.name);
  let s=f.baseline;
  for(const st of f.stages){
   if(git(s)!==st.before_git_blob||st.positions.length!==st.occurrences)throw Error("Forward stage "+st.label);
   let count=0,at=0;while((at=s.indexOf(st.old,at))>=0){count++;at+=st.old.length;}
   if(count!==st.occurrences)throw Error("Occurrence count "+st.label);
   for(const pos of st.positions.slice().sort((a,b)=>b-a)){if(s.slice(pos,pos+st.old.length)!==st.old)throw Error("Forward position "+st.label);s=s.slice(0,pos)+st.new+s.slice(pos+st.old.length);}
   if(git(s)!==st.after_git_blob)throw Error("Forward result "+st.label);
   stages++;positions+=st.positions.length;
  }
  if(s!==f.selected)throw Error("Forward whole "+f.name);
  for(const st of f.stages.slice().reverse()){
   const ps=st.positions.map((pos,i)=>pos+i*(st.new.length-st.old.length));
   for(const pos of ps.slice().sort((a,b)=>b-a)){if(s.slice(pos,pos+st.new.length)!==st.new)throw Error("Reverse position "+st.label);s=s.slice(0,pos)+st.old+s.slice(pos+st.new.length);}
   if(git(s)!==st.before_git_blob)throw Error("Reverse result "+st.label);
  }
  if(s!==f.baseline)throw Error("Reverse whole "+f.name);
  if((f.name==="target_constants.py"?a.constants:a.registry)!==f.selected)throw Error("Selected published body "+f.name);
  pairs.push({name:f.name,before:f.before_git_blob,after:f.after_git_blob,stages:f.stages.length});
 }
 check("All17 stages and two complete forward reverse byte inverses",stages===17,{stages,positions,pairs});
 check("Full types created body exact",d.created_full_types.text===a.fulltypes&&git(a.fulltypes)===d.created_full_types.git_blob);
 check("Unchanged declared resource budgets",c.resources.restore_wall_seconds===300&&c.resources.native_wall_seconds===1800&&c.resources.native_cpu_seconds===1800&&c.resources.virtual_memory_kib===8388608&&c.resources.imported_audit_wall_seconds===900&&c.resources.audit_file_wall_seconds===60&&c.resources.lean_num_threads===1&&c.resources.workflow_timeout_minutes===60);
 check("Host explicitly incomplete with runtime pins unbound",Object.values(c.current_runtime_files).every(v=>v===null)&&c.base_commit===null&&c.actions.provider===0&&c.actions.archive===0&&c.actions.native===0&&c.actions.ref===0);
 details.sources=proofSources;details.audits=auditSources;details.inverse={stages,positions,pairs};details.scope=c.scope;
 return {schema:"p196-eighteen-target-layer-independent-review-v1",status:"PASS_SOURCE_ONLY_HOST_INCOMPLETE",checks,check_count:checks.length,details,qualification:"No controller, Python, Lean, native, provider or archive execution. Product identities and current original223 admission remain runtime obligations for the later frozen host."};
}

function pythonFunctions(s) {
  const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],at:m.index}));
  const out={};for(let i=0;i<ms.length;i++){let end=i+1<ms.length?ms[i+1].at:s.length;const guard=s.indexOf('\nif __name__',ms[i].at);if(guard>=0&&guard<end)end=guard;out[ms[i].name]=s.slice(ms[i].at,end).trimEnd();}
  return out;
}
function sortedJSON(x) {
  if(Array.isArray(x))return "["+x.map(sortedJSON).join(",")+"]";
  if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+sortedJSON(x[k])).join(",")+"}";
  return JSON.stringify(x);
}
function verifyEighteenHost(a, complete=true) {
  const checks=[],details={};
  const check=(name,ok,evidence={})=>{if(!ok)throw Error(name+": "+JSON.stringify(evidence));checks.push({name,status:"PASS",...evidence});};
  const eq=(x,y)=>sortedJSON(x)===sortedJSON(y),exact=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const s=k=>a.files[k].text, pin=k=>a.files[k].pin;
  const has=(body,...parts)=>parts.every(p=>body.includes(p));
  const target=verifyEighteenTargetLayer(a.target);
  check("Independent target-layer24 and actual21-source closure",target.status==="PASS_SOURCE_ONLY_HOST_INCOMPLETE"&&target.check_count===24,{target_checks:target.check_count,scope:target.details.scope});
  const identities=Object.entries(a.files).map(([name,f])=>({name,git_blob:git(f.text),bytes:utf8(f.text).length,declared_git_blob:f.pin}));
  check("All selected source and authority text identities",identities.every(r=>r.git_blob===r.declared_git_blob),{files:identities});
  const spec=JSON.parse(s("spec")), oldSpec=literalAssignment(s("historical215Admission"),"SPEC");
  const cf=pythonFunctions(s("core")), bf=pythonFunctions(s("coreBaseline")), af=pythonFunctions(s("admission")), hf=pythonFunctions(s("historical215Admission")), rf=pythonFunctions(s("runner")), orf=pythonFunctions(s("historical223Runner"));
  const m=JSON.parse(s("manifest")), bm=JSON.parse(s("manifestBaseline"));
  const c={};for(const k of ["APPLICATION_PACKET","APPLICATION_RUNTIME","APPLICATION_PROJECT","APPLICATION_WORKFLOW","APPLICATION_SUCCESS","APPLICATION_MODULES","APPLICATION_BLOBS","APPLICATION_IMPORTS","APPLICATION_ENDPOINTS","APPLICATION_AUDITS","APPLICATION_SOURCE_AUDITS","APPLICATION_STANDARD_IMPORTS","APPLICATION_FRESH_DEPENDENCIES","APPLICATION_PUBLIC_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_RESULT_TYPES","APPLICATION_IMPORTED_MODULES","APPLICATION_IMPORTED_AUDIT_INPUTS"])c[k]=literalAssignment(s("constants"),k);
  check("Embedded admission SPEC equals separate published spec",eq(literalAssignment(s("admission"),"SPEC"),spec));
  check("Unchanged seventeen CORE functions",Object.keys(cf).length===20&&Object.keys(bf).length===20&&Object.keys(cf).filter(n=>cf[n]===bf[n]).length===17&&exact(Object.keys(cf).filter(n=>cf[n]!==bf[n]).sort(),["expected_manifest","main","require_application_target_pins"]),{changed:Object.keys(cf).filter(n=>cf[n]!==bf[n])});
  const beforeContext=b=>b.slice(b.indexOf("        else:"),b.indexOf('        state["acquisition_carrier"]'));
  check("Original same-process context boundary byte-exact",beforeContext(cf.main)===beforeContext(bf.main)&&has(cf.main,'verified_context["current"].main is main','verified_context["manifest_raw"] == manifest_raw','verified_context["pinned_admission_git_blob"]','admission.SPEC["current_core"]["git_blob"] == git_blob(runner_raw)','bundle["checkout"] == root','bundle["inner211"] == carrier','len(selected) == 45','validated["ledger_raw"] == parent["ledger_raw"]'));
  const expected=JSON.parse(JSON.stringify(bm));
  expected.targets=c.APPLICATION_MODULES.map(module=>({module,source_path:"lean/"+module.replaceAll(".","/")+".lean",source_git_blob:c.APPLICATION_BLOBS[module],source_checkpoint_path:c.APPLICATION_PACKET+"/"+module.split(".").at(-1)+".lean.txt",imports:c.APPLICATION_IMPORTS[module],endpoints:c.APPLICATION_ENDPOINTS[module]}));
  Object.assign(expected,{registry_path:"lean/registry.d/"+c.APPLICATION_PROJECT+".json",registry_key:c.APPLICATION_PROJECT,workflow_path:c.APPLICATION_WORKFLOW,endpoints:c.APPLICATION_AUDITS,imported_audit_inputs:c.APPLICATION_IMPORTED_AUDIT_INPUTS,audit_explicit_argument_counts:c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:c.APPLICATION_PUBLIC_TYPES,audit_result_types:c.APPLICATION_RESULT_TYPES,source_audit_declarations:c.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:c.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:c.APPLICATION_FRESH_DEPENDENCIES,expected_fresh_modules:18,expected_fresh_replays:18,expected_audited_endpoints:29,source_peer_indexes:[...literalAssignment(s("core"),"SOURCE_PEER_INDEXES"),literalAssignment(s("core"),"SOURCE_REPAIR_PEER")],restorer_source_git_blob:pin("core")});
  const oldTargetPath=Object.keys(expected.authority_helper_blobs).find(k=>k.endsWith("/target_constants.py")&&expected.authority_helper_blobs[k]===literalAssignment(s("coreBaseline"),"TARGET_CONSTANTS_BLOB"));
  if(!oldTargetPath)throw Error("Baseline target helper locator");
  delete expected.authority_helper_blobs[oldTargetPath];expected.authority_helper_blobs[c.APPLICATION_PACKET+"/target_constants.py"]=pin("constants");
  check("Complete39-field NULL manifest reconstructed without Python",Object.keys(m).length===39&&eq(m,expected)&&m.base_commit===null,{changed:Object.keys(m).filter(k=>!eq(m[k],bm[k])),unchanged:Object.keys(m).filter(k=>eq(m[k],bm[k]))});
  check("CORE exact target126 absence and old315 restoration scope",has(cf.main,'len(target_products) == 126','not safe_path(root, name).exists()','len(install) == 315','install[LEDGER] = original_ledger_raw','len(install) == 316','all(m not in original_ledger for m in APPLICATION_MODULES)'));
  check("Historical215,211,208 authority values and218 transport unchanged",eq(spec.original218,oldSpec.future_carrier)&&eq(spec.original215,oldSpec.original215)&&eq(spec.original211,oldSpec.original211)&&eq(spec.original208,oldSpec.original208));
  check("Seven inherited admission utilities unchanged",["require","git_blob","_valid_pin","_load_exact","load_reader_authority","_read_bound_directory","report_projection"].every(n=>af[n]===hf[n]),{unchanged:["require","git_blob","_valid_pin","_load_exact","load_reader_authority","_read_bound_directory","report_projection"]});
  check("Actual223 carrier immutable metadata and no fabricated native success",spec.future_carrier.source_commit==="9925838a716b3d5154344f5681b5e842a964b348"&&spec.future_carrier.run_id===51917189506&&spec.future_carrier.job_id===160515730305&&spec.future_carrier.run_attempt===1&&spec.future_carrier.artifact.id===17901211101&&spec.future_carrier.artifact.bytes===1681770143&&spec.future_carrier.artifact.sha256==="071f4246dfebf0222e761b359151d7c354f2b60ab1ae1f64e6c7e64364658112"&&spec.future_carrier.expected_bound_payloads===20983&&spec.future_carrier.native_outcomes_required===false);
  check("Full223 inventory and every raw receipt authenticated before parse",has(af._read_bound_directory,'t.check_pin(raw, p["binding_pin"]','disk == set(files) | {"artifact-bindings.json"}','not path.is_symlink()','t._c.stream_record(t.safe_path(directory, name)) == pin','for name, pin in p["raw_receipt_pins"].items()','t.check_pin(t.regular_bytes(directory, name), pin'));
  check("Complete nested218 authority reused through unchanged historical215 validator",has(af.read_future_carrier,'historical.SPEC["future_carrier"] == SPEC["original218"]','historical.read_future_carrier(','historical.load_original215_core(nested)','historical.validate_original215(nested, historical_core)','nested["carrier_binding"]["files"]','len(prior["selected_products"]) == 14','prior["ledger_raw"] == t.regular_bytes(directory, t.LEDGER)'));
  const keys=(body,start)=>{const p=body.indexOf(start),x=body.slice(p);return [...x.matchAll(/^\s{8}"([^"]+)"\s*:/gm)].map(m=>m[1]);};
  const prepStart=af.validate_original223_prefix.indexOf("    expected_preparation = {"),prepEnd=af.validate_original223_prefix.indexOf("    require(prepared");
  const historicalPrepKeys=[...orf.expected_preparation.matchAll(/^\s{8}"([^"]+)"\s*:/gm)].map(x=>x[1]);
  const newPrepKeys=[...af.validate_original223_prefix.slice(prepStart,prepEnd).matchAll(/^\s{8}"([^"]+)"\s*:/gm)].map(x=>x[1]);
  check("Historical original223 preparation fields match its actual producer",exact(newPrepKeys,historicalPrepKeys)&&has(af.validate_original223_prefix,'"first_replays_pending": 10, "full_source_audits_pending": 15','"compiled_pending_modules": 2, "compiled_pending_products": 14','"original_admission": prior["receipt"]','"future_carrier": SPEC["original218"]','prepared == expected_preparation'));
  check("Original223 top-level14 objects equal genuine original215 objects",has(af.validate_original223_prefix,'len(pending) == 14','set(pending) == set(prior["selected_products"])','raw == prior["selected_products"][name]','old._c.check_fingerprint(old._t, raw, fingerprint, name)','"historical_after329_stats_claimed": False','"historical_first_replays_or_audit_acceptance_claimed": False'));
  check("Historical329 snapshot and before-only result remain distinct",has(af.validate_original223_prefix,'"EXACT329_FINGERPRINTS_BEFORE_NATIVE"','"ORIGINAL329_PRESERVATION_PASSED_BEFORE"','"final_new_module_keys": {}, "final_product_records": {}','"historical_original215_after329_claimed": False')&&has(hf.snapshot_preservation,'"EXACT329_FINGERPRINTS_BEFORE_NATIVE"','"historical_original215_after329_claimed": False'));
  const unknown=spec.report_review;
  check("Unobserved raw report and21 product identities explicitly unresolved",unknown.full_raw_body_reviewed===false&&unknown.observed_projection===null&&unknown.review_git_blob===null&&Object.keys(unknown.selected_product_records).length===21&&Object.values(unknown.selected_product_records).every(x=>x===null)&&Object.keys(unknown.original_pending_module_keys).length===3&&Object.values(unknown.original_pending_module_keys).every(x=>x===null));
  check("Pinned831884-byte failed report strictly validated at required intake",unknown.raw_report_pin.bytes===831884&&unknown.raw_report_pin.computed_git_blob==="ed218cf939dc601c3ec840ef2ee68fa2f8555072"&&has(af.validate_original223,'old.check_pin(report_raw, SPEC["report_review"]["raw_report_pin"]','report = old.parse_json(report_raw','failed = validate_original223_report(old, directory, report)')&&has(af.validate_original223_report,'set(phases) == {"rules", "build"}','phases["build"] == reviewed["known_build_phase"]','report["errors"] == ["lake build failed"]','and not report.get("endpoint_audits")','"original_first_replays": 0','"earlier_diagnostics_reconstructed": False'));
  const allOriginal=spec.original_modules.flatMap(module=>{const stem="lean/.lake/build/lib/lean/"+module.replaceAll(".","/");return [stem+".olean",stem+".olean.hash",stem+".ilean",stem+".ilean.hash",stem+".trace","lean/.lake/build/ir/"+module.replaceAll(".","/")+".c","lean/.lake/build/ir/"+module.replaceAll(".","/")+".c.hash"];});
  const partition=[...spec.selected_product_paths,...spec.rejected_partial_product_paths,...spec.missing_original_products];
  check("Exact original70 partition selected21 rejected2 missing47",spec.original_modules.length===10&&spec.selected_product_paths.length===21&&spec.rejected_partial_product_paths.length===2&&spec.missing_original_products.length===47&&spec.missing_original_receipts.length===3&&new Set(partition).size===70&&eq([...partition].sort(),[...allOriginal].sort())&&spec.rejected_partial_product_paths.every(x=>x.endsWith(".ilean")));
  check("Selected three complete sources and imports unchanged",spec.selected_modules.length===3&&spec.selected_modules.every(m=>spec.current_source_blobs[m]===spec.original_source_blobs[m])&&has(af.validate_original223,'pending_keys[module] = old.replay_key(products[stem + ".olean"], products[stem + ".trace"])','pending_keys[module] == key','len(products) == 21 and len(pending_keys) == 3','all(module not in parent["ledger"] for module in SPEC["modules"])'));
  check("Current exact18 scope derived independently from constants",exact(spec.modules,c.APPLICATION_MODULES)&&eq(spec.current_source_blobs,c.APPLICATION_BLOBS)&&eq(spec.current_imports,c.APPLICATION_IMPORTS)&&spec.modules.length===18&&c.APPLICATION_AUDITS.length===29&&Object.values(c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((x,y)=>x+y,0)===321&&c.APPLICATION_IMPORTED_MODULES.length===3);
  check("Both ledger phases explicit and genuine baseline retained",has(af.check_current_restore,'after_native=False','if not after_native:','ledger_raw == validated["ledger_raw"]','current_ledger == {**validated["ledger"], **new_keys}','len(new_keys) == 18','validated["receipt"]["original_pending_module_keys"].items()'));
  check("Current315 byte and stat preservation and source guards complete",has(af.check_current_restore,'len(current_intake["installed_dependency_fingerprints"]) == 315','old.installed_file_fingerprint(root, name) == fingerprint','validated["original_install_records"][name]','required <= set(protected)','not current.safe_path(root, name).exists()','current.require_application_audit_contract(current_manifest, module, raw)'));
  check("Copy plan permits only21 original products and no source or ledger write",has(af.validate_copy_plan,'len(validated["selected_products"]) == 21','old.LEDGER not in validated["selected_products"]','"ledger_write_permitted": False','"source_write_permitted": False','not (set(validated["selected_products"]) & set(SPEC["rejected_partial_product_paths"]))'));
  check("New336 snapshot and105 absent products kept separate from historical329",has(af.snapshot_preservation,'len(pending) == 21','len(remaining) == 105','"EXACT336_FINGERPRINTS_BEFORE_NATIVE"','"historical_original223_after336_claimed": False'));
  check("All336 pre-native and441 post-native evidence required",has(af.validate_preservation,'len(accepted) == 315 and len(pending) == 21','len(final_products) == 441','for module in SPEC["modules"]}','set(final) == set(baseline) | set(new_keys)','new_keys[module] == key'));
  check("Canonical18 FIRST,29 full source audits,321 args and exact source hashes",has(af.validate_canonical_completion,'replay["module_count"] == replay["requested_replay_count"] == 18','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','report["phases"]["axioms"]["endpoint_entries_checked"] == 29','"explicit_arguments": 321','for module in SPEC["modules"] + current.APPLICATION_IMPORTED_MODULES:','for module in current.APPLICATION_ACCEPTED_MODULES + SPEC["selected_modules"]'));
  check("Truncated log never substitutes for105 absence and441 presence",has(af.validate_canonical_completion,'len(remaining) == 15','len(after["final_product_records"]) == 441','"remaining_build_authority": "ALL105_ABSENT_BEFORE_SUCCESSFUL_CANONICAL_BUILD_AND_PRESENT_AFTER"','"displayed_build_log_may_be_truncated": True'));
  const rp=literalAssignment(s("runner"),"PINS"),requested=[...rf.load_context.matchAll(/(?:load_exact\(packet,\s*|PINS\[)"([^"]+)"/g)].map(x=>x[1]);
  check("Corrected runner current filenames resolve every exact PINS lookup",requested.every(k=>Object.hasOwn(rp,k))&&rp["admit_compiled223.py"]===pin("admission")&&rp["restore_inputs.py"]===pin("core")&&rp["target_constants.py"]===pin("constants")&&!rf.load_context.includes('"admit_compiled215.py"'));
  check("Runner preserves one authenticated process and fresh after context",has(rf.main,'require_intake=mode not in ("prepare", "prepare_restore_admit")','after_native=mode == "after"','verified_context=context','after_native=False','context.update({"intake": accepted_intake, "intake_raw": accepted_intake_raw})')&&has(rf.validate_resume,'load_context(root, tmp, current_core=current_core, after_native=after)'));
  check("Runner21 copying produces explicit preparation and336 before records",has(rf.main,'len(plan["files"]) == 21','assert name != old.LEDGER','old.install_exact(root, name, raw)','snapshot = a.snapshot_preservation','"copied_products": 21','"remaining_source_builds": 15')&&has(rf.validate_restore_receipt,'"ORIGINAL336_PRESERVATION_PASSED_BEFORE"','"final_new_module_keys": {}, "final_product_records": {}'));
  check("Checker calls exact corrected after runner before acceptance",has(s("checker"),'"resume_compiled223.py"',pin("runner"),'resume.validate_resume(root, tmp, after=True, current_core=t)','resumed["preserved_before_native_products"] == 336','resumed["current_final_products"] == 441','resumed["new_first_replays"] == 18'));
  check("Checker independently asserts all29 counts and18 actual keys",has(s("checker"),'sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 321','len(t.APPLICATION_MODULES) == 18 and len(t.APPLICATION_AUDITS) == 29','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','len(new_keys) == 18','len(new_products) == 126','ledger == {**original_ledger, **new_keys}'));
  check("Exact imported headers and command files protected without output generation",has(s("importedRunner"),'len(inputs) == 18','== 321','header + " := by"','command = ["lake", "env", "lean", str(local)]','timeout=min(limits["audit_file_wall_seconds"], remaining)','len(before) == 441','after == before','t.regular_bytes(root,t.LEDGER) == ledger_before')&&!/command\s*=.*["']-(?:o|i|c)["']/.test(s("importedRunner")));
  check("Imported900 total and60 perfile with36 exact workfiles",has(s("importedRunner"),'limits["imported_audit_wall_seconds"] == 900','limits["audit_file_wall_seconds"] == 60','assert time.monotonic() <= audit_deadline','("Audit" + str(ordinal) + ".lean", "Audit" + str(ordinal) + ".log")')&&has(s("checker"),'range(18)','{path.name for path in audit_work.iterdir()} == expected_audit_files','full_audits["all441_product_fingerprints_before"] == full_audits["all441_product_fingerprints_after"]'));
  check("Preflight requires exactly19 added canonical and registry paths absent in parent",has(s("preflight"),'git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base','active == expected','base + ":" + name','returncode != 0','split("\\t", 1)[0] == "A"')&&has(s("preflight"),pin("runner"),pin("admission"),'assert len(manifest["targets"]) == 18','sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 321'));
  check("Collector retains whole223 once and all nested view and consumed byte identities",has(s("collector"),'carrier_prefix = "original/compiled223-carrier/"','for name in sorted(set(original_files) | {"artifact-bindings.json"}):','copied.get(carrier_prefix + name) != identity','"original218": carrier_prefix + carrier_spec["original218_view"]','"original215": carrier_prefix + carrier_spec["original215_view"]','"original211": carrier_prefix + carrier_spec["original211_view"]','consumed.get("continuation202", {})'));
  check("Collector separately preserves live products and optional failure receipt",has(s("collector"),'if link_original:','os.link(source, destination)','shutil.copyfile(source, destination)','failure_path.exists() or failure_path.is_symlink()','copy(failure_path, failure_name)'));
  check("Only raw223 report17 lossless chunks emitted, independent of acceptance",has(s("collector"),'len(original_raw) == 831884','range(0, len(original_raw), 49152)','t.check_pin(original_raw, original_pin','base64.b64encode(chunk).decode("ascii")','len(original_chunks) == 17','"json_reserialization": False','"mathematical_acceptance_claim": False','"earlier_discarded_build_stdout_reconstructed": False'));
  check("Complete artifact acceptance remains separate from bounded compact stdout",has(s("checker"),'json.dumps(result, indent=2)','COMPACT_ACCEPTANCE_EIGHTEEN_SOURCE_INCOMING_REFINEMENT_V1','"full_acceptance_file": compact_pins["acceptance"]','"runtime_receipt_pins": compact_pins','len(compact_stdout.encode("utf-8")) < 200000'));
  check("Exact two stale runner literals repaired and checker pin-only propagated",s("runnerInitial").replaceAll('load_exact(packet, "admit_compiled215.py"','load_exact(packet, "admit_compiled223.py"').replaceAll('PINS["admit_compiled215.py"]','PINS["admit_compiled223.py"]')===s("runner")&&s("checkerInitial").replaceAll(pin("runnerInitial"),pin("runner"))===s("checker"));

  const wf=s("workflow"), sparse=JSON.parse(s("sparseContract")), official=JSON.parse(s("sparseOfficial"));
  const wPinsMatch=wf.match(/^\s*pins=(\{[^\n]+\})$/m);if(!wPinsMatch)throw Error("Workflow literal companion pin map");
  const wPins=JSON.parse(wPinsMatch[1]), namedFiles={"preflight.py":"preflight","check.py":"checker","collect_evidence.py":"collector","run_imported_audits.py":"importedRunner","admit_compiled223.py":"admission","resume_compiled223.py":"runner"};
  check("Every workflow companion pin equals selected actual body",Object.keys(wPins).length===6&&Object.entries(namedFiles).every(([n,k])=>wPins[n]===pin(k))&&wf.includes(pin("spec")));
  check("Workflow exact branch, read-only permissions, serial replay and fixed scope",has(wf,'branches: [research/serotine90-zero-gap-predecessor-20261224]','contents: read','actions: read','cancel-in-progress: false','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"',"len(m['targets'])==18 and len(m['endpoints'])==29","(17901211101,51917189506,160515730305,1)"));
  check("Exactly one required223 artifact download and no historical208 acquisition",wf.split("uses: actions/download-artifact@v4").length===2&&has(wf,"artifact-ids: \u0024{{ steps.input_pins.outputs.carrier_id }}","run-id: \u0024{{ steps.input_pins.outputs.carrier_run }}","repository: taco-jpg/p196-algorithm","-compiled223-carrier-donor")&&spec.future_carrier.artifact.id===17901211101);
  const pipelineCommand="timeout 300 python3 -B "+c.APPLICATION_PACKET+"/resume_compiled223.py prepare_restore_admit";
  check("Single prepare restore admit command under unchanged300 and8GiB",wf.split(pipelineCommand).length===2&&has(wf,"ulimit -v 8388608","ulimit -t 300",pipelineCommand));
  check("Fresh after-validation then full imported audits and final checker ordered",wf.indexOf("/resume_compiled223.py after")>wf.indexOf("timeout 1800 python3 -B tools/verify.py")&&wf.indexOf("/run_imported_audits.py",wf.indexOf("/resume_compiled223.py after"))>wf.indexOf("/resume_compiled223.py after")&&wf.indexOf("/check.py",wf.indexOf("/resume_compiled223.py after"))>wf.indexOf("/run_imported_audits.py",wf.indexOf("/resume_compiled223.py after")));
  check("Native1800 imported900 after300 workflow60 and resources unchanged",has(wf,'timeout-minutes: 60','ulimit -t 1800','timeout 1800 python3 -B tools/verify.py --changed "$BASE_COMMIT"','ulimit -t 900','timeout 900 python3 -B','timeout 300 python3 -B')&&eq(m.resource_limits,bm.resource_limits)&&m.resource_limits.virtual_memory_kib===8388608);
  check("Failure-independent collection and upload with hidden original products",wf.includes('if: always()\n        run: python3 -B '+c.APPLICATION_PACKET+'/collect_evidence.py')&&has(wf,'if: always()\n        uses: actions/upload-artifact@v4','include-hidden-files: true','if-no-files-found: error'));
  const wm=wf.match(/sparse-checkout: \|\n([\s\S]*?)      - name:/);if(!wm)throw Error("Sparse block");
  const patterns=wm[1].trimEnd().split("\n").map(x=>x.trim());
  check("Separate sparse supplement exact20 patterns and depth2 non-cone",exact(patterns,sparse.patterns)&&patterns.length===20&&has(wf,'fetch-depth: 2','sparse-checkout-cone-mode: false'));
  const covers=path=>patterns.some(p=>p==="**/AGENTS.md"?path.split("/").at(-1)==="AGENTS.md":p.endsWith("/")?path.startsWith(p.slice(1)):path===p.slice(1));
  const required=[...m.targets.map(r=>r.source_path),...m.targets.map(r=>r.source_checkpoint_path),...m.imported_audit_inputs.map(r=>r.path),...Object.keys(m.accepted_dependencies).map(x=>"lean/"+x.replaceAll(".","/")+".lean"),...m.ownership_files,...Object.keys(m.authority_helper_blobs),...Object.keys(m.support_file_blobs),m.registry_path,m.workflow_path,...sparse.path_coverage.canonical_controls,...sparse.path_coverage.additional_preflight_git_protected,spec.reader_authority.path,spec.reader_authority.target_path];
  const uncovered=[...new Set(required)].filter(p=>!covers(p));
  check("All149 required worktree paths and every repository AGENTS covered",new Set(required).size===149&&uncovered.length===0&&patterns.includes("**/AGENTS.md"),{required_count:new Set(required).size,uncovered});
  check("Previously pinned official checkout source identities reproduced",official.files.length===3&&official.files.every(r=>git(r.content)===r.git_blob),{files:official.files.map(r=>({path:r.path,git_blob:r.git_blob}))});
  const provider=official.files.find(r=>r.path==="git-source-provider.ts").content,manager=official.files.find(r=>r.path==="git-command-manager.ts").content;
  check("Official non-cone checkout uses filtered fetch without changing commit diff rules",has(provider,"filter = 'blob:none'","settings.sparseCheckout","settings.fetchDepth")&&has(manager,"sparseCheckoutNonConeMode","['config', 'core.sparseCheckout', 'true']","info/sparse-checkout","sparseCheckout.join")&&has(s("preflight"),'git("rev-parse", "HEAD^")','git("diff", "--name-only", base, "HEAD")','"cat-file", "-e", base + ":" + name'));
  details.sparse={patterns,required_paths:[...new Set(required)],official_source:pin("sparseOfficial"),runtime_duration_claim:false};


  if(complete) {
    const delta=JSON.parse(s("fullInverse")),front=JSON.parse(s("frontendInverse"));
    const selectedMap={"restore_inputs.py":"core","target_constants.py":"constants","candidate-inputs.json":"manifest","admit_compiled223.py":"admission","resume_compiled223.py":"runner","check.py":"checker","collect_evidence.py":"collector","compiled223-admission-spec.json":"spec","registry.json":"registry","preflight.py":"preflight","run_imported_audits.py":"importedRunner","workflow.yml":"workflow"};
    function pair(f) {
      let text=f.baseline;const steps=[];
      if(git(text)!==f.before_git_blob||utf8(text).length!==f.before_utf8_bytes)throw Error("Inverse baseline "+f.name);
      for(const st of f.stages){
        if(git(text)!==st.before_git_blob||st.occurrences!==st.positions.length)throw Error("Inverse before "+st.label);
        if(st.positions.some((p,i)=>!Number.isInteger(p)||p<0||(i>0&&p<st.positions[i-1]+st.old.length)))throw Error("Inverse positions");
        for(const p of [...st.positions].reverse()){if(text.slice(p,p+st.old.length)!==st.old)throw Error("Inverse old "+st.label);text=text.slice(0,p)+st.new+text.slice(p+st.old.length);}
        if(git(text)!==st.after_git_blob)throw Error("Inverse after "+st.label);
        steps.push(st);
      }
      if(text!==f.selected||git(text)!==f.after_git_blob||utf8(text).length!==f.after_utf8_bytes)throw Error("Inverse selected "+f.name);
      for(const st of [...steps].reverse()){
        if(git(text)!==st.after_git_blob)throw Error("Reverse start "+st.label);
        const ps=st.positions.map((p,i)=>p+i*(st.new.length-st.old.length));
        for(const p of ps.reverse()){if(text.slice(p,p+st.new.length)!==st.new)throw Error("Reverse new "+st.label);text=text.slice(0,p)+st.old+text.slice(p+st.new.length);}
        if(git(text)!==st.before_git_blob)throw Error("Reverse result "+st.label);
      }
      if(text!==f.baseline)throw Error("Whole reverse "+f.name);
      return {name:f.name,before:f.before_git_blob,after:f.after_git_blob,stages:f.stages.length,positions:f.stages.reduce((n,x)=>n+x.positions.length,0)};
    }
    const filePairs=delta.files.map(pair);
    check("Twelve whole-file forward inverse pairs182 stages257 positions",delta.files.length===12&&filePairs.reduce((n,x)=>n+x.stages,0)===182&&filePairs.reduce((n,x)=>n+x.positions,0)===257&&delta.files.every(f=>f.selected===s(selectedMap[f.name])),{pairs:filePairs});
    const corePairs=delta.core_function_derivations.map(pair);
    check("Three CORE component derivations18 exact stages",corePairs.length===3&&corePairs.reduce((n,x)=>n+x.stages,0)===18&&delta.core_function_derivations.every(f=>f.selected.trim()===cf[f.name].trim()),{components:corePairs});
    const admitPairs=delta.admission_function_derivations.map(pair);
    check("Twelve admission components71 stages111 positions exact",admitPairs.length===12&&admitPairs.reduce((n,x)=>n+x.stages,0)===71&&admitPairs.reduce((n,x)=>n+x.positions,0)===111&&delta.admission_function_derivations.every(f=>f.selected.trim()===af[f.name.split("→").at(-1)].trim()),{components:admitPairs});
    const nf=delta.new_historical223_prefix_function;
    check("New historical223 prefix validator complete creation inverse",nf.baseline===""&&nf.inverse_reconstruction===""&&nf.selected===nf.forward_reconstruction&&git(nf.selected)===nf.selected_git_blob&&nf.selected.trim()===af.validate_original223_prefix.trim(),{selected_git_blob:nf.selected_git_blob});
    check("Exact CG28-stage frontend journal projection preserved",delta.frontend_original_journal.git_blob===pin("frontendInverse")&&exact(delta.frontend_original_journal.stages,front.stages)&&front.stages.length===28&&front.stages.reduce((n,x)=>n+x.positions.length,0)===34);
    const wfStages=delta.files.find(f=>f.name==="workflow.yml").stages,runStages=delta.files.find(f=>f.name==="resume_compiled223.py").stages;
    check("Sparse-only workflow stage and two-position filename correction preserved",wfStages.some(st=>exact(st,delta.sparse_workflow_stage))&&runStages.some(st=>exact(st,delta.current_filename_peer_correction))&&delta.current_filename_peer_correction.positions.length===2&&delta.current_filename_peer_correction.before_git_blob===pin("runnerInitial")&&delta.current_filename_peer_correction.after_git_blob===pin("runner"));
    const exported=new Set(Object.keys(c));
    for(const x of s("core").matchAll(/^(?:def ([A-Za-z_]\w*)\(|([A-Za-z_]\w*)\s*=)/gm))exported.add(x[1]||x[2]);
    for(const x of s("core").matchAll(/for _name in \(([\s\S]*?)\):\n[ ]+globals\(\)\[_name\]/g))for(const n of x[1].matchAll(/"([^"]+)"/g))exported.add(n[1]);
    const refs=new Set();for(const name of ["preflight","checker","collector","importedRunner"])for(const x of s(name).matchAll(/\bt\.([A-Za-z_]\w*)/g))refs.add(x[1]);
    const unresolved=[...refs].filter(x=>!exported.has(x));
    check("All direct current CORE API references resolve",unresolved.length===0,{count:refs.size,unresolved,apis:[...refs].sort()});
    const receiptRefs=new Set();for(const name of ["checker","admission","runner"])for(const x of s(name).matchAll(/\b(?:intake|current_intake)\["([^"]+)"\]/g))receiptRefs.add(x[1]);
    const main=cf.main,produced=new Set([...main.matchAll(/\bstate\["([^"]+)"\]\s*=/g)].map(x=>x[1]));
    const initial=main.slice(main.indexOf("    state = {"),main.indexOf("    write_receipt(receipt, state)"));
    for(const x of initial.matchAll(/"([^"]+)"\s*:/g))produced.add(x[1]);
    const missingReceipt=[...receiptRefs].filter(x=>!produced.has(x));
    check("All current intake fields resolve against complete CORE producer",missingReceipt.length===0,{count:receiptRefs.size,unresolved:missingReceipt,fields:[...receiptRefs].sort()});
    check("Complete inactive host scope and original-raw qualification retained",delta.base_commit===null&&m.base_commit===null&&spec.base_commit===null&&spec.report_review.full_raw_body_reviewed===false&&spec.continuation_scope.before_products===336&&spec.continuation_scope.final_products===441&&spec.continuation_scope.first_official_replays===18);
    details.complete_inverse={files:filePairs,core_components:corePairs,admission_components:admitPairs,new_prefix_function:nf.selected_git_blob};
    details.direct_core_apis=[...refs].sort();details.current_intake_fields=[...receiptRefs].sort();
  }

  details.target=target;details.defects=a.defects;details.current_scope=spec.continuation_scope;details.raw223_not_acquired=true;

  return {schema:"p196-eighteen-host-independent-source-review-v1",status:complete?"PASS_COMPLETE_SOURCE_ONLY_NATIVE_PENDING":"PASS_PARTIAL_SOURCE_ONLY_FULL_HOST_PENDING",checks,check_count:checks.length,details};
}

function materializeEighteenPeerInput(manifest, parts) {
  if(manifest.schema!=="p196-eighteen-peer-complete-input-manifest-v1")throw Error("Input schema");
  const get=role=>{const row=manifest.parts[role],raw=parts[row.git_blob];if(typeof raw!=="string"||git(raw)!==row.git_blob||utf8(raw).length!==row.bytes)throw Error("Input part "+role);return raw;};
  const input=JSON.parse(get("source_and_target_input"));
  for(const role of ["fullInverse","frontendInverse"])input.files[role]={pin:manifest.parts[role].git_blob,text:get(role)};
  return input;
}
