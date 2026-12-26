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



function flat(s){return s.replace(/\s+/g," ").trim();}
function theoremHeader(source,name){const start=source.indexOf("theorem "+name);if(start<0)throw Error("Missing theorem "+name);const end=source.indexOf(" := by",start);if(end<0)throw Error("Missing proof "+name);return source.slice(start,end);}
function parenthesisBinders(header){const start=header.indexOf("\n"),out=[];let i=start;while(i<header.length){while(i<header.length&&/\s/.test(header[i]))i++;if(header[i]===":")break;if(header[i]!=="(")throw Error("Unexpected binder at "+i);let depth=0,j=i;for(;j<header.length;j++){if(header[j]==="(")depth++;if(header[j]===")"&&--depth===0)break;}if(j===header.length)throw Error("Unclosed binder");const body=header.slice(i+1,j),colon=body.indexOf(":");if(colon<0)throw Error("Untyped binder");for(const n of body.slice(0,colon).trim().split(/\s+/))out.push({name:n,type:flat(body.slice(colon+1))});i=j+1;}return {binders:out,result:header.slice(i+1).trim()};}
function declBlock(source,start){const i=source.indexOf(start);if(i<0)throw Error("Missing "+start);const tail=source.slice(i+start.length),m=/\n(?:\/--|\/-!|private theorem|theorem|def|#print|end )/.exec(tail);return source.slice(i,m?i+start.length+m.index:source.length).trim();}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}

function parsePublicHeader(header){
 const m=/^theorem\s+([A-Za-z0-9_']+)/.exec(header);if(!m)throw Error("Header name");let i=m[0].length;const args=[];
 while(i<header.length){while(i<header.length&&/\s/.test(header[i]))i++;if(header[i]===":")return {name:m[1],args,result:header.slice(i+1).trim()};if(header[i]!=="(")throw Error("Binder start");
  let j=i+1,depth=1,colon=-1;for(;j<header.length&&depth;j++){const c=header[j];if(c==="(")depth++;else if(c===")")depth--;else if(c===":"&&depth===1&&colon<0)colon=j;}
  if(depth||colon<0)throw Error("Binder end");for(const name of header.slice(i+1,colon).trim().split(/\s+/))args.push(name);i=j;
 }throw Error("Missing result");
}
function verifyFutureNineAnnex(input){
 const checks=[],ck=(name,b)=>{if(!b)throw Error(name);checks.push({name,status:"PASS"});},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const oldIndex=JSON.parse(input.frozen.index.text),oldInv=JSON.parse(input.frozen.inventory.text),oldApi=JSON.parse(input.frozen.api.text),oldTypes=JSON.parse(input.frozen.types.text),oldSources=JSON.parse(input.frozen.sources.text),oldAudits=JSON.parse(input.frozen.audits.text),oldClosure=JSON.parse(input.frozen.closure.text);
 const q=Object.fromEntries(Object.entries(input.files).map(([k,r])=>[k,JSON.parse(r.text)])),inv=q.inventory,api=q.api,types=q.types,sources=q.sources,audits=q.audits,closure=q.closure;
 for(const[k,r]of Object.entries(input.frozen))ck("Exact frozen six artifact "+k,git(r.text)===r.git_blob&&utf8(r.text).length===r.utf8_bytes);
 for(const[k,r]of Object.entries(input.files))ck("Exact annex artifact "+k,git(r.text)===r.git_blob&&utf8(r.text).length===r.utf8_bytes);
 ck("The original six index and all its artifact pins remain unchanged",eq(inv.frozen_six.ordered_source_pins,oldIndex.ordered_source_pins)&&eq(inv.frozen_six.artifact_pins,oldIndex.files)&&inv.frozen_six.index===input.frozen.index.git_blob&&inv.frozen_six.mutation_count===0);
 ck("All original six source descriptors remain literal",eq(inv.sources.slice(0,6),oldInv.sources)&&eq(api.modules.slice(0,6),oldApi.modules));
 ck("All original six source bodies and destinations remain literal",eq(sources.files.slice(0,6),oldSources.files));
 ck("All original six audit files remain literal",eq(audits.files.slice(0,6),oldAudits.files));
 ck("All original eight full public types remain literal",eq(types.endpoints.slice(0,8),oldTypes.endpoints));
 ck("All original27 support records remain literal",eq(types.full_support_literals.slice(0,27),oldTypes.full_support_literals));
 ck("All original API/type snapshots remain literal",eq(api.original_six_api_snapshots,oldApi.original_api_snapshots)&&eq(types.preserved_original_type_snapshots,oldTypes.original_type_snapshots));
 ck("Exactly three sources and42 arguments are appended",inv.sources.length===9&&types.endpoints.length===11&&types.endpoints.slice(8).reduce((n,e)=>n+e.explicit_argument_count,0)===42&&eq(inv.sources.slice(6).map(n=>n.source_git_blob),input.expected_additions));
 ck("The full ordered public arities are120",eq(types.endpoints.map(e=>e.explicit_argument_count),[8,0,10,10,23,9,9,9,9,24,9])&&types.endpoints.reduce((n,e)=>n+e.explicit_argument_count,0)===120&&api.explicit_argument_total===120&&inv.scope.explicit_arguments===120);
 ck("The exact inventory/API/source module order agrees",eq(inv.sources.map(n=>n.module),api.modules.map(n=>n.module))&&eq(inv.sources,api.modules)&&eq(inv.sources.map(n=>n.module),sources.files.map(n=>n.module))&&eq(sources.files.map(n=>n.module),audits.files.map(n=>n.module)));
 const bodyMap=new Map(input.source_closure.map(n=>[n.module,n]));
 ck("All21 closure source identities are exact",bodyMap.size===21&&input.source_closure.length===21&&input.source_closure.every(n=>git(n.text)===n.source_git_blob&&utf8(n.text).length===n.utf8_bytes));
 for(const n of inv.sources){
  const copy=sources.files.find(x=>x.module===n.module),au=audits.files.find(x=>x.module===n.module),raw=bodyMap.get(n.module);
  ck("Exact selected source "+n.module,raw&&raw.source_git_blob===n.source_git_blob&&copy.git_blob===n.source_git_blob&&git(copy.source)===copy.git_blob&&copy.source===raw.text&&copy.utf8_bytes===utf8(copy.source).length&&n.canonical_path==="lean/"+n.module.replace(/\./g,"/")+".lean");
  ck("Exact selected audit "+n.module,au.git_blob===n.audit.git_blob&&git(au.source)===au.git_blob&&au.utf8_bytes===utf8(au.source).length&&au.source.includes("import "+n.module+"\n"));
  ck("Immutable peer bindings "+n.module,n.source_author_index!==null&&n.independent_source_peer_index!==null&&n.source_modified_by_this_assembly===false);
  ck("Literal direct import pins "+n.module,eq([...raw.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),n.direct_imports)&&n.project_imports.every(m=>bodyMap.get(m)?.source_git_blob===n.effective_direct_import_source_pins[m]));
  for(const e of n.endpoints){
   const h=theoremHeader(raw.text,e.short_name),p=parsePublicHeader(h),meta=types.endpoints.find(x=>x.name===e.name);
   ck("Full header and arguments "+e.name,h===e.full_public_type&&meta.full_public_type===h&&p.args.length===e.explicit_argument_count&&eq(p.args,e.argument_order)&&e.name===n.module+"."+p.name);
   const example=h.replace(/^theorem\s+\S+/,"example");
   ck("Full imported application "+e.name,au.source.includes(example+" := by")&&(flat(au.source).includes("exact "+e.name+(p.args.length?" "+p.args.join(" "):""))||(au.source.includes("open "+n.module+"\n")&&flat(au.source).includes("exact "+e.short_name+(p.args.length?" "+p.args.join(" "):"")))));
   ck("Source axiom declaration "+e.name,raw.text.includes("#print axioms "+e.short_name)||raw.text.includes("#print axioms "+e.name));
  }
 }
 for(const r of types.full_support_literals)ck("Exact support literal "+r.consumer_module+"."+r.name,r.matching_source_modules.length>0&&r.matching_source_modules.every(m=>bodyMap.get(m)?.text.includes(r.full_literal)));
 ck("All original17 import nodes keep source/import identity",oldClosure.source_nodes.every(n=>{const z=closure.source_nodes.find(r=>r.module===n.module);return z&&z.source_git_blob===n.source_git_blob&&eq(z.direct_imports,n.direct_imports)&&eq(z.project_imports,n.project_imports);}));
 ck("All21 module imports match actual source bytes",closure.source_nodes.length===21&&closure.source_nodes.every(n=>{const b=bodyMap.get(n.module);return b&&b.source_git_blob===n.source_git_blob&&b.utf8_bytes===n.source_utf8_bytes&&eq([...b.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),n.direct_imports)&&eq(n.direct_imports.filter(x=>x.startsWith("P196.")),n.project_imports);}));
 const seen=new Set(),active=new Set(),order=[];
 function visit(m){if(active.has(m))throw Error("Cyclic import");if(seen.has(m))return;const n=closure.source_nodes.find(r=>r.module===m);if(!n)throw Error("Missing imported source");active.add(m);for(const d of n.project_imports)visit(d);active.delete(m);seen.add(m);order.push(m);}
 for(const n of inv.sources)visit(n.module);
 ck("The exact DAG union is21 with nine target roots",seen.size===21&&eq(order,closure.topological_project_order)&&eq(inv.sources.map(n=>n.module),closure.target_order)&&closure.target_module_count===9&&closure.non_target_dependency_count===12);
 ck("The appended target order preserves all dependencies",eq(closure.topological_target_order,order.filter(m=>inv.sources.some(n=>n.module===m)))&&eq(closure.topological_target_order,inv.sources.map(n=>n.module)));
 const oldSet=new Set(oldClosure.source_nodes.map(n=>n.module)),added=order.filter(n=>!oldSet.has(n));
 ck("Exactly four import nodes are added to the original17",added.length===4&&eq(added,closure.added_closure_nodes)&&added.filter(m=>m==="P196.Agent315Orbit196Residues.Orbit196Mod3").length===1);
 ck("All current source/object authority slots remainNULL",closure.source_nodes.every(n=>Object.values(n.current_native_authority).every(v=>v===null))&&inv.dependency_authority_requirements.every(n=>Object.entries(n).filter(([k])=>!["module","source_git_blob"].includes(k)).every(([,v])=>v===null)));
 ck("Existing mod3 is a non-target dependency with unresolved original custody",!inv.sources.some(n=>n.module===inv.existing_mod3_supplier.module)&&inv.existing_mod3_supplier.source_git_blob==="90e2cb4a18aa087866b0a8d9447a18132c1a53e7"&&["original_source_object_binding","original_object","original_trace","accepted_module_key","original_artifact","original_run","same_object_receipt"].every(k=>inv.existing_mod3_supplier[k]===null));
 ck("No future runtime is fabricated",Object.values(inv.future_runtime).every(v=>v===null)&&api.future_runtime===null&&closure.current_runtime===null);
 ck("Every annex file identity is cross-bound",inv.full_api.git_blob===input.files.api.git_blob&&inv.full_types.git_blob===input.files.types.git_blob&&inv.full_imported_audits.git_blob===input.files.audits.git_blob&&inv.exact_source_copies.git_blob===input.files.sources.git_blob&&inv.import_closure.git_blob===input.files.closure.git_blob&&api.full_public_types.git_blob===input.files.types.git_blob&&api.full_imported_audits.git_blob===input.files.audits.git_blob&&api.exact_source_copies.git_blob===input.files.sources.git_blob&&api.exact_import_closure.git_blob===input.files.closure.git_blob);
 ck("The source-only annex has no execution or mutation actions",Object.values(inv.actions).every(v=>v===0)&&input.new_mathematical_proofs===0&&input.new_censuses===0);
 return {schema:"p196-future-nine-source-annex-author-checks-v1",status:"PASS_SOURCE_ANNEX_ONLY_NATIVE_PENDING",check_count:checks.length,checks,targets:9,full_endpoints:11,explicit_arguments:120,source_closure:21,preserved_modules:6,preserved_endpoints:8,preserved_argument_total:78,added_modules:3,added_arguments:42,all_runtime_authority_null:true,existing_mod3_object_authority:"UNRESOLVED",new_mathematical_proofs:0,new_censuses:0,native_invocations:0,provider_acquisitions:0,ref_mutations:0};
}
