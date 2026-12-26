"use strict";

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}




function scanHeader(header) {
 const start=/^theorem\s+([A-Za-z0-9_']+)/.exec(header); if(!start)throw Error("theorem header");
 let p=start[0].length; const args=[];
 while(p<header.length){
  while(/\s/.test(header[p]||"")&&p<header.length)p++;
  if(header[p]===":")return {short_name:start[1],argument_order:args,result:header.slice(p+1).trim()};
  if(header[p]!=="(")throw Error("Unexpected binder "+header.slice(p,p+30));
  const begin=p++;let depth=1,colon=-1;
  while(p<header.length&&depth){const ch=header[p];if(ch==="(")depth++;else if(ch===")")depth--;else if(ch===":"&&depth===1&&colon<0)colon=p;p++;}
  if(depth||colon<0)throw Error("Unclosed binder");
  const names=header.slice(begin+1,colon).trim().split(/\s+/);if(names.some(x=>!/[A-Za-z_][A-Za-z0-9_']*$/.test(x)))throw Error("binder names");
  args.push(...names);
 }
 throw Error("No result");
}
function stripLeanComments(src){
 let out="",p=0,depth=0,inStr=false;
 while(p<src.length){
  if(depth){if(src.slice(p,p+2)==="/-"){depth++;p+=2;}else if(src.slice(p,p+2)==="-/"){depth--;p+=2;}else{if(src[p]==="\n")out+="\n";p++;}continue;}
  if(!inStr&&src.slice(p,p+2)==="/-"){depth=1;p+=2;continue;}
  if(!inStr&&src.slice(p,p+2)==="--"){while(p<src.length&&src[p]!=="\n")p++;continue;}
  const ch=src[p++];out+=ch;if(ch==='"'&&src[p-2]!=="\\")inStr=!inStr;
 }if(depth)throw Error("Unclosed comment");return out;
}
function fullHeader(src,shortName) {
 const rx=new RegExp("^theorem "+shortName+"(?=\\s|:)","m");const m=rx.exec(src);if(!m)throw Error("Missing "+shortName);
 const end=src.indexOf(" := by",m.index);if(end<0)throw Error("No proof boundary "+shortName);
 return src.slice(m.index,end);
}
function valuesDeep(value){if(typeof value==="string")return[value];if(value&&typeof value==="object")return Object.values(value).flatMap(valuesDeep);return[];}
function occurrences(s,q){if(!q)throw Error("empty needle");return s.split(q).length-1;}

function verify(input) {
 const checks=[];const ok=(name,pass,detail)=>{if(!pass)throw Error(name);checks.push({name,pass:true,...(detail===undefined?{}:{detail})});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const rec=(s)=>({git_blob:gitBlob(s),utf8_bytes:utf8(s).length});
 const artifact=(n)=>JSON.parse(input.artifacts[n].content);
 for(const [n,r] of Object.entries(input.artifacts))ok("artifact:"+n,gitBlob(r.content)===r.git_blob && utf8(r.content).length===r.utf8_bytes);
 const inventory=artifact("Inventory.json"),api=artifact("API.json"),types=artifact("PublicTypes.json"),audits=artifact("ImportedAudits.json"),copies=artifact("SourceCopies.json"),closure=artifact("ImportClosure.json"),registry=artifact("registry.fragment.json");
 ok("six_exact_selected_sources",eq(inventory.sources.map(r=>r.source_git_blob),input.expected_source_pins));
 const moduleSet=new Set(inventory.sources.map(r=>r.module));ok("six_unique_modules",moduleSet.size===6);
 let counted=0,total=0;const allNames=[],argCounts=[],endpointModules={};
 for(const row of inventory.sources){
  const stem=row.module.split(".").at(-1),source=input.sources[row.module],original=input.originals[row.role];
  ok("source_identity:"+stem,source.git_blob===row.source_git_blob&&gitBlob(source.source)===row.source_git_blob&&utf8(source.source).length===row.source_utf8_bytes);
  for(const label of ["api","types","audit","author_index"]){const r=original[label];ok("original_snapshot:"+stem+":"+label,gitBlob(r.source)===r.git_blob);}
  ok("unchanged_source_copy:"+stem,copies.files.some(r=>r.git_blob===row.source_git_blob&&r.source===source.source&&r.canonical_path===row.canonical_path&&r.checkpoint_path===row.source_checkpoint_path));
  ok("canonical_path:"+stem,row.canonical_path==="lean/"+row.module.replaceAll(".","/")+".lean");
  const originalApi=JSON.parse(original.api.source),originalTypes=JSON.parse(original.types.source),audit=original.audit.source;
  ok("api_endpoint_identity:"+stem,eq(originalApi.endpoints.map(e=>e.name),row.endpoints.map(e=>e.name)));
  const stripped=stripLeanComments(source.source);
  ok("namespace:"+stem,stripped.includes("namespace "+row.module+"\n")&&stripped.includes("end "+row.module));
  ok("no_new_escape:"+stem,!/^\s*(axiom|opaque|unsafe|elab|syntax)\b/m.test(stripped)&&!/(\bsorry\b|\badmit\b|\bnative_decide\b)/.test(stripped));
  const publicNames=[...stripped.matchAll(/^theorem\s+([A-Za-z0-9_']+)/gm)].map(m=>m[1]);
  ok("complete_public_theorem_selection:"+stem,eq(publicNames,row.endpoints.map(e=>e.short_name)));
  const prints=[...stripped.matchAll(/^#print axioms ([A-Za-z0-9_.']+)\s*$/gm)].map(m=>m[1].includes(".")?m[1]:row.module+"."+m[1]);
  ok("source_axiom_print_coverage:"+stem,eq(prints,row.endpoints.map(e=>e.name)));
  const actualImports=[...source.source.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  ok("actual_direct_imports:"+stem,eq(actualImports,row.direct_imports));
  const imports=Object.fromEntries(actualImports.filter(m=>m.startsWith("P196.")).map(m=>[m,input.sources[m].git_blob]));
  ok("effective_import_source_pins:"+stem,eq(imports,row.effective_direct_import_source_pins));
  ok("full_audit_copy:"+stem,audits.files.some(r=>r.git_blob===row.audit.git_blob&&r.source===audit&&eq(r.endpoints,row.endpoints.map(e=>e.name))));
  ok("audit_only_selected_module_import:"+stem,eq([...audit.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),[row.module]));
  ok("audit_count:"+stem,([...audit.matchAll(/^example(?=\s|:)/gm)].length)===row.endpoints.length);
  for(const ep of row.endpoints){
   const header=fullHeader(source.source,ep.short_name),parsed=scanHeader(header);
   ok("physical_full_header:"+ep.name,header===ep.full_public_type&&occurrences(source.source,header+" := by")===1);
   ok("full_type_snapshot:"+ep.name,valuesDeep(originalTypes).includes(header));
   ok("physical_argument_order:"+ep.name,eq(parsed.argument_order,ep.argument_order)&&parsed.argument_order.length===ep.explicit_argument_count);
   ok("physical_result:"+ep.name,parsed.result===ep.result_type);
   const eHeader=header.replace(/^theorem\s+\S+/,"example");
   ok("complete_imported_header_delimiter:"+ep.name,occurrences(audit,eHeader+" := by")===1&&eHeader===ep.full_imported_example_header);
   const remainder=audit.slice(audit.indexOf(eHeader+" := by")+eHeader.length+" := by".length);
   const body=remainder.slice(0,remainder.search(/\n(?=example|#|end )/)>=0?remainder.search(/\n(?=example|#|end )/):remainder.length).trim();
   const args=ep.argument_order.length?" "+ep.argument_order.join(" "):"";
   ok("full_unspecialized_application:"+ep.name,body==="exact "+ep.name+args || (body==="exact "+ep.short_name+args&&audit.includes("open "+row.module+"\n")));
   ok("assembled_full_type:"+ep.name,types.endpoints.some(e=>e.name===ep.name&&e.full_public_type===header&&eq(e.argument_order,parsed.argument_order)));
   counted++;total+=parsed.argument_order.length;allNames.push(ep.name);argCounts.push(parsed.argument_order.length);endpointModules[ep.name]=row.module;
  }
  const peer=input.peers[row.independent_source_peer_index];ok("independent_peer_bound:"+stem,!!peer&&gitBlob(peer)===row.independent_source_peer_index&&peer.includes(row.source_git_blob)&&/PASS/.test(peer));
 }
 ok("six_eight_seventyeight",counted===8&&total===78&&eq(argCounts,[8,0,10,10,23,9,9,9]),{modules:moduleSet.size,endpoints:counted,explicit_arguments:total,arities:argCounts});
 ok("assembled_scope",api.module_count===6&&api.endpoint_count===8&&api.explicit_argument_total===78&&eq(api.argument_counts,argCounts)&&audits.full_example_count===8&&audits.explicit_argument_count===78);
 ok("all_thirtythree_control_fields",input.originals.residue.api.source.includes('"result_field_count": 33')&&input.originals.residue.types.source.includes('"result_field_counts": [\n    33\n  ]'));
 ok("twentyseven_nonempty_support_literals",types.full_support_literals.length===27&&types.full_support_literals.every(r=>typeof r.full_literal==="string"&&r.full_literal.trim().length>0&&r.matching_source_modules.length>0&&r.matching_source_modules.every(m=>input.sources[m].source.includes(r.full_literal))));
 for(const n of closure.source_nodes){
  const r=input.sources[n.module];ok("closure_source:"+n.module,!!r&&gitBlob(r.source)===n.source_git_blob&&utf8(r.source).length===n.source_utf8_bytes);
  const imports=[...r.source.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  ok("closure_actual_imports:"+n.module,eq(imports,n.direct_imports)&&eq(n.project_imports,imports.filter(m=>m.startsWith("P196."))));
 }
 const nodeMap=new Map(closure.source_nodes.map(n=>[n.module,n])),seen=new Set(),active=new Set(),order=[];
 function visit(m){if(seen.has(m))return;if(active.has(m))throw Error("cycle");const n=nodeMap.get(m);if(!n)throw Error("missing import "+m);active.add(m);for(const d of n.project_imports)visit(d);active.delete(m);seen.add(m);order.push(m);}
 inventory.sources.forEach(r=>visit(r.module));
 ok("exact_recursive_dag",seen.size===17&&nodeMap.size===17&&eq(order,closure.topological_project_order));
 const old18=JSON.parse(input.historical_inventory.source),oldSet=new Set(old18.source_inventory.map(r=>r.module));
 ok("old18_inventory_identity",gitBlob(input.historical_inventory.source)===input.historical_inventory.git_blob&&input.historical_inventory.git_blob==="c24badc612060507e4af17fe9b4ce79877cc3490");
 const required=order.filter(m=>!moduleSet.has(m)&&oldSet.has(m)),established=order.filter(m=>!moduleSet.has(m)&&!oldSet.has(m));
 ok("nine_current18_dependencies",required.length===9&&eq(required,closure.current18_dependency_modules));
 ok("two_established_source_dependencies",established.length===2&&eq(established,closure.established_old_dependency_modules));
 ok("current18_selected_source_identity",required.every(m=>old18.source_inventory.find(r=>r.module===m).source_git_blob===nodeMap.get(m).source_git_blob));
 ok("clock5207_exact",nodeMap.get("P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock").source_git_blob==="5207a3b59edc247497c92b80195729de356335ed");
 ok("standard_imports_std_only",eq(closure.standard_imports,["Std"]));
 for(const row of inventory.sources){const deps=new Set();function walk(m){for(const d of nodeMap.get(m).project_imports)if(!deps.has(d)){deps.add(d);walk(d);}}walk(row.module);ok("per_root_recursive_dependencies:"+row.role,eq(order.filter(m=>deps.has(m)),closure.module_transitive_dependencies[row.module]));}
 const [reg]=Object.values(registry);ok("registry_exact_selection",Object.keys(registry).length===1&&eq(reg.roots,inventory.sources.map(r=>r.module))&&eq(reg.modules,reg.roots)&&eq(reg.endpoints,allNames)&&eq(reg.endpoint_modules,endpointModules));
 ok("runtime_authorities_unbound",Object.values(inventory.future_runtime).every(x=>x===null||x===false)&&inventory.dependency_runtime_requirements.length===9&&inventory.dependency_runtime_requirements.every(r=>r.accepted_receipt===null&&r.original_product_records===null&&r.same_object_replay_key===null));
 ok("existing_gates_unchanged",inventory.frozen_existing_gates.current18_changed===false&&inventory.frozen_existing_gates.active13_changed===false);
 ok("no_runtime_or_new_math",Object.values(inventory.actions).every(v=>v===0));
 const inv=input.inverse;
 ok("complete_creation_scope",inv.file_count===32&&inv.stage_count===32&&inv.files.length===32);
 const paths=new Set();for(const f of inv.files){
  ok("creation:"+f.path,!paths.has(f.path)&&f.before===""&&gitBlob(f.before)===f.before_git_blob&&gitBlob(f.after)===f.after_git_blob&&utf8(f.after).length===f.after_utf8_bytes&&f.stages.length===1&&f.stages[0].offset===0&&f.stages[0].old===""&&f.stages[0].new===f.after&&f.stages[0].before_git_blob===f.before_git_blob&&f.stages[0].after_git_blob===f.after_git_blob);
  paths.add(f.path);
  let forward=f.before.slice(0,f.stages[0].offset)+f.stages[0].new+f.before.slice(f.stages[0].offset+f.stages[0].old.length);
  let reverse=forward.slice(0,f.stages[0].offset)+f.stages[0].old+forward.slice(f.stages[0].offset+f.stages[0].new.length);
  ok("whole_inverse:"+f.path,forward===f.after&&reverse===f.before);
  if(f.copy_kind!=="derived_source_assembly")ok("unchanged_exact_copy:"+f.path,f.original_git_blob===f.after_git_blob);
 }
 ok("eight_derived_twentyfour_copies",inv.files.filter(f=>f.copy_kind==="derived_source_assembly").length===8&&inv.files.filter(f=>f.copy_kind!=="derived_source_assembly").length===24);
 return {schema:"p196-six-pending104189-source-assembly-checks-v1",status:"PASS_SOURCE_ASSEMBLY_NATIVE_PENDING",checks,check_count:checks.length,scope:{modules:6,endpoints:counted,explicit_arguments:total,argument_counts:argCounts,project_closure:17,current18_dependencies:9,established_dependencies:2,full_audits:6,support_literals:27,complete_creations:32},native_verification_performed:false,runtime_authentication_performed:false,proof_or_audit_source_changes:0};
}
