function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}


function verifyGuard17Controls(M){
  const checks=[];
  const c=(label,ok,details)=>checks.push({label,pass:!!ok,...(!ok&&details!==undefined?{details}: {})});
  const eq=(label,a,b)=>c(label,equal(a,b));
  const phys=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const pin=(label,raw,p)=>eq(label,textPin(raw),phys(p));
  const once=(s,x)=>x.length>0&&s.indexOf(x)>=0&&s.indexOf(x)===s.lastIndexOf(x);
  const obj=x=>JSON.parse(x.raw);
  function section(label,fn){try{fn();}catch(e){c(label+" completed without observer exception",false,String(e));}}
  function textInverse(label,d){
    pin(label+" before identity",d.before_utf8,d.before);pin(label+" after identity",d.after_utf8,d.after);
    let f=d.before_utf8;
    d.operations.forEach((o,i)=>{c(label+" forward slice "+i,f.slice(o.before_start_utf16,o.before_start_utf16+o.before.length)===o.before);f=f.slice(0,o.before_start_utf16)+o.after+f.slice(o.before_start_utf16+o.before.length);});
    eq(label+" complete forward",f,d.after_utf8);
    let b=d.after_utf8;
    [...d.operations].reverse().forEach((o,j)=>{c(label+" reverse slice "+(d.operations.length-1-j),b.slice(o.after_start_utf16,o.after_start_utf16+o.after.length)===o.after);b=b.slice(0,o.after_start_utf16)+o.before+b.slice(o.after_start_utf16+o.after.length);});
    eq(label+" complete reverse",b,d.before_utf8);
  }
  function jsonInverse(label,d,current,expectedBefore){
    pin(label+" before identity",d.before_utf8,d.before);pin(label+" after identity",d.after_utf8,d.after);
    eq(label+" authentic predecessor",d.before,expectedBefore);eq(label+" actual current bytes",d.after_utf8,current.raw);
    const before=JSON.parse(d.before_utf8),after=JSON.parse(d.after_utf8);
    eq(label+" before key order",Object.keys(before),d.before_key_order);eq(label+" after key order",Object.keys(after),d.after_key_order);
    const changed=[...new Set([...Object.keys(before),...Object.keys(after)])].filter(k=>!equal(before[k],after[k])||Object.hasOwn(before,k)!==Object.hasOwn(after,k));
    eq(label+" exact changed field set",[...changed].sort(),d.operations.map(x=>x.key).sort());
    let f=JSON.parse(d.before_utf8),b=JSON.parse(d.after_utf8);
    for(const o of d.operations){eq(label+" old field "+o.key,Object.hasOwn(f,o.key),o.before_present);if(o.before_present)eq(label+" old field value "+o.key,f[o.key],o.before);if(o.after_present)f[o.key]=o.after;else delete f[o.key];}
    for(const o of [...d.operations].reverse()){eq(label+" new field "+o.key,Object.hasOwn(b,o.key),o.after_present);if(o.after_present)eq(label+" new field value "+o.key,b[o.key],o.after);if(o.before_present)b[o.key]=o.before;else delete b[o.key];}
    const serial=(v,keys)=>JSON.stringify(Object.fromEntries(keys.map(k=>[k,v[k]])),null,2)+"\n";
    eq(label+" complete forward serialization",serial(f,d.after_key_order),d.after_utf8);eq(label+" complete reverse serialization",serial(b,d.before_key_order),d.before_utf8);
  }
  function blocks(raw){
    const starts=[...raw.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)].map(x=>({name:x[1],start:x.index}));
    const footer=raw.indexOf('\nif __name__==');
    return Object.fromEntries(starts.map((x,i)=>[x.name,raw.slice(x.start,starts[i+1]?.start??(footer>=0?footer:raw.length)).trimEnd()]));
  }
  const m=obj(M.manifest),s=obj(M.selection),a=obj(M.authority),it=obj(M.interface),ci=obj(M.controller_inverse),com=obj(M.component_inverse),
    d16=obj(M.descriptor),prior=obj(M.prior_manifest),batch=obj(M.batch),cache=obj(M.cache),g=obj(M.graph),ov=obj(M.overlay),types=obj(M.types);
  section("whole controller/component byte preservation",()=>{
    textInverse("whole controller",ci);
    eq("whole inverse predecessor",ci.before,M.donor.pin);eq("whole inverse predecessor bytes",ci.before_utf8,M.donor.raw);
    eq("whole inverse current",ci.after,M.controller.pin);eq("whole inverse current bytes",ci.after_utf8,M.controller.raw);
    eq("exact changed component names",Object.keys(com.components),["validate","main","activation_guard"]);
    for(const [k,v] of Object.entries(com.components)){textInverse("component "+k,v);eq("current component "+k,v.after_utf8,M.components[k].raw);c("component embedded once "+k,once(M.controller.raw,v.after_utf8));}
    eq("whole inverse added helper",ci.added_helper,M.helper.pin);
    c("closed helper embedded once",once(M.controller.raw,M.helper.raw));
    const old=blocks(M.donor.raw),cur=blocks(M.controller.raw);
    eq("exact old top-level function/class count",Object.keys(old).length,40);eq("exact current top-level function/class count",Object.keys(cur).length,41);
    eq("declared preserved functions",ci.preserved_functions,it.preserved_functions);
    eq("36 old functions retained",it.preserved_functions.length,36);
    for(const name of it.preserved_functions)eq("literal historical function "+name,cur[name],old[name]);
    eq("literal redirect class",cur.SafeRedirect,old.SafeRedirect);
    eq("exact added function names",Object.keys(cur).filter(k=>!Object.hasOwn(old,k)),["restore_original_guard16_passes"]);
    eq("failure tail literal",M.controller.raw.slice(M.controller.raw.indexOf('if __name__==')),M.donor.raw.slice(M.donor.raw.indexOf('if __name__==')));
    const h=ci.operations[0];textInverse("header",{before_utf8:h.before,after_utf8:h.after,before:textPin(h.before),after:textPin(h.after),operations:ci.header_operations});
    eq("controller manifest pin",JSON.parse(M.controller.raw.match(/^MANIFEST_PIN=(.*)$/m)[1]),M.manifest.pin);
    eq("controller disabled authority pin",JSON.parse(M.controller.raw.match(/^AUTHORITY_PIN=(.*)$/m)[1]),M.authority.pin);
    c("controller disabled PLAN_STATUS",M.controller.raw.includes('PLAN_STATUS="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"'));
  });
  section("seven complete data inverses",()=>{
    const links={manifest:d16.original_manifest,selection:d16.original_selection,authority:textPin(JSON.stringify({...obj(M.prior_authority),status:"AUTHOR_DISABLED_PENDING_ROOT_FREEZE",execution_authorized:false},null,2)+"\n"),source_bundle:prior.source_bundle,public_types:prior.public_types,dependency_graph:prior.current_dependency_bindings,parent_overlay:prior.current_parent_selection_overlay};
    const current={manifest:M.manifest,selection:M.selection,authority:M.authority,source_bundle:M.source_bundle,public_types:M.types,dependency_graph:M.graph,parent_overlay:M.overlay};
    for(const [k,w] of Object.entries(M.data_inverses))jsonInverse(k,obj(w),current[k],links[k]);
  });
  section("authority manifest and selection",()=>{
    eq("manifest schema",m.schema,"P196_ORIGINAL_GUARD17_NATIVE_MANIFEST_V1");eq("selection schema",s.schema,"P196_ORIGINAL_GUARD17_EXACT_SELECTION_V1");
    eq("task in authority/manifest",m.task,a.task);eq("task generation",m.task,"root494839-original-guard17");
    eq("result scope",m.result_scope,"ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES");eq("authority result scope",a.result_scope,m.result_scope);
    eq("unchanged native limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});eq("authority limits",a.limits,m.limits);eq("unchanged exact runtime",m.runtime,prior.runtime);eq("prior limits",m.limits,prior.limits);
    const keys=["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit","guard15_restoration","historical_guard15_same_object_qualification","prior_guard15_public_type_audits","guard16_restoration","prior_guard16_public_type_audits"];
    for(const k of keys)eq("authority projection "+k,a[k],m[k]);
    const skeys=["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit","guard15_restoration","historical_guard15_same_object_qualification","prior_guard15_public_type_audits","guard16_restoration","prior_guard16_public_type_audits"];
    for(const k of skeys)eq("selection projection "+k,s[k],m[k]);
    eq("manifest selected object pin",m.selection,M.selection.pin);eq("authority manifest pin",a.manifest,M.manifest.pin);
    for(const k of ["dependency_cache_rebuild_authorized","automatic_retry_allowed","separate_official_object_checker"])eq("authority false "+k,a[k],false);
    for(const k of ["restored_provider_compiler_invocations","historical_objects_copied","historical_registry_or_ledger_writes"])eq("authority zero "+k,a[k],0);
    eq("one entry per current identity",a.source_invocations_per_identity_in_this_run,1);eq("59 prior object copies",a.prior_fresh_objects_copied,59);
    eq("current source peers closed",a.source_reviews.all_selected_source_peers_closed,true);eq("current driver peers closed",a.source_reviews.all_current_driver_peers_closed,true);
    eq("disabled authority status",a.status,"AUTHOR_DISABLED_PENDING_ROOT_FREEZE");eq("disabled authority authorization",a.execution_authorized,false);
    eq("fixed source count",m.build_order.length,4);eq("four source identities",m.build_order.map(t=>t.source.git_blob),["db377e0c539072552762e0097999e7c4fcc61195","463d41dc674779651673820f64467294d971abb2","3f50eefb0ee6ec155b0896aaabc3105c2bd7bfaa","3ae25a2bb1270f6f20c86a34420d2ffe2f00513d"]);
    eq("current source identities authority",a.source_ids,m.build_order.map(t=>t.source.git_blob));eq("current new source authority",a.new_guard_source_ids,a.source_ids);eq("no dependency selection",a.dependency_cache_source_ids,[]);
    eq("source bytes total",m.build_order.reduce((n,t)=>n+t.source.bytes,0),43094);eq("ordered audits total",m.build_order.reduce((n,t)=>n+t.audits.length,0),47);eq("public types total",m.build_order.reduce((n,t)=>n+t.public_type_count,0),61);
    eq("count block matches interface",m.counts,it.counts);eq("59/45115904/536/520",[m.counts.restored_fresh_objects,m.counts.restored_object_bytes,m.counts.restored_original_ordered_axioms,m.counts.prior_imported_public_types],[59,45115904,536,520]);
    for(const k of ["quarantined_original_objects","quarantined_object_bytes","quarantined_imported_type_audits_max","quarantined_public_types","quarantined_ordered_audits","quarantined_proof_source_recompilations","dependency_cache_sources","dependency_ordered_axioms","core_public_types","bounded_computational_sources","bounded_computational_eval_commands"])eq("count zero "+k,m.counts[k],0);
  });
  section("new Guard16 evidence joins",()=>{
    eq("current restoration descriptor",m.guard16_restoration,M.descriptor.pin);
    eq("full original manifest",m.historical_guard16_manifest,d16.original_manifest);eq("original parent overlay",m.historical_guard16_parent_selection_overlay,prior.current_parent_selection_overlay);
    eq("original authority",a.historical_guard16_authority,d16.original_authority);
    for(const [k,v] of Object.entries(d16.prior_restorations)){eq("literal predecessor restoration "+k,prior[k],v);eq("literal current restoration "+k,m[k],v);}
    eq("exact original run",[batch.run_id,batch.head,batch.attempt],[53001143093,"778911abb987b9c3b064533dc154cd1f4640f802",1]);
    eq("original selection pin",batch.selection,d16.original_selection);eq("original manifest pin",batch.manifest,d16.original_manifest);
    eq("all seven original result indices",batch.results.map(r=>r.index),[0,1,2,3,4,5,6]);
    eq("original dispositions",batch.results.map(r=>r.status),["PASS","REJECTED","PASS","PASS","PASS","PASS","REJECTED"]);
    eq("no original uninvoked",batch.uninvoked,[]);
    eq("original calls",[batch.source_compiler_invocations,batch.new_guard_source_compiler_invocations,batch.dependency_cache_compiler_invocations,batch.restored_provider_compiler_invocations,batch.prior_fresh_objects_copied,batch.prior_passed_type_audit_reexecutions,batch.imported_type_audit_compiler_invocations],[7,7,0,0,54,0,5]);
    eq("five original type passes",batch.imported_type_audit_results.map(r=>r.status),Array(5).fill("PASS"));
    eq("Root custody review binding",m.source_reviews.guard16_custody,d16.root_custody_review);eq("Root acceptance binding",m.source_reviews.guard16_accepted_five,d16.root_acceptance);
    eq("prior 54 object rows",cache.restored_rows.length,54);
    const p=cache.restored_rows.concat(d16.rows);eq("provider list length",p.length,59);
    eq("all59 provider tuples",g.providers.map(r=>[r.module,r.source,r.object]),p.map(r=>[r.module,r.source,r.object]));
    eq("provider byte total",p.reduce((n,r)=>n+r.object.bytes,0),45115904);
    eq("five exact fresh modules",d16.rows.map(r=>r.module),[0,2,3,4,5].map(i=>prior.build_order[i].module));
    eq("graph counts",g.counts,{providers:59,quarantined:0,selected:4,modules:63,selected_import_edges:5,missing:0,cycles:0});eq("no quarantined graph rows",g.quarantined,[]);
    eq("selected graph rows",g.selected,m.build_order.map(t=>({index:t.index,module:t.module,source:t.source,imports:t.imports,role:t.role,partition:t.partition,evidence_kind:t.evidence_kind})));
    eq("overlay status",ov.status,"CURRENT_SELECTION_BINDINGS_NOT_NATIVE_ACCEPTANCE");
    for(const [k,dk] of [["original_guard16_manifest","original_manifest"],["original_guard16_batch","batch"],["original_guard16_cache","cache"],["root_custody_review","root_custody_review"],["root_accepted_five","root_acceptance"],["physical_evidence_commit","physical_evidence_commit"]])eq("overlay "+k,ov[k],d16[dk]);
    eq("overlay selected",ov.selected_subjects,m.build_order.map(t=>({module:t.module,source:t.source,author_api:t.author_api})));
    eq("overlay five current qualified parents",ov.current_qualified_parents,g.providers.slice(-5));
    eq("overlay failures",ov.original_failed,obj(M.acceptance).failed);eq("overlay uninvoked",ov.original_uninvoked,batch.uninvoked);
    eq("overlay prior same object",ov.historical_same_object_qualification,m.historical_guard15_same_object_qualification);
    eq("overlay selected dependency edges",ov.current_selected_dependencies,g.selected_import_edges.filter(e=>e.kind==="EARLIER_SELECTED_NEW_SOURCE"));
    for(const k of ["source_changes","source_execution","provider_replay"])eq("overlay zero "+k,ov[k],0);
    const entered=new Set(batch.results.map(r=>r.source.git_blob));for(const t of m.build_order)c("no original16 reentry "+t.index,!entered.has(t.source.git_blob));
    for(const t of m.build_order)c("no accepted-provider reentry "+t.index,!p.some(r=>r.source.git_blob===t.source.git_blob));
    eq("new historical type receipt list",m.prior_guard16_public_type_audits.map(x=>x.receipt),batch.imported_type_audit_results);
  });
  section("main control ordering and unchanged execution boundary",()=>{
    const main=M.components.main.raw,old=com.components.main.before_utf8;
    const calls=[...main.matchAll(/^\s*ready,[a-z]+=([a-z0-9_]+)\(/gm)].map(x=>x[1]);
    eq("one ordered restoration chain",calls,["restore_original_guard1","restore_original_guard2_passes","restore_original_guard3_passes","restore_original_guard4_passes","restore_original_guard6_passes","restore_original_guard7_passes","restore_original_guard8_passes","restore_original_guard9_passes","restore_original_guard10_passes","restore_original_guard11_passes","restore_original_guard12_passes","restore_original_guard13_passes","restore_original_guard14_passes","restore_original_guard15_return","restore_original_guard16_passes"]);
    c("copy59 before runtime/source loop",main.indexOf("restore_original_guard16_passes")<main.indexOf("lean=install_runtime(m)")&&main.indexOf("lean=install_runtime(m)")<main.indexOf("for index,target"));
    c("no current held-audit entry",!main.includes("quarantine(")&&!main.includes('"quarantined_object_public_types"'));
    const start="    for index,target in enumerate(m[\"build_order\"]):",end="    dependency_calls=";
    const segment=x=>x.slice(x.indexOf(start),x.indexOf(end));
    eq("entire source/audit loop literal except origin",segment(main).replaceAll("ORIGINAL_GUARD17_SOURCE_BUILD","ORIGINAL_GUARD16_SOURCE_BUILD"),segment(old));
    c("current source origin",main.includes('"origin":"ORIGINAL_GUARD17_SOURCE_BUILD"'));
    c("per-import object recheck",main.includes('"Unchanged exact dependency "+name'));
    c("type failure deletes unqualified object",main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
    c("ready only after source and type PASS",main.indexOf('if final["status"]=="PASS":')<main.indexOf('ready[target["module"]]'));
    c("prior types never repeated",main.includes('"prior_guard16_public_type_audit_compiler_invocations":0'));
    c("zero provider compiler entries",main.includes('require(dependency_calls==0'));
    c("final complete success predicate",main.includes('return 0 if len(results)==m["counts"]["new_guard_sources"] and all(r["usable_fresh_object"] for r in results) else 1'));
  });
  return {schema:"P196_INDEPENDENT_GUARD17_CONTROL_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,controller_execution:0,source_execution:0,provider_replay:0};
}

function verifyGuard17SourcesFreeze(M){
 const checks=[],c=(label,ok,details)=>checks.push({label,pass:!!ok,...(!ok&&details!==undefined?{details}: {})}),eq=(l,a,b)=>c(l,equal(a,b));
 const phys=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),pin=(l,r,p)=>eq(l,textPin(r),phys(p));
 const obj=w=>JSON.parse(w.raw),once=(s,x)=>typeof x==="string"&&x.length>0&&s.indexOf(x)>=0&&s.indexOf(x)===s.lastIndexOf(x),path=(o,ks)=>ks.reduce((a,k)=>a[k],o);
 const m=obj(M.manifest),types=obj(M.types),g=obj(M.graph),it=obj(M.interface),bundle=obj(M.source_bundle);
 function sec(n,f){try{f();}catch(e){c(n+" observer completes",false,String(e));}}
 sec("fixed source and imported type joins",()=>{
   eq("source bundle schema",bundle.schema,"P196_ORIGINAL_GUARD17_COMPLETE_SOURCE_BUNDLE_V1");eq("source bundle four rows",bundle.rows.length,4);eq("source bundle 43094 bytes",bundle.source_byte_total,43094);
   const ledger=obj(M.ledger);eq("canonical prior ledger count",ledger.count,803);eq("canonical prior ledger actual length",ledger.consumed_source_ids.length,803);eq("canonical prior ledger unique",new Set(ledger.consumed_source_ids).size,803);
   const history=obj(M.history);eq("historical reference status",history.status,"ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE");eq("historical reference count",history.count,47);eq("historical reference rows",history.records.length,47);eq("historical reference zero native",history.provider_native_calls,0);
   let seen=new Set(g.providers.map(x=>x.module));const calculatedEdges=[];
   for(let i=0;i<4;i++){
     const w=M["subject_"+i],t=m.build_order[i],api=obj(w.api),peer=obj(w.peer),driver=t.public_type_audit,rows=types.new_modules[i].rows;
     pin("source physical identity "+i,w.source.raw,t.source);pin("driver physical identity "+i,w.driver.raw,driver.source);pin("API physical identity "+i,w.api.raw,t.author_api);pin("peer physical identity "+i,w.peer.raw,t.independent_peer);
     c("source absent prior803 ledger "+i,!ledger.consumed_source_ids.includes(t.source.git_blob));
     eq("subject sequential index "+i,[t.index,t.new_subject_index],[i,i]);eq("subject role "+i,t.role,"new_guard_source");eq("subject partition "+i,t.partition,"new_original_target_source");eq("subject status "+i,t.status,"FRESH_NEW_SOURCE_UNCOMPILED");eq("subject evidence kind "+i,t.evidence_kind,"LEAN_THEOREM_AND_DEFINITION_SOURCE");eq("subject source path "+i,t.relative_source,t.module.replaceAll(".","/")+".lean");
     const sourceImports=w.source.raw.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
     eq("source exact imports "+i,sourceImports,t.imports);
     for(const name of t.imports){c("qualified import "+i+" "+name,seen.has(name)||["Std","Lean"].includes(name));const pr=g.providers.find(x=>x.module===name);if(pr)calculatedEdges.push({from:t.module,to:name,kind:"ACTUAL_QUALIFIED_PROVIDER",source:pr.source,object:pr.object});else if(!["Std","Lean"].includes(name)){const q=m.build_order.find(x=>x.module===name);calculatedEdges.push({from:t.module,to:name,kind:"EARLIER_SELECTED_NEW_SOURCE",source:q.source});}}
     eq("literal source options "+i,w.source.raw.split("\n").filter(x=>x.startsWith("set_option ")),t.options);eq("literal source audits "+i,w.source.raw.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits);
     eq("bundle complete bytes "+i,bundle.rows[i].full_source,w.source.raw);eq("bundle module "+i,bundle.rows[i].module,t.module);eq("bundle source "+i,bundle.rows[i].source,t.source);eq("bundle role "+i,bundle.rows[i].role,t.role);
     c("source has no proof bypass "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(w.source.raw));
     const binding=t.source_authority_binding;eq("API source authority "+i,path(api,binding.api_source_path),t.source);eq("peer source authority "+i,path(peer,binding.peer_source_path),t.source);eq("peer exact closed status "+i,peer.status,binding.peer_status);
     eq("complete API source text "+i,api.subject.source_text??api.source_text,w.source.raw);
     eq("source review entry "+i,m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:binding});
     const db=t.driver_authority;eq("driver authority peer "+i,db.independent_peer,t.independent_peer);eq("driver closed peer status "+i,peer.status,db.peer_status);eq("driver closed peer exact identity "+i,path(peer,db.peer_driver_path),driver.source);
     const da=api.imported_type_driver??api.public_type_audit;eq("API current driver pin "+i,da.source,driver.source);eq("API complete driver bytes "+i,da.source_text,w.driver.raw);
     eq("type module source "+i,types.new_modules[i].source,t.source);eq("type module name "+i,types.new_modules[i].module,t.module);
     eq("driver descriptor matches manifest "+i,m.new_source_public_type_audits[i],driver);eq("driver descriptor matches types "+i,types.drivers[i],driver);eq("driver by module "+i,m.public_type_audits_by_module[t.module],driver);
     eq("driver audits match source audited names "+i,driver.audits,t.audits);eq("driver type count "+i,driver.public_type_count,rows.length);eq("target type count "+i,t.public_type_count,rows.length);
     eq("all driver examples counted "+i,(w.driver.raw.match(/^example\b/gm)||[]).length,rows.length);
     const auditLines=w.driver.raw.split("\n").filter(x=>x.startsWith("#print axioms "));eq("driver literal commands "+i,auditLines,driver.literal_ordered_audits);
     eq("driver label count "+i,auditLines.length,driver.audits.length);
     driver.audits.forEach((name,j)=>c("driver full declaration policy "+i+"."+j,auditLines[j]==="#print axioms "+name||auditLines[j]==="#print axioms "+name.replace(t.module+".","")));
     c("driver no proof bypass "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(w.driver.raw));
     const publicDecls=api.own_declarations.filter(x=>x.visibility?x.visibility==="public":x.private!==true);
     eq("all public declaration count "+i,publicDecls.length,rows.length);
     let last=-1;
     rows.forEach((row,j)=>{
       const a=row.author_declaration;
       eq("exact author declaration "+i+"."+j,a,publicDecls[j]);
       eq("type qualified name "+i+"."+j,row.name,a.qualified_name??a.full_name);
       eq("type declaration kind "+i+"."+j,row.kind,a.kind);
       eq("type source header "+i+"."+j,row.complete_type_header,a.full_header??a.header);
       const start=row.source_start_utf16;c("literal header occurrence "+i+"."+j,Number.isInteger(start)&&w.source.raw.slice(start,start+row.complete_type_header.length)===row.complete_type_header);
       const at=w.driver.raw.indexOf(row.example);c("complete example once "+i+"."+j,once(w.driver.raw,row.example));c("example declaration order "+i+"."+j,at>last);last=at;
       if(a.full_type!==undefined)eq("complete explicit type "+i+"."+j,row.full_type,a.full_type);else eq("complete binder/result representation "+i+"."+j,row.full_type,row.complete_type_header);
       eq("driver complete type retains source type "+i+"."+j,row.driver_full_type,row.full_type);
       if(a.full_declaration)c("complete source declaration "+i+"."+j,w.source.raw.includes(a.full_declaration));
       if(a.whole_declaration)c("complete source declaration "+i+"."+j,w.source.raw.includes(a.whole_declaration));
     });
     if(w.qualification){const q=obj(w.qualification);eq("metadata qualification source unchanged",q.source,t.source);eq("metadata qualification driver unchanged",q.driver,driver.source);eq("metadata qualification base API",q.original_api,t.author_api);eq("metadata qualification no source amend",q.no_source_driver_amendment,true);const old=q.correction.original_contract,cur=q.correction.current_contract;eq("qualification complete declaration retained",cur.whole_declared_region,old.whole_declared_region);eq("qualification full region hash",sha256Text(cur.whole_declared_region),cur.region_sha256);eq("qualification full header hash",sha256Text(cur.header),cur.header_sha256);c("qualification complete nested lets",cur.header.includes("let w :=")&&cur.header.includes("let r :=")&&cur.header.endsWith("4 * k + 5"));}
     seen.add(t.module);
   }
   eq("exact five imports with physical provider identities",g.selected_import_edges,calculatedEdges);
   eq("all four have qualified external imports only",calculatedEdges.map(e=>e.kind),Array(5).fill("ACTUAL_QUALIFIED_PROVIDER"));
   eq("types exact current counts",types.new_modules.map(x=>x.rows.length),[11,7,24,19]);eq("types current source total",types.counts.current_public_types,61);eq("types current drivers",types.counts.current_drivers,4);eq("prior passed type count",types.counts.prior_passed_public_types,520);eq("prior type replay0",types.counts.prior_passed_type_reexecutions,0);
   const priorExpected={prior_guard3_passed_modules:[15,18,6],prior_guard4_passed_modules:[18,9,10,16,12],prior_guard6_passed_modules:[27,6],prior_guard7_passed_modules:[28,3,6,2],prior_guard8_passed_modules:[24,2,6,11],prior_guard9_passed_modules:[14,5,10,8],prior_guard10_passed_modules:[11,3,4],prior_guard11_passed_modules:[11,12,7],prior_guard12_passed_modules:[14,9,4,3,2,4],prior_guard13_passed_modules:[16,19],prior_guard14_passed_modules:[4,8,5,6,6,19,3,12],prior_guard15_passed_modules:[10],prior_guard16_passed_modules:[6,17,6,16,8]};
   eq("Core19 retained",types.core.rows.length,19);
   for(const [key,lengths] of Object.entries(priorExpected))eq("retained type row counts "+key,types[key].map(x=>x.rows.length),lengths);
   eq("total prior type row count",19+Object.keys(priorExpected).reduce((n,k)=>n+types[k].reduce((s,x)=>s+x.rows.length,0),0),520);
 });
 sec("exact five-field Root freeze",()=>{
   const f=obj(M.freeze_inverse);eq("freeze interface",f.interface,M.interface.pin);eq("freeze manifest",f.manifest,M.manifest.pin);eq("freeze selection",f.selection,M.selection.pin);eq("exact five freeze assignments",f.assignments,5);eq("freeze zero function changes",f.changed_function_bodies,0);eq("freeze zero source changes",f.changed_sources,0);
   const current={authority:M.authority,controller:M.controller,workflow:M.workflow},frozen={authority:M.frozen_authority,controller:M.frozen_controller,workflow:M.frozen_workflow};
   eq("three exact freeze records",f.records.map(r=>r.component),["authority","controller","workflow"]);
   for(const r of f.records){eq("freeze before pin "+r.component,r.before,current[r.component].pin);eq("freeze after pin "+r.component,r.after,frozen[r.component].pin);eq("freeze before full bytes "+r.component,r.before_text,current[r.component].raw);eq("freeze after full bytes "+r.component,r.after_text,frozen[r.component].raw);pin("freeze before hash "+r.component,r.before_text,r.before);pin("freeze after hash "+r.component,r.after_text,r.after);
     let t=r.before_text;for(let j=0;j<r.edits.length;j++){const e=r.edits[j];c("freeze forward unique "+r.component+"."+j,once(t,e.before));t=t.replace(e.before,e.after);}eq("freeze complete forward "+r.component,t,r.after_text);
     let u=r.after_text;for(const [j,e] of [...r.edits].reverse().entries()){c("freeze reverse unique "+r.component+"."+j,once(u,e.after));u=u.replace(e.after,e.before);}eq("freeze complete reverse "+r.component,u,r.before_text);
   }
   eq("exact two/two/one edit counts",f.records.map(r=>r.edits.length),[2,2,1]);
   const auth=obj(M.authority),fa=obj(M.frozen_authority);
   eq("authority only prescribed changes",fa,{...auth,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true});
   let ec=M.controller.raw.replace('PLAN_STATUS="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(M.authority.pin),"AUTHORITY_PIN="+JSON.stringify(M.frozen_authority.pin));
   eq("independent exact controller freeze",ec,M.frozen_controller.raw);
   let ew=M.workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(M.controller.pin),"CONTROLLER_PIN="+JSON.stringify(M.frozen_controller.pin));
   eq("independent exact workflow freeze",ew,M.frozen_workflow.raw);
   eq("frozen controller authority binding",JSON.parse(M.frozen_controller.raw.match(/^AUTHORITY_PIN=(.*)$/m)[1]),M.frozen_authority.pin);
   eq("frozen controller manifest binding",JSON.parse(M.frozen_controller.raw.match(/^MANIFEST_PIN=(.*)$/m)[1]),M.manifest.pin);
   eq("frozen workflow controller binding",JSON.parse(M.frozen_workflow.raw.match(/^\s*CONTROLLER_PIN=(.*)$/m)[1]),M.frozen_controller.pin);
   for(const component of Object.values(M.components))c("frozen component unchanged "+component.pin.git_blob,M.frozen_controller.raw.includes(component.raw));
   c("frozen closed helper unchanged",M.frozen_controller.raw.includes(M.helper.raw));
   c("frozen manifest/selection unchanged",equal(f.manifest,M.manifest.pin)&&equal(f.selection,M.selection.pin));
 });
 return {schema:"P196_INDEPENDENT_GUARD17_SOURCE_FREEZE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,controller_execution:0,source_execution:0,provider_replay:0};
}