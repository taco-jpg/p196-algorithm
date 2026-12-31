function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>equal(v,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&equal(a[k],b[k]));}
function sha256Text(s){return sha256(utf8(s));}

function topLevelBodies(raw){
 const starts=[...raw.matchAll(/^(def|class) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*\n/gm)];
 const rows=[];
 for(const match of starts){
  const begin=match.index;
  let pos=begin+match[0].length,end=raw.length;
  while(pos<raw.length){
   const next=raw.indexOf("\n",pos),stop=next<0?raw.length:next+1,line=raw.slice(pos,next<0?raw.length:next);
   if(line.trim()!==""&&!/^\s/.test(line)&&!line.startsWith("#")){end=pos;break;}
   pos=stop;
  }
  rows.push({kind:match[1],name:match[2],start:begin,end,body:raw.slice(begin,end).replace(/\s+$/,"")+"\n"});
 }
 return rows;
}
function runGuard19CurrentControlPeer(rawBySha,refs){
 const checks=[],test=(name,p)=>checks.push({name,pass:p===true}),same=(n,a,b)=>test(n,equal(a,b)),raw=k=>rawBySha[refs[k]],j=k=>JSON.parse(raw(k)),p3=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const pinCache={};for(const [k,sha]of Object.entries(refs)){pinCache[sha]=textPin(raw(k));same("whole current input "+k,pinCache[sha].git_blob,sha);}
 const m=j("manifest"),a=j("authority"),s=j("selection"),it=j("interface"),tmplt=j("template"),d=j("descriptor"),bundle=j("source_bundle"),types=j("types"),graph=j("graph"),con=j("consumed"),base=j("base"),vi=j("old_verified"),oldm=j("old_manifest"),oldb=j("old_batch"),oldcache=j("old_cache"),source=raw("controller");
 const bySha={};for(const [k,sha]of Object.entries(refs)){if(k.endsWith("_api")||k.endsWith("_peer"))bySha[sha]=JSON.parse(raw(k));}
 const path=(doc,ps)=>ps.reduce((v,k)=>v[k],doc),without=(doc,keys)=>Object.fromEntries(Object.entries(doc).filter(([k])=>!keys.includes(k)));
 const expectedCounts={restored_qualified_objects:58,native_qualified_objects:37,external_original_objects:21,restored_object_bytes:44989448,native_object_bytes:36054776,external_object_bytes:8934672,external_new_full_public_type_credit:0,dependency_cache_sources:0,new_guard_sources:5,source_processes_max:5,source_bytes:68704,total_source_ordered_axioms:52,new_public_types:74,imported_type_audits_max:5,driver_bytes:32212,bounded_computational_sources:0,quarantined_objects:0,quarantined_type_audits:0,old_source_or_type_replays:0};
 const expectedSources=["2ff8b437da415064f17d25325d041bed2bcd82b6","8a9c55a138eed91b1f15caf2493351fd1a602fdc","8a92ab1792c862fda780acc69f10dfb56c253d36","d8b1701a736363c1f721958da05b2403fa091a94","ae63554b5587bc88ef9972c04cd1bc1ff0d7734c"];
 same("disabled interface",it.status,"DISABLED_EXACT_FIXED_FIVE_PREPARATION");same("disabled authority",[a.status,a.execution_authorized],["DISABLED_PREPARATION",false]);
 for(const k of ["controller","workflow","authority","manifest","selection","source_bundle","public_types","dependency_graph","nonreentry_context","restoration_helper","guard18_snapshot"]){const rk={public_types:"types",dependency_graph:"graph",nonreentry_context:"consumed",restoration_helper:"helper",guard18_snapshot:"descriptor"}[k]||k;same("interface pin "+k,it[k],pinCache[refs[rk]]);}
 same("interface counts",it.counts,expectedCounts);same("manifest schema",m.schema,"P196_ORIGINAL_GUARD19_NATIVE_MANIFEST_V1");same("task",[m.task,a.task],["root494839-original-guard19","root494839-original-guard19"]);
 same("authority manifest",a.manifest,pinCache[refs.manifest]);
 for(const k of ["selection","counts","limits","guard18_snapshot","restoration_helper","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","activation_path"])same("manifest/authority "+k,m[k],a[k]);
 same("same original runtime",m.runtime,oldm.runtime);same("same original limits",m.limits,oldm.limits);same("exact limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 same("authority no rebuild",[a.dependency_cache_rebuild_authorized,a.dependency_cache_source_ids],[false,[]]);same("authority single source entry",a.source_invocations_per_identity_in_this_run,1);
 same("authority provider partition",[a.prior_qualified_objects_copied,a.native_qualified_objects_copied,a.root361_qualified_objects_copied,a.root361_new_full_public_type_credit],[58,37,21,0]);
 for(const k of ["restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes"])same("authority zero "+k,a[k],0);
 same("authority retry/checker",[a.automatic_retry_allowed,a.separate_official_object_checker],[false,false]);
 same("selection schema/status",[s.schema,s.status],["P196_ORIGINAL_GUARD19_EXACT_SELECTION_V1","FIXED_FIVE_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY"]);
 same("selection exact manifest body",without(s,["schema","status"]),without(m,["schema","selection"]));
 same("fixed counts",m.counts,expectedCounts);same("generation paths",[m.workflow_path,m.checkpoint_root,m.activation_path],[".github/workflows/research-494839-original-guard19-once.yml","research/checkpoints/494839-original-guard19","research/checkpoints/494839-original-guard19/ACTIVATE.json"]);
 same("manifest retry/checker",[m.automatic_retry_allowed,m.separate_official_object_checker],[false,false]);
 test("literal helper embedded",source.includes(raw("helper")));same("context schema/status",[con.schema,con.status],["P196_GUARD19_EXACT_SOURCE_NONREENTRY_CONTEXT_V1","DATA_ONLY_NO_LEDGER_REWRITE"]);
 same("base803 exact",[base.count,base.consumed_source_ids.length,new Set(base.consumed_source_ids).size],[803,803,803]);same("nonreentry base pin",con.base_context,pinCache[refs.base]);
 same("original verified input",con.guard18_original_inputs,d.control_members.verified_inputs.pin);same("original cache",con.guard18_cache,d.cache);
 same("original prior batch pins",con.original_batches.slice(0,-1).map(x=>x.pin),vi.prior_batches);same("latest original batch pin",con.original_batches.at(-1).pin,d.batch);
 same("exact generations",con.original_batches.map(x=>x.generation),Array.from({length:18},(_,i)=>i+1));
 const entered=new Set(con.original_batches.flatMap(x=>x.entered.map(y=>y.source.git_blob)));
 same("exact entered count",[entered.size,con.original_entered_count],[87,87]);same("exact entered identities",[...entered].sort(),[...new Set(con.original_entered_source_ids)].sort());
 same("latest measured entry identities",con.original_batches.at(-1).entered.map(x=>x.source.git_blob),oldb.results.map(x=>x.source.git_blob));
 same("external exact source ids",[...con.external_source_ids].sort(),oldcache.root361_restored_rows.map(x=>x.source.git_blob).sort());
 const excluded=new Set([...base.consumed_source_ids,...entered,...con.external_source_ids]);
 same("exact911 source exclusions",[...excluded].sort(),[...con.excluded_source_ids].sort());same("unique911 count",[con.count,con.excluded_source_ids.length,new Set(con.excluded_source_ids).size],[911,911,911]);
 const targets=m.build_order,ids=targets.map(x=>x.source.git_blob);
 same("fixed exact current source order",ids,expectedSources);same("authority current IDs",[a.source_ids,a.new_guard_source_ids],[ids,ids]);same("unique five current identities",[targets.length,new Set(ids).size,new Set(targets.map(x=>x.module)).size],[5,5,5]);
 test("all current identities unconsumed",ids.every(x=>!excluded.has(x)));same("exact source bytes",targets.reduce((n,t)=>n+t.source.bytes,0),68704);
 same("type counts",targets.map(x=>x.public_type_count),[11,4,15,24,20]);same("audit counts",targets.map(x=>x.audits.length),[7,3,13,18,11]);
 same("graph schema",graph.schema,"P196_ORIGINAL_GUARD19_EXACT_DEPENDENCIES_V1");same("graph snapshot",graph.guard18_snapshot,m.guard18_snapshot);
 const providerFields=r=>Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,r[k]])),selectedFields=r=>Object.fromEntries(["index","module","source","imports"].map(k=>[k,r[k]]));
 same("graph exact providers",graph.providers,d.rows.map(providerFields));same("graph exact selection",graph.selected,targets.map(selectedFields));
 same("graph declared counts",graph.counts,{providers:58,native_providers:37,external_providers:21,selected:5,modules:63,missing:0,cycles:0,unnecessary_providers:0});
 const seen=new Set(["Std","Lean"]);
 for(const p of graph.providers){test("provider import order "+p.module,!seen.has(p.module)&&p.imports.every(x=>seen.has(x)));seen.add(p.module);}
 same("exact58 graph providers",seen.size-2,58);
 same("bundle schema/counts",[bundle.schema,bundle.rows.length,bundle.source_bytes,bundle.driver_bytes],["P196_ORIGINAL_GUARD19_COMPLETE_SOURCE_BUNDLE_V1",5,68704,32212]);
 same("types schema",types.schema,"P196_ORIGINAL_GUARD19_PUBLIC_TYPE_CONTRACTS_V1");same("type totals",types.counts,{modules:5,full_public_types:74,ordered_audits:52});same("type module count",types.new_modules.length,5);
 same("all full driver descriptors",types.drivers,m.new_source_public_type_audits);same("public driver map",m.public_type_audits_by_module,Object.fromEntries(targets.map(x=>[x.module,x.public_type_audit])));
 const importsOf=x=>[...x.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const forbidden=/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m;
 for(let i=0;i<targets.length;i++){
  const t=targets[i],row=bundle.rows[i],dr=t.public_type_audit,st=row.full_source,dt=row.full_driver,api=bySha[t.author_api.git_blob],peer=bySha[t.independent_peer.git_blob],db=t.driver_authority,dp=bySha[db.independent_peer.git_blob],bind=t.source_authority_binding,ta=t.type_authority,n="subject "+i+" "+t.module;
  same(n+" source whole hash",textPin(st),t.source);same(n+" driver whole hash",textPin(dt),dr.source);
  same(n+" exact index/role",[t.index,t.new_subject_index,row.index,t.role,row.role],[i,i,i,"new_guard_source","new_guard_source"]);
  same(n+" relative source",t.relative_source,t.module.replaceAll(".","/")+".lean");
  same(n+" bundle identities",[row.source,row.module,row.driver],[t.source,t.module,dr]);
  same(n+" source imports",importsOf(st),t.imports);test(n+" current topological order",!seen.has(t.module)&&t.imports.every(x=>seen.has(x)));
  same(n+" exact options",st.split("\n").filter(x=>x.startsWith("set_option ")),t.options);
  same(n+" literal source audit labels",st.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits);
  test(n+" qualified source audit resolution",t.literal_ordered_audits.length===t.audits.length&&t.literal_ordered_audits.every((cmd,z)=>cmd==="#print axioms "+t.audits[z]||cmd==="#print axioms "+t.audits[z].replace(t.module+".","")));
  test(n+" no source/driver bypass",!forbidden.test(st)&&!forbidden.test(dt));
  same(n+" API source identity",path(api,bind.api_source_path),t.source);same(n+" peer source identity",path(peer,bind.peer_source_path),t.source);same(n+" current source-peer status",peer.status,bind.peer_status);
  same(n+" peer driver identity",path(dp,db.peer_driver_path),dr.source);same(n+" current driver-peer status",dp.status,db.peer_status);same(n+" API driver identity",path(api,db.api_driver_path),dr.source);same(n+" API complete driver text",path(api,db.api_driver_text_path),dt);
  same(n+" review intake row",m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:bind,driver_authority:db});
  same(n+" honest source status",t.status,i<3?"FRESH_NEW_SOURCE_UNCOMPILED":"FRESH_MEASURED_SOURCE_REPAIR_UNCOMPILED");same(n+" proof evidence kind",t.evidence_kind,"LEAN_THEOREM_AND_DEFINITION_SOURCE");
  same(n+" types exact driver",dr,types.drivers[i]);same(n+" driver source path",dr.relative_source,dr.module.replaceAll(".","/")+".lean");same(n+" driver exact single import",importsOf(dt),[t.module]);same(n+" driver counts/names",[dr.public_type_count,dr.audits],[t.public_type_count,t.audits]);
  same(n+" literal driver audit labels",dt.split("\n").filter(x=>x.startsWith("#print axioms ")),dr.literal_ordered_audits);
  test(n+" qualified driver audit resolution",dr.literal_ordered_audits.length===dr.audits.length&&dr.literal_ordered_audits.every((cmd,z)=>cmd==="#print axioms "+dr.audits[z]||cmd==="#print axioms "+dr.audits[z].replace(t.module+".","")));
  same(n+" full example count",[...dt.matchAll(/^example\b/gm)].length,dr.public_type_count);
  let decls=path(api,ta.api_public_path);if(ta.filter_private)decls=decls.filter(x=>!x.private);
  const tr=types.new_modules[i];same(n+" type module identities",[tr.module,tr.source,tr.rows.length,decls.length],[t.module,t.source,t.public_type_count,t.public_type_count]);
  for(let z=0;z<tr.rows.length;z++){
   const ct=tr.rows[z],dc=decls[z],cn=n+" type "+z+" "+ct.name;
   same(cn+" complete author contract",ct.author_declaration,dc);
   same(cn+" header and name",[ct.complete_type_header,ct.name],[dc[ta.header_key],dc[ta.name_key]]);
   test(cn+" source header literal",st.includes(ct.complete_type_header));test(cn+" driver example literal",dt.includes(ct.example)&&ct.example.startsWith("example")&&ct.example.includes(ct.name));
  }
  same(n+" interface source/driver/counts",[it.source_order[i].index,it.source_order[i].module,it.source_order[i].source,it.source_order[i].driver,it.source_order[i].public_types,it.source_order[i].ordered_audits,it.source_order[i].source_peer],[i,t.module,t.source,dr.source,t.public_type_count,t.audits.length,t.independent_peer]);
  seen.add(t.module);
 }
 const all=new Map([...graph.providers,...graph.selected].map(x=>[x.module,x])),reached=new Set();
 function visit(n){if(n==="Std"||n==="Lean"||reached.has(n))return;test("reachable module present "+n,all.has(n));if(!all.has(n))return;reached.add(n);for(const x of all.get(n).imports)visit(x);}
 targets.forEach(t=>visit(t.module));same("complete necessary cone",[...reached].sort(),[...all.keys()].sort());same("necessary module count",reached.size,63);
 same("exact graph module order",graph.module_order,[...graph.providers,...graph.selected].map(x=>x.module));
 for(const k of ["controller_inverse","workflow_inverse","restorer_inverse"]){
  for(const ch of j(k).changes){let forward=ch.before.text,ok=true;for(const r of ch.regions){if(forward.slice(r.start,r.start+r.delete.length)!==r.delete){ok=false;break;}forward=forward.slice(0,r.start)+r.insert+forward.slice(r.start+r.delete.length);}same(k+" whole before pin "+ch.name,textPin(ch.before.text),ch.before.pin);same(k+" whole after pin "+ch.name,textPin(ch.after.text),ch.after.pin);test(k+" exact forward "+ch.name,ok&&forward===ch.after.text);let back=ch.after.text;for(const r of [...ch.regions].reverse()){if(back.slice(r.start,r.start+r.insert.length)!==r.insert){ok=false;break;}back=back.slice(0,r.start)+r.delete+back.slice(r.start+r.insert.length);}test(k+" exact reverse "+ch.name,ok&&back===ch.before.text);}
 }
 same("controller before exact executed18",j("controller_inverse").changes[0].before.text,raw("old_controller"));same("controller after exact current",j("controller_inverse").changes[0].after.text,source);
 same("workflow before executed18",j("workflow_inverse").changes[0].before.text,raw("old_workflow"));same("workflow after current",j("workflow_inverse").changes[0].after.text,raw("workflow"));
 same("helper addition exact",j("restorer_inverse").changes[0].after.text,raw("helper"));same("descriptor addition exact",j("restorer_inverse").changes[1].after.text,raw("descriptor"));
 const oldBodies=topLevelBodies(raw("old_controller")),newBodies=topLevelBodies(source),changed=["activation_guard","validate_inputs","main"],added=["select_path","restore_guard18_subset"];
 for(const x of newBodies){const old=oldBodies.find(y=>y.name===x.name);if(!changed.includes(x.name)&&!added.includes(x.name))same("literal retained body "+x.name,x.body,old?.body);}
 same("only current/additive body names",newBodies.filter(x=>!oldBodies.some(y=>y.name===x.name)).map(x=>x.name),added);
 same("activation guard generation only",newBodies.find(x=>x.name==="activation_guard").body,oldBodies.find(x=>x.name==="activation_guard").body.replaceAll("original-guard18","original-guard19"));
 same("literal restoration body",newBodies.find(x=>x.name==="restore_guard18_subset").body,raw("helper").replace(/\s+$/,"")+"\n");
 same("literal final failure/emission boundary",source.slice(newBodies.find(x=>x.name==="main").end),raw("old_controller").slice(oldBodies.find(x=>x.name==="main").end));
 const main=newBodies.find(x=>x.name==="main").body,validate=newBodies.find(x=>x.name==="validate_inputs").body;
 const boundaries=[
 ["restore before runtime","ready,restored=restore_guard18_subset(m,imports)",main.indexOf("ready,restored=restore_guard18_subset(m,imports)")<main.indexOf("lean=install_runtime(m)")],
 ["blocked scopes uninvoked",'\"status\":\"EXPLICIT_UNINVOKED\"',true],
 ["current source origin",'"origin":"ORIGINAL_GUARD19_SOURCE_BUILD"',true],
 ["type failure removes import object",'final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()',true],
 ["readiness follows full PASS",'if final["status"]=="PASS":',main.indexOf('if final["status"]=="PASS":')>main.indexOf('if audit["status"]!="PASS":')],
 ["exact object recheck after type",'check(dest.read_bytes(),receipt["candidate_object"],"Object unchanged by imported-type audit")',true],
 ["complete five result partition","len(results)+len(uninvoked)==5",true],
 ["one driver per successful source",'len(type_results)==sum(r["original"]["status"]=="PASS" for r in results)',true],
 ["no current provider call","dependency_calls==0",true],
 ["terminal success exact five",'return 0 if len(results)==5 and all(r["usable_fresh_object"] for r in results) else 1',true]
 ];
 for(const [n,fragment,ordering]of boundaries)test("manual entry boundary "+n,main.includes(fragment)&&ordering);
 test("current main only one source entry site",(main.match(/invoke_original_guard\(/g)||[]).length===1);
 test("current main only one type entry site",(main.match(/import_type_audit\(/g)||[]).length===1);
 test("current main no old restorer call",!/\brestore_original_guard\d/.test(main));
 test("current validation exact helpers",validate.includes('helper in Path(__file__).read_text(encoding="utf-8")'));
 same("template disabled exact pins",[tmplt.controller,tmplt.authority,tmplt.manifest,tmplt.selection,tmplt.workflow],[pinCache[refs.controller],pinCache[refs.authority],pinCache[refs.manifest],pinCache[refs.selection],pinCache[refs.workflow]]);
 test("template has no activation stage",tmplt.stage_commit===null||tmplt.stage_commit==="UNSET");
 return {schema:"P196_GUARD19_CURRENT_CONTROL_INDEPENDENT_STATIC_CHECKS_V1",scope:"Whole text and data compatibility only; no execution of reviewed Python, Lean, providers or drivers",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
