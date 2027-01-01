/* Guard33 independent text-only peer checker. The caller supplies immutable text/JSON inputs. No endpoint, native, source, provider, helper or controller execution. */
/* Pure result observer. No network, compiler, controller, subprocess, ref or ledger action. readMember reads already recovered original bytes only. */
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}

export const checkIntake = function(m,bundle,types,graph,owner,apis,parent,canonical,textPin){
 const out=[];const ck=(label,v,scope={})=>out.push({label,pass:!!v,...scope});
 const eq=(a,b)=>canonical(a)===canonical(b),get=(d,p)=>p.reduce((v,k)=>v[k],d),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const lines=s=>s.split("\n");const audit=s=>lines(s).filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));const options=s=>lines(s).filter(x=>x.startsWith("set_option "));
 const code=s=>{let out="",i=0,depth=0,quoted=false,escaped=false;while(i<s.length){const c=s[i],pair=s.slice(i,i+2);if(depth){if(pair==="/-"){depth++;out+="  ";i+=2;}else if(pair==="-/"){depth--;out+="  ";i+=2;}else{out+=c==="\n"?"\n":" ";i++;}}else if(quoted){out+=c;i++;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;}else if(pair==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else if(pair==="/-"){depth=1;out+="  ";i+=2;}else{out+=c;i++;if(c==='"')quoted=true;}}if(depth)throw Error("unclosed comment");return out;};
 const ban=/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m;
 ck("14_targets",m.build_order.length===14);ck("63_types",types.rows.length===63);ck("54_providers",graph.providers.length===54);
 let seen=new Set(["Std"]),sourceBytes=0,driverBytes=0,typeCount=0,auditCount=0;
 for(const p of graph.providers){ck("provider_topology_"+p.module,!seen.has(p.module)&&p.imports.every(n=>seen.has(n)));seen.add(p.module);}
 for(let i=0;i<m.build_order.length;i++){
 const t=m.build_order[i],row=bundle.rows[i],src=row.full_source,drv=row.full_driver,d=t.public_type_audit,api=apis[t.author_api.git_blob],peer=apis[t.independent_peer.git_blob],sb=t.source_authority_binding,db=t.driver_authority,ta=apis[db.api.git_blob],dp=apis[db.independent_peer.git_blob],scope={source_index:i,module:t.module};
 const C=(k,v)=>ck(k,v,scope);
 C("current_index",t.index===i&&t.new_subject_index===i&&row.index===i);
 C("whole_source_identity",eq(textPin(src),t.source));C("whole_driver_identity",eq(textPin(drv),d.source));
 C("source_bundle_metadata",row.module===t.module&&row.role===t.role&&t.role==="new_guard_source"&&eq(row.source,t.source)&&eq(row.driver,d));
 C("module_path",t.relative_source===t.module.replaceAll(".","/")+".lean"&&d.relative_source===d.module.replaceAll(".","/")+".lean");
 C("selected_topology",!seen.has(t.module)&&t.imports.every(n=>seen.has(n)));
 C("actual_imports",eq(imports(src),t.imports)&&eq(imports(drv),[t.module]));
 C("literal_options",eq(options(src),t.options));
 C("source_audit_literals",eq(audit(src),t.literal_ordered_audits));
 C("source_audit_names",t.literal_ordered_audits.length===t.audits.length&&t.literal_ordered_audits.every((cmd,j)=>cmd===t.audits[j]||cmd===t.audits[j].replace(new RegExp("^"+t.audit_namespace.replaceAll(".","\\.")+"\\."),"")));
 C("driver_audit_literals",eq(audit(drv),d.literal_ordered_audits));
 C("driver_audit_names",d.literal_ordered_audits.length===d.audits.length&&d.literal_ordered_audits.every((cmd,j)=>cmd===d.audits[j]||cmd===d.audits[j].replace(new RegExp("^"+t.audit_namespace.replaceAll(".","\\.")+"\\."),"")));
 C("driver_source_audit_agreement",eq(d.audits,t.audits)&&d.public_type_count===t.public_type_count);
 C("no_source_or_type_bypass",!ban.test(code(src))&&!ban.test(code(drv)));
 C("exact_api_source",eq(pin(get(api,sb.api_source_path)),t.source));
 C("exact_source_peer",eq(pin(get(peer,sb.peer_source_path)),t.source)&&peer.status===sb.peer_status);
 if(sb.prior_whole_peer){const h=sb.prior_whole_peer,hp=apis[h.document.git_blob];C("historical_whole_source_peer",hp.status===h.status&&eq(pin(get(hp,h.source_path)),pin(get(peer,sb.delta_prior_source_path)))&&eq(pin(get(hp,h.driver_path)),d.source));}
 C("exact_driver_peer",eq(pin(get(dp,db.peer_driver_path)),d.source)&&dp.status===db.peer_status);
 C("exact_driver_api",eq(pin(get(ta,db.api_driver_path)),d.source));
 C("complete_driver_api_text",db.api_driver_text_path===null||get(ta,db.api_driver_text_path)===drv);
 C("review_records",eq(m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:sb,driver_authority:db}));
 C("uncompiled_status",t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
 C("full_example_count",[...drv.matchAll(/^example\b/gm)].length===t.public_type_count);
 const all=get(api,t.type_authority.declarations_path),decls=t.type_authority.public_predicate==="NOT_PRIVATE"?all.filter(x=>!x.private):all.filter(x=>x.visibility==="public");
 const cs=types.rows.filter(x=>x.source_index===i),tm=types.modules[i];
 C("full_type_module",tm.source_index===i&&tm.module===t.module&&tm.namespace===t.audit_namespace&&eq(tm.source,t.source)&&eq(tm.driver,d.source)&&eq(tm.api,t.author_api)&&eq(tm.type_api,db.api));
 C("type_module_audits",eq(tm.source_literal_audits,t.literal_ordered_audits)&&eq(tm.driver_literal_audits,d.literal_ordered_audits)&&eq(tm.ordered_qualified_audits,t.audits));
 C("public_declaration_coverage",cs.length===decls.length&&cs.length===tm.public_type_count&&cs.length===t.public_type_count);
 for(let j=0;j<cs.length;j++){const c=cs[j],dec=decls[j],typed=get(ta,c.type_contract_path),head=c.complete_source_header,ex=c.complete_imported_example;
 const T=(k,v)=>ck(k,v,{...scope,type_index:j,qualified_name:c.qualified_name});
 T("literal_declaration_locator",eq(get(api,c.source_declaration_path),dec));
 T("complete_declaration",dec[c.source_declaration_text_key]===c.complete_source_declaration&&dec[c.source_declaration_name_key]===c.source_declaration_name&&c.complete_source_declaration.startsWith(head)&&src.includes(c.complete_source_declaration));
 T("current_type_owner",c.type_index===j&&c.module===t.module&&eq(c.source,t.source)&&eq(c.driver,d.source)&&eq(c.api,t.author_api)&&eq(c.type_api,db.api));
 T("complete_typed_header",typed[c.type_header_key]===head);
 const fulltype=Object.hasOwn(typed,"full_type")?typed.full_type:Object.hasOwn(typed,"complete_type")?typed.complete_type:typed.complete_source_type;
 T("complete_type",fulltype===c.complete_source_type);
 T("qualified_name",(Object.hasOwn(typed,"qualified_name")?typed.qualified_name:typed.name)===c.qualified_name);
 T("source_header_extent",src.slice(c.source_header_start_utf16,c.source_header_end_utf16)===head);
 T("driver_example_extent",drv.slice(c.driver_example_start_utf16,c.driver_example_end_utf16)===ex);
 T("header_identity",eq(textPin(head),c.source_header_identity));
 T("example_identity",eq(textPin(ex),c.imported_example_identity));
 T("qualified_or_exact_relative_application",ex.startsWith("example")&&(ex.includes(c.qualified_name)||(c.qualified_name===c.namespace+"."+c.source_declaration_name&&ex.includes(c.source_declaration_name))));
 const ek=["imported_example","complete_imported_example","full_example","full_imported_example"].find(k=>Object.hasOwn(typed,k));
 T("whole_reviewed_imported_example",ek?ex===typed[ek]:ex==="example :\n  ("+fulltype.replaceAll("\n","\n   ")+") :=\n  @"+c.qualified_name);
 }
 sourceBytes+=t.source.bytes;driverBytes+=d.source.bytes;typeCount+=t.public_type_count;auditCount+=t.audits.length;seen.add(t.module);
 const old=parent.build_order.find(x=>x.module===t.module);if(old&&i>=2&&i<=12){const expected={...old,index:i,new_subject_index:i};C("uninvoked_target_semantics_retained",eq({...t,author_api:old.author_api,independent_peer:old.independent_peer,source_authority_binding:old.source_authority_binding,driver_authority:old.driver_authority,type_authority:old.type_authority},expected));}
 }
 ck("exact_totals",sourceBytes===176833&&driverBytes===77365&&typeCount===63&&auditCount===49);
 const rows=[...graph.providers,...graph.selected],by=new Map(rows.map(x=>[x.module,x])),reach=new Set();const visit=n=>{if(n==="Std"||reach.has(n))return;if(!by.has(n))throw Error("missing "+n);reach.add(n);for(const x of by.get(n).imports)visit(x);};for(const t of m.build_order)visit(t.module);
 ck("68_exact_necessary_modules",reach.size===68&&reach.size===by.size);ck("topological_module_order",eq(graph.module_order,rows.map(x=>x.module)));
 ck("owner54_provider_projection",eq(owner.current_owners.slice(0,54).map(({module,source,object,imports,kind,transport_kind})=>({module,source,object,imports,kind,transport_kind})),graph.providers));
 ck("owner14_selected_projection",eq(owner.current_owners.slice(54).map(({module,source,imports})=>({module,source,imports})),m.build_order.map(({module,source,imports})=>({module,source,imports}))));
 return out;
};
export const checkActual = function(x){
 const checks=[],canon=v=>JSON.stringify(v,(_k,z)=>z&&typeof z==="object"&&!Array.isArray(z)?Object.fromEntries(Object.keys(z).sort().map(k=>[k,z[k]])):z),eq=(a,b)=>canon(a)===canon(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const ck=(label,pass,detail)=>checks.push({label,pass:!!pass,...(!pass?{detail}: {})});
 const {m,a,c,prev,b,inv,cust,adopt,desc,markers,contextPin,previousPin}=x;
 ck("exact_current_consumption_pin",eq(m.current_consumption_context,p3(contextPin)));
 ck("context_schema",c.schema==="P196_GUARD33_CURRENT_CONSUMPTION_CONTEXT_V1");
 ck("context_original_status",c.status==="CURRENT_AFTER_COMPLETE_ORIGINAL32_PARTITION");
 ck("context_prior_full_pin",eq(c.prior_context,p3(previousPin)));
 ck("prior947",prev.count===947&&prev.excluded_source_ids.length===947&&new Set(prev.excluded_source_ids).size===947);
 ck("context947_to953",c.prior_count===947&&c.count===953&&c.excluded_source_ids.length===953&&new Set(c.excluded_source_ids).size===953);
 const sn=m.guard32_consumption_snapshot;
 for(const [field,member] of [["guard32_batch","batch"],["guard32_adoption","adoption"],["guard32_inventory","inventory"],["guard32_observation","observation"]])ck("context_snapshot_"+field,eq(c[field],sn[member]));
 ck("snapshot_descriptor_authorities",eq(desc.authorities,sn));
 ck("adoption_status",adopt.status==="VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS");
 ck("adoption_four_indices",eq(adopt.source_and_type_admissions.map(r=>r.index),[0,1,2,15]));
 ck("adoption_zero_findings",eq(adopt.findings,[]));
 ck("adoption_observer",eq(adopt.observer_result,sn.observation));
 ck("adoption_custody",eq(adopt.custody,sn.custody));
 ck("custody_inventory",eq(cust.inventory,sn.inventory));
 ck("custody_batch_cache",eq(cust.batch,sn.batch)&&eq(cust.cache,sn.cache));
 ck("custody_original_run_head",cust.run_id===b.run_id&&cust.activation_commit===b.head);
 ck("actual_batch_scope",b.schema==="P196_ORIGINAL_GUARD32_COMPLETE_BATCH_V1"&&b.task==="root494839-original-guard32");
 ck("actual_batch_six_entries",b.source_compiler_invocations===6&&b.new_guard_source_compiler_invocations===6);
 ck("actual_batch_four_type_entries",b.imported_type_audit_compiler_invocations===4&&b.imported_type_audit_results.length===4);
 for(const k of ["restored_provider_compiler_invocations","dependency_cache_compiler_invocations","new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","historical_registry_or_ledger_writes"])ck("actual_zero_"+k,b[k]===0);
 ck("entered_same_adoption",eq(c.entered_guard32,adopt.consumed));
 ck("entered_indices",eq(c.entered_guard32.map(r=>r.index),[0,1,2,3,4,15])&&eq(b.results.map(r=>r.index),[0,1,2,3,4,15]));
 ck("entered_sources",eq(c.entered_guard32.map(r=>r.source),b.results.map(r=>p3(r.source))));
 ck("entered_statuses",eq(b.results.map(r=>r.status),["PASS","PASS","PASS","REJECTED","REJECTED","PASS"]));
 ck("entered_original_statuses",eq(b.results.map(r=>r.original.status),["PASS","PASS","PASS","REJECTED","REJECTED","PASS"]));
 ck("entered_object_eligibility",eq(b.results.map(r=>r.usable_fresh_object),[true,true,true,false,false,true]));
 ck("actual_imported_type_statuses",b.imported_type_audit_results.every(r=>r.status==="PASS"));
 ck("entered_count",c.entered_guard32_count===6);
 ck("exact_sorted_union",eq(c.excluded_source_ids,[...prev.excluded_source_ids,...c.entered_guard32.map(r=>r.source.git_blob)].sort()));
 ck("uninvoked_same_adoption",eq(c.guard32_uninvoked,adopt.uninvoked));
 ck("uninvoked_indices",eq(c.guard32_uninvoked.map(r=>r.index),[5,6,7,8,9,10,11,12,13,14,16])&&eq(b.uninvoked.map(r=>r.index),[5,6,7,8,9,10,11,12,13,14,16]));
 ck("uninvoked_sources",eq(c.guard32_uninvoked.map(r=>r.source),b.uninvoked.map(r=>p3(r.source))));
 const members=new Map(inv.files.map(r=>[r.path,r.pin]));
 ck("inventory_batch_member",eq(members.get("control_evidence/BATCH_RECEIPT.json"),sn.batch));
 ck("inventory_cache_member",eq(members.get("control_evidence/FRESH_CACHE_MANIFEST.json"),sn.cache));
 for(const r of c.entered_guard32){const folder="source_"+r.index,mp=markers["entered_"+r.index],sp=markers["started_"+r.index],mk=mp.doc,st=sp.doc;
  ck(folder+"_consumption_inventory",eq(members.get(folder+"/SOURCE_CONSUMED.json"),r.marker)&&eq(p3(mp.pin),r.marker));
  ck(folder+"_process_inventory",eq(members.get(folder+"/PROCESS_STARTED.json"),p3(sp.pin)));
  ck(folder+"_exact_source",eq(p3(mk.target.source),r.source)&&eq(p3(st.source),r.source));
  ck(folder+"_consumption_status",mk.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&mk.reentry_allowed===false&&r.reentry_allowed===false);
  ck(folder+"_actual_process",st.module===r.module&&st.new_guard_source_compiler_invocations===1&&st.dependency_cache_compiler_invocations===0);
 }
 for(const r of c.guard32_uninvoked){const folder="source_"+r.index,old=b.uninvoked.find(z=>z.index===r.index),u=markers["uninvoked_"+r.index];
  ck(folder+"_uninvoked_inventory",eq(members.get(folder+"/UNINVOKED.json"),r.evidence.uninvoked)&&eq(p3(u.pin),r.evidence.uninvoked));
  ck(folder+"_uninvoked_literal",eq(u.doc,old));
  ck(folder+"_blocked_zero_calls",old.status===r.status&&r.status==="EXPLICIT_UNINVOKED"&&old.compiler_invocations===0&&old.blocked_imports.length>0);
  ck(folder+"_no_entry_markers",!members.has(folder+"/SOURCE_CONSUMED.json")&&!members.has(folder+"/PROCESS_STARTED.json"));
  ck(folder+"_still_selected",m.build_order.some(t=>t.module===r.module&&eq(t.source,r.source)));
  ck(folder+"_not_consumed",!c.excluded_source_ids.includes(r.source.git_blob));
 }
 ck("all14_disjoint953",m.build_order.length===14&&m.build_order.every(t=>!c.excluded_source_ids.includes(t.source.git_blob)));
 ck("currentids_authority",eq(a.source_ids,m.build_order.map(t=>t.source.git_blob))&&eq(a.new_guard_source_ids,a.source_ids));
 ck("admitted_objects_not_selected",adopt.source_and_type_admissions.every(r=>!m.build_order.some(t=>t.source.git_blob===r.source.git_blob)));
 for(const [j,r]of desc.providers.entries()){const q=adopt.source_and_type_admissions[j];ck("copied32_"+j+"_original",r.original_index===q.index&&r.index===50+j&&r.module===q.module&&eq(r.source,q.source)&&eq(r.object,q.object)&&eq(r.driver,q.driver));}
 ck("newfour_retention_specs",eq(m.adopted_guard32_retention,desc.providers.map(p=>({path:p.retained_path,pin:p.object}))));
 ck("four_bytes",desc.providers.reduce((s,r)=>s+r.object.bytes,0)===2132680);
 return checks;
};
export const checkIntegration = function(x){
 const checks=[],eq=(a,b)=>JSON.stringify(a,(_k,z)=>z&&typeof z==="object"&&!Array.isArray(z)?Object.fromEntries(Object.keys(z).sort().map(k=>[k,z[k]])):z)===JSON.stringify(b,(_k,z)=>z&&typeof z==="object"&&!Array.isArray(z)?Object.fromEntries(Object.keys(z).sort().map(k=>[k,z[k]])):z),ck=(label,pass)=>checks.push({label,pass:!!pass});
 const defs=raw=>{const ms=[...raw.matchAll(/^(def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];return ms.map((m,i)=>{let e=i+1<ms.length?ms[i+1].index:raw.indexOf('\nif __name__==',m.index);if(e<0)e=raw.length;return {name:m[2],text:raw.slice(m.index,e).trimEnd()};});};
 const bd=defs(x.before),cd=defs(x.controller),old=new Map(bd.map(r=>[r.name,r.text])),now=new Map(cd.map(r=>[r.name,r.text]));
 ck("33_prior_and34_current_functions",bd.length===33&&cd.length===34);
 ck("exact_new_function",eq(cd.filter(r=>!old.has(r.name)).map(r=>r.name),["restore_adopted_guard32"]));
 ck("no_removed_functions",bd.every(r=>now.has(r.name)));
 const changed=["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"];
 for(const r of bd)if(!changed.includes(r.name))ck("literal_function_"+r.name,now.get(r.name)===r.text);
 ck("activation_only_temp_generation",now.get("activation_guard")===old.get("activation_guard").replaceAll("original-guard32-ACTIVATE.json","original-guard33-ACTIVATE.json"));
 ck("exact_validator_section",now.get("validate_inputs")===x.validate.trimEnd());
 ck("exact_main_section",now.get("main")===defs(x.main).find(r=>r.name==="main").text);
 ck("exact_finalizer_section",now.get("finalize_prior_cloud_inventory")===x.finalizer.trimEnd());
 ck("exact_closed_saved54_helper",now.get("restore_adopted_guard32")===x.helper.trimEnd());
 ck("closed_helper_pin",eq(x.helperPin,x.savedPeer.subject.helper));
 ck("closed_descriptor_pin",eq(x.descriptorPin,x.savedPeer.subject.descriptor));
 ck("closed_saved54_no_findings",Array.isArray(x.savedPeer.checks?.findings)?x.savedPeer.checks.findings.length===0:/CLOSED/.test(x.savedPeer.status));
 const oldLoop=old.get("main").slice(old.get("main").indexOf('    for index,target in enumerate(m["build_order"]):'),old.get("main").indexOf('    dependency_calls='));
 const newLoop=x.main.slice(x.main.indexOf('    for index,target in enumerate(m["build_order"]):'),x.main.indexOf('    dependency_calls='));
 ck("whole_source_type_disposition_loop_literal",newLoop===oldLoop.replaceAll("ORIGINAL_GUARD32_SOURCE_BUILD","ORIGINAL_GUARD33_SOURCE_BUILD"));
 ck("whole_exception_finally_literal",x.controller.slice(x.controller.indexOf('\nif __name__=='))===x.before.slice(x.before.indexOf('\nif __name__==')));
 const calls=["restore_saved38","restore_adopted_guard25","restore_adopted_guard26","restore_adopted_guard27","restore_adopted_guard28","restore_saved_affine","restore_adopted_guard30","restore_adopted_guard31","restore_adopted_guard32","lean=install_runtime","for index,target"];
 const pos=calls.map(k=>x.main.indexOf(k));ck("all_restoration_before_source_entry",pos.every((p,j)=>p>=0&&(j===0||p>pos[j-1])));
 ck("saved54_counts_before_runtime",x.main.indexOf('len(ready)==len(restored)==54')<x.main.indexOf('lean=install_runtime')&&x.main.includes('len(native_restored)==29 and len(external_restored)==25')&&x.main.includes('sum(r["object"]["bytes"] for r in restored)==37465576'));
 ck("source_ready_after_type_pass",newLoop.indexOf('if final["status"]=="PASS":')<newLoop.indexOf('ready[target["module"]]')&&newLoop.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
 ck("blockers_are_uninvoked_zero",newLoop.includes('if blockers:')&&newLoop.includes('"status":"EXPLICIT_UNINVOKED","blocked_imports":blockers,"compiler_invocations":0'));
 ck("exact_batch_cache_new_snapshot_twice",(x.main.match(/"guard32_consumption_snapshot":m\["guard32_consumption_snapshot"\]/g)||[]).length===2);
 ck("exact_batch_cache_added_result_twice",(x.main.match(/"adopted_guard32_restore_result":adopted32/g)||[]).length===2);
 ck("source_type_accounting",x.main.includes('len(results)+len(uninvoked)==len(m["build_order"])')&&x.main.includes('len(type_results)==sum(r["original"]["status"]=="PASS" for r in results)'));
 const pre='    adopted32=None\n',start=x.finalizer.indexOf(pre),beforeStart=old.get("finalize_prior_cloud_inventory").indexOf('    missing=');
 ck("whole_prior_retention_readers_literal",start>=0&&x.finalizer.slice(0,start)===old.get("finalize_prior_cloud_inventory").slice(0,beforeStart));
 const tail=x.finalizer.slice(start);
 for(const needle of ['CURRENT_MANIFEST["adopted_guard32_retention"]','path.read_bytes(),spec["pin"]','spec["path"] not in PRIOR_CARRIER_ALLOWLIST','spec["path"] not in OMITTED_PRIOR_CLOUD_FILES','result["schema"]=="P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1"','result["descriptor"]==CURRENT_MANIFEST["adopted_guard32_descriptor"]','result["new_source_provider_or_type_invocations"]==0','result["new_external_archive_acquisitions"]==0','sum(r["pin"]["bytes"] for r in rows)==2132680','all(r["retained"] and r["fully_emitted"] for r in rows)','adopted32 is not None and adopted32["complete"]','"new_source_type_object_payloads_omitted":0'])ck("retention_"+needle,tail.includes(needle));
 ck("current_temp_writer_reader",x.workflow.includes('"original-guard33-ACTIVATE.json"')&&now.get("activation_guard").includes('"original-guard33-ACTIVATE.json"'));
 ck("current_controller_writer_executor",x.workflow.includes('"original-guard33-controller.py"')&&x.workflow.includes('original-guard33-controller.py"'));
 ck("uppercase_stage_controller",now.get("activation_guard").includes('CHECKPOINT_ROOT+"/CONTROLLER.py"')&&x.interface.primary_paths.controller.endsWith("/CONTROLLER.py"));
 ck("no_stale_active_temp32",!x.controller.includes('"original-guard32-ACTIVATE.json"')&&!x.workflow.includes("original-guard32-"));
 ck("artifact_root_current",x.workflow.includes("p196-original-guard33-")&&x.controller.includes('("p196-original-guard33-"+os.environ["GITHUB_RUN_ID"])'));
 ck("workflow_upload_always",x.workflow.includes("if: always()"));
 ck("current_path_manifest_interface",x.m.workflow_path===x.interface.primary_paths.workflow&&x.m.activation_path===x.interface.primary_paths.activation&&x.interface.primary_paths.manifest===x.m.checkpoint_root+"/MANIFEST.json");
 ck("authority_schema",x.a.schema==="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");
 ck("disabled_inert",x.a.status==="DISABLED_REVIEW_REQUIRED"&&x.a.execution_authorized===false);
 for(const [k,v]of Object.entries(x.m))if(k in x.a&&!["schema","selection"].includes(k))ck("authority_manifest_shared_"+k,eq(v,x.a[k]));
 ck("selection_manifest_exact",eq(Object.fromEntries(Object.entries(x.m).filter(([k])=>!["schema","selection"].includes(k))),Object.fromEntries(Object.entries(x.s).filter(([k])=>!["schema","status"].includes(k)))));
 ck("selection_inert",x.s.status==="FIXED_FOURTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY");
 for(const k of Object.keys(x.parentM).filter(k=>/^(adopted_guard|guard\d+_(?:consumption_)?snapshot|saved_affine|prior_descriptor|saved_carrier_catalog|restoration_helper)/.test(k)))ck("literal_inherited_manifest_"+k,eq(x.m[k],x.parentM[k]));
 for(const r of x.g.providers){const p=x.pool.providers.find(p=>p.module===r.module);ck("provider54_actual_"+r.module,!!p&&eq(r.source,p.source)&&eq(r.object,p.object)&&eq(r.imports,p.imports)&&(p.kind!==undefined?r.kind===p.kind:p.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&r.kind==="ORIGINAL_GUARD32_SOURCE_AND_TYPES_PASS"));}
 ck("new32_transport_last4",x.g.providers.slice(50).every(r=>r.transport_kind==="ADOPTED_GUARD32_RAW_GIT_PROVIDER"));
 return checks;
};
export const checkCorrection = function(x,H){
 const checks=[],eq=(a,b)=>H.canonical(a)===H.canonical(b),ck=(label,pass)=>checks.push({label,pass:!!pass}),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const iv=(d,label)=>{ck(label+"_before_identity",eq(H.textPin(d.before_utf8),p3(d.before)));ck(label+"_after_identity",eq(H.textPin(d.after_utf8),p3(d.after)));let s=d.before_utf8;for(const [j,r]of d.regions.entries()){ck(label+"_forward_region_"+j,s.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);s=s.slice(0,r.start_utf16)+r.after+s.slice(r.start_utf16+r.before.length);}ck(label+"_whole_forward",s===d.after_utf8);for(let j=d.regions.length-1;j>=0;j--){const r=d.regions[j];ck(label+"_reverse_region_"+j,s.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);s=s.slice(0,r.start_utf16)+r.before+s.slice(r.start_utf16+r.after.length);}ck(label+"_whole_reverse",s===d.before_utf8);};
 for(const [j,d]of x.correction.documents.entries())iv(d,"narrow_document_"+j);
 for(const [k,d]of Object.entries(x.parentInverses))iv(d,"current_parent_"+k);
 const before='consumed["status"]=="VERIFIED_ACTUAL_ENTERED_SOURCE_UNION_ONLY"',after='consumed["status"]=="CURRENT_AFTER_COMPLETE_ORIGINAL32_PARTITION"';
 ck("sole_controller_semantic_change",x.newController===x.oldController.replace(before,after));
 ck("sole_validate_semantic_change",x.newValidate===x.oldValidate.replace(before,after));
 ck("literal_status_matches_actual",x.actualContext.status==="CURRENT_AFTER_COMPLETE_ORIGINAL32_PARTITION"&&x.newValidate.includes(after)&&!x.newValidate.includes(before));
 ck("no_context_source_data_changes",["manifest","selection","authority","bundle","types","graph","owner","main","finalizer","main_inverse","finalizer_inverse","data_inverse","data_inverse_codec"].every(k=>eq(x.oldInterface.artifacts[k],x.newInterface.artifacts[k])));
 ck("interface_corrected_controller",eq(x.newInterface.artifacts.controller,H.textPin(x.newController)));
 ck("interface_corrected_validation",eq(x.newInterface.artifacts.validate,H.textPin(x.newValidate)));
 ck("interface_corrected_workflow",eq(x.newInterface.artifacts.workflow,H.textPin(x.newWorkflow)));
 const cpin=p3(x.newInterface.artifacts.controller),oldcpin=p3(x.oldInterface.artifacts.controller);
 ck("workflow_only_controller_pin",x.newWorkflow===x.oldWorkflow.replace(JSON.stringify(oldcpin),JSON.stringify(cpin)));
 const t={...x.oldTemplate,controller:x.newInterface.artifacts.controller,workflow:x.newInterface.artifacts.workflow};
 ck("template_only_two_pins",eq(t,x.newTemplate));
 ck("template_inert",x.newTemplate.stage_commit===null&&x.newTemplate.status==="DISABLED_TEMPLATE_NOT_ACTIVATION"&&x.newTemplate.automatic_retry_allowed===false);
 ck("concrete_finding_bound",JSON.stringify(x.correction).includes(x.finding.git_blob)&&JSON.stringify(x.newInterface).includes(x.finding.git_blob));
 ck("old_freeze_retained",JSON.stringify(x.correction).includes("9aa5bc877bc1419461f004c5bfd67541c3d805f3")&&JSON.stringify(x.newInterface).includes("9aa5bc877bc1419461f004c5bfd67541c3d805f3"));
 return checks;
};
export { textPin, canonical };
