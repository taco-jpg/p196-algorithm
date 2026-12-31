// Independent static Guard18 review. Only UTF8 hashes, text and JSON are evaluated.
// No reviewed Python, Lean, helper, controller, or imported driver is executed.
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>equal(v,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&equal(a[k],b[k]));}
function sha256Text(s){return sha256(utf8(s));}

function pythonDefinitions(raw){
 const starts=[...raw.matchAll(/^(def|class)\s+([A-Za-z_]\w*)\b/gm)].map(x=>({kind:x[1],name:x[2],start:x.index}));
 const out=[];
 for(const x of starts){let end=raw.length;const nextLine=raw.indexOf("\n",x.start)+1;const tail=raw.slice(nextLine);const re=/^[^\s#]/gm;const match=re.exec(tail);if(match)end=nextLine+match.index;let source=raw.slice(x.start,end).trimEnd()+"\n";out.push({...x,source});}
 return out;
}
function guard18CodeChecks(M,H,parse){
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const eq=(a,b)=>H.equal(a,b),samePin=(a,b)=>eq(pin(a),pin(b));
 function inverse(label,before,after,ops){
  let s=before;
  ops.forEach((o,i)=>{let p=o.before_start_utf16;ck(label+" forward region "+i,s.slice(p,p+o.before.length)===o.before);s=s.slice(0,p)+o.after+s.slice(p+o.before.length);});
  ck(label+" whole forward",s===after);
  for(let i=ops.length-1;i>=0;i--){let o=ops[i],p=o.after_start_utf16;ck(label+" reverse region "+i,s.slice(p,p+o.after.length)===o.after);s=s.slice(0,p)+o.before+s.slice(p+o.after.length);}
  ck(label+" whole reverse",s===before);
 }
 for(const[k,w]of Object.entries(M.wrappers))ck("authenticated full UTF8 "+k,samePin(H.textPin(w.raw),w.pin));
 const ci=M.controller_inverse,cmp=M.component_inverse,fi=M.freeze_inverse;
 ck("whole inverse source binding",ci.current_full_source===M.wrappers.controller.raw);
 ck("whole inverse original identity",samePin(H.textPin(ci.original_full_source),ci.before));
 ck("whole inverse current identity",samePin(H.textPin(ci.current_full_source),ci.after)&&samePin(ci.after,M.wrappers.controller.pin));
 inverse("controller",ci.original_full_source,ci.current_full_source,ci.operations);
 const parent=M.wrappers.parent_controller.raw;
 const normalizeFreeze=x=>x.replace(/^PLAN_STATUS=.*$/m,"PLAN_STATUS=<freeze>").replace(/^AUTHORITY_PIN=.*$/m,"AUTHORITY_PIN=<freeze>");
 ck("disabled donor joins executed donor by only two freeze assignments",normalizeFreeze(ci.original_full_source)===normalizeFreeze(parent));
 ck("closed executed parent pin",samePin(M.parent_peer.frozen_controller,M.wrappers.parent_controller.pin));
 const old=Object.fromEntries(parse(ci.original_full_source).map(x=>[x.name,x.source]));
 const cur=Object.fromEntries(parse(ci.current_full_source).map(x=>[x.name,x.source]));
 const ex=Object.fromEntries(parse(parent).map(x=>[x.name,x.source]));
 ck("old and current definition counts",Object.keys(old).length===41&&Object.keys(cur).length===43);
 ck("declared changes",eq(ci.changed_functions,["activation_guard","validate_inputs","main"]));
 ck("declared additions",eq(ci.added_functions,["restore_original_guard17_passes","restore_root361_qualified_providers"]));
 ck("38 preserved definitions include SafeRedirect",ci.preserved_functions.length===38&&ci.preserved_functions.includes("SafeRedirect"));
 for(const n of Object.keys(old))ck("executed parent body "+n,old[n]===ex[n]);
 for(const n of ci.preserved_functions)ck("literal retained body "+n,cur[n]===old[n]);
 for(const n of ci.changed_functions){const c=cmp.components[n];ck("component donor "+n,c.before===old[n]);ck("component current "+n,c.after===cur[n]);inverse("component "+n,c.before,c.after,c.operations);}
 ck("native3 helper exact embedding",cur.restore_original_guard17_passes===M.wrappers.helper.raw.trimEnd()+"\n");
 ck("copy21 wrapper exact embedding",cur.restore_root361_qualified_providers===M.wrappers.external_wrapper.raw.trimEnd()+"\n");
 ck("wrapper inverse full source",cmp.new_external_wrapper.source===M.wrappers.external_wrapper.raw);
 ck("wrapper inverse pin",samePin(cmp.new_external_wrapper.pin,M.wrappers.external_wrapper.pin));
 const footer=x=>{let p=x.lastIndexOf("if __name__");return p<0?null:x.slice(p)};
 ck("failure and cloud-emission footer literal",footer(parent)!==null&&footer(parent)===footer(ci.current_full_source));
 const wi=M.workflow_inverse;
 ck("workflow inverse current exact",wi.current_full_source===M.wrappers.workflow.raw);
 ck("workflow before hash",samePin(H.textPin(wi.original_full_source),wi.before));
 ck("workflow after hash",samePin(H.textPin(wi.current_full_source),wi.after));
 inverse("workflow",wi.original_full_source,wi.current_full_source,wi.operations);
 ck("Root freeze exact5 edit destinations",fi.edits.length===5&&eq(fi.edits.map(x=>x.component),["authority","authority","controller","controller","workflow"]));
 for(const k of["authority","controller","workflow"]){
  let s=fi.before[k].full_text;const es=fi.edits.filter(x=>x.component===k);
  ck("freeze before exact "+k,s===M.wrappers[k].raw&&samePin(fi.before[k].pin,M.wrappers[k].pin));
  for(const[i,e]of es.entries()){ck("freeze before region "+k+i,s.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);s=s.slice(0,e.offset_utf16)+e.after+s.slice(e.offset_utf16+e.before.length);}
  ck("freeze whole forward "+k,s===fi.after[k].full_text&&s===M.wrappers["frozen_"+k].raw);
  ck("freeze after identity "+k,samePin(H.textPin(s),fi.after[k].pin)&&samePin(fi.after[k].pin,M.wrappers["frozen_"+k].pin));
  for(let i=es.length-1;i>=0;i--){const e=es[i];ck("freeze reverse region "+k+i,s.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);s=s.slice(0,e.offset_utf16)+e.before+s.slice(e.offset_utf16+e.after.length);}
  ck("freeze whole reverse "+k,s===fi.before[k].full_text);
 }
 const frozen=Object.fromEntries(parse(M.wrappers.frozen_controller.raw).map(x=>[x.name,x.source]));
 for(const n of Object.keys(cur))ck("freeze preserves body "+n,cur[n]===frozen[n]);
 ck("freeze preserves footer",footer(M.wrappers.frozen_controller.raw)===footer(ci.current_full_source));
 const ctl=M.wrappers.controller.raw,fc=M.wrappers.frozen_controller.raw,fw=M.wrappers.frozen_workflow.raw;
 const assignment=(r,k)=>{let l=r.split("\n").find(x=>x.startsWith(k+"="));return l?JSON.parse(l.slice(k.length+1)):null};
 ck("disabled status",assignment(ctl,"PLAN_STATUS")==="AUTHOR_DISABLED_PENDING_ROOT_FREEZE");
 ck("frozen status",assignment(fc,"PLAN_STATUS")==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");
 ck("disabled authority pin",samePin(assignment(ctl,"AUTHORITY_PIN"),M.wrappers.authority.pin));
 ck("frozen authority pin",samePin(assignment(fc,"AUTHORITY_PIN"),M.wrappers.frozen_authority.pin));
 ck("manifest assignment unchanged",eq(assignment(ctl,"MANIFEST_PIN"),assignment(fc,"MANIFEST_PIN")));
 ck("manifest assignment exact",samePin(assignment(fc,"MANIFEST_PIN"),M.wrappers.manifest.pin));
 const wp=fw.match(/^\s*CONTROLLER_PIN=(\{[^\n]+\})/m);
 ck("frozen workflow controller pin",!!wp&&samePin(JSON.parse(wp[1]),M.wrappers.frozen_controller.pin));
 const main=cur.main,wrapper=cur.restore_root361_qualified_providers,val=cur.validate_inputs;
 const order=["restore_original_guard16_passes(m,imports,ready)","restore_original_guard17_passes(m,imports,ready)","native_restored=list(restored)","restore_root361_qualified_providers(m,imports,ready)","lean=install_runtime(m)"];
 ck("copies precede runtime and fresh entry",order.every((s,i)=>main.indexOf(s)>=0&&(i===0||main.indexOf(s)>main.indexOf(order[i-1]))));
 ck("wrapper preserves native dictionary",wrapper.includes('all(updated[name]==row for name,row in prior_ready.items())'));
 ck("wrapper rehashes all native objects",wrapper.includes('for name,row in prior_ready.items():')&&wrapper.includes('"Original native object unchanged after external copy "+name'));
 ck("wrapper external full-type credit zero",wrapper.includes('updated[row["module"]]["new_full_public_type_audits"]==0'));
 ck("wrapper finally preserves original copy evidence",wrapper.includes('finally:')&&wrapper.includes('shutil.copytree')&&wrapper.includes('emit_cloud_files'));
 ck("wrapper isolated pinned module",wrapper.includes('get_blob(component["helper"])')&&wrapper.includes('namespace=')&&wrapper.includes('exec(compile(')&&!wrapper.includes('globals().update'));
 ck("fresh origin exact18",main.includes('"origin":"ORIGINAL_GUARD18_SOURCE_BUILD"')&&!main.includes('"origin":"ORIGINAL_GUARD17_SOURCE_BUILD"'));
 ck("blocked source explicit no invocation",main.includes('"status":"EXPLICIT_UNINVOKED","blocked_imports":blockers,"compiler_invocations":0'));
 ck("failed type candidate removed",main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
 ck("all5 drivers required",val.includes('len(drivers)==5 and drivers==types["drivers"]')&&val.includes('m["public_type_audits_by_module"]==dict(zip([t["module"] for t in targets],drivers))'));
 ck("resource limits exact",val.includes('{"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1}'));
 ck("complete example counts checked",val.includes('len(re.findall(r"^example\\b",text,re.M))==d["public_type_count"]'));
 ck("full emitted audit names required",val.includes('d["audits"]==targets[i]["audits"]'));
 ck("invoke and imported audit bodies literal",cur.invoke===ex.invoke&&cur.import_type_audit===ex.import_type_audit&&cur.audits===ex.audits);
 ck("no held audit reentry in main",!main.includes('quarantined_public_type_audit')&&!main.includes('quarantined_audit='));
 return{schema:"P196_GUARD18_INDEPENDENT_CODE_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass)};
}

function guard18MetadataChecks(M,H){
 const C=[],eq=H.equal,ck=(name,pass)=>C.push({name,pass:!!pass});
 const p=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),sp=(x,y)=>eq(p(x),p(y));
 const m=M.manifest,s=M.selection,a=M.authority,fa=M.frozen_authority;
 for(const[k,v]of Object.entries(a))if(k in m&&k!=="schema")ck("authority matches manifest "+k,eq(v,m[k]));
 for(const[k,v]of Object.entries(s))if(k in m&&!["schema","status"].includes(k))ck("selection matches manifest "+k,eq(v,m[k]));
 for(const[k,v]of Object.entries(a))if(!["status","execution_authorized"].includes(k))ck("freeze retains authority "+k,eq(v,fa[k]));
 ck("exact5 ordered subjects",m.build_order.length===5&&m.build_order.every((r,i)=>r.index===i&&r.new_subject_index===i));
 ck("status only Root authorizes",a.execution_authorized===false&&fa.execution_authorized===true&&fa.status==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");
 ck("manifest and selection authority",sp(a.manifest,M.pins.manifest)&&sp(a.selection,M.pins.selection)&&sp(m.selection,M.pins.selection));
 ck("53684 source bytes",m.counts.source_bytes===53684&&m.build_order.reduce((n,r)=>n+r.source.bytes,0)===53684);
 ck("47 ordered audits",m.counts.new_guard_ordered_axioms===47&&m.build_order.reduce((n,r)=>n+r.audits.length,0)===47);
 ck("65 full types",m.counts.new_public_types===65&&m.build_order.reduce((n,r)=>n+r.public_type_count,0)===65);
 ck("5 fresh calls no provider calls",m.counts.new_guard_sources===5&&m.counts.source_processes_max===5&&m.counts.dependency_cache_sources===0&&a.restored_provider_compiler_invocations===0);
 ck("no held audit or prior audit replay",m.counts.quarantined_original_objects===0&&m.counts.quarantined_public_types===0&&a.prior_imported_type_audit_reexecutions===0);
 ck("same original toolchain limits",eq(m.runtime,M.prior_manifest.runtime)&&eq(m.limits,M.prior_manifest.limits)&&eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("one attempt no separate checker",a.automatic_retry_allowed===false&&a.separate_official_object_checker===false&&a.source_invocations_per_identity_in_this_run===1&&a.run_attempt===1);
 for(const[k,v]of Object.entries(M.prior_manifest))if(/^(?:restoration|guard\d+_restoration|guard\d+_quarantine|historical_|prior_)/.test(k)&&k in m)ck("whole historical manifest field "+k,eq(v,m[k]));
 ck("same803 consumed ledger",sp(m.current_consumption_context,M.prior_manifest.current_consumption_context)&&sp(m.current_consumption_context,M.pins.ledger)&&M.ledger.count===803&&new Set(M.ledger.consumed_source_ids).size===803);
 for(const[k,key]of [["source_bundle","bundle"],["public_types","types"],["current_dependency_bindings","graph"],["current_parent_selection_overlay","overlay"],["guard17_restoration","descriptor"]])ck("current input pin "+k,sp(m[k],M.pins[key]));
 for(const[k,v]of Object.entries(M.prior_types))if(!["schema","new_modules","drivers","counts","scope"].includes(k))ck("whole retained type dictionary "+k,eq(v,M.types[k]));
 ck("Guard17 only passing full types",eq(M.types.prior_guard17_passed_modules,[0,1,3].map(i=>M.prior_types.new_modules[i])));
 ck("prior types557 external credit0",M.types.counts.prior_passed_public_types===557&&M.types.prior_guard17_passed_modules.reduce((n,x)=>n+x.rows.length,0)===37&&M.types.counts.external_root361_full_public_type_credit===0);
 m.prior_guard17_public_type_audits.forEach((x,i)=>{ck("prior17 descriptor "+i,eq(x.descriptor,M.descriptor.rows[i].type_descriptor));ck("prior17 original type PASS "+i,x.receipt.status==="PASS"&&x.receipt.public_type_count===M.descriptor.rows[i].public_types.count);});
 return{comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass)};
}

function guard18ProviderChecks(M,H){
 const C=[],eq=H.equal,ck=(name,pass)=>C.push({name,pass:!!pass});
 const p=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),sp=(x,y)=>eq(p(x),p(y));
 const m=M.manifest,g=M.graph,d=M.descriptor;
 ck("83 unique modules and source identities",g.providers.length===83&&new Set(g.providers.map(r=>r.module)).size===83&&new Set(g.providers.map(r=>r.source.git_blob)).size===83);
 ck("62 plus21 counts no held objects",g.counts.native_providers===62&&g.counts.root361_providers===21&&g.counts.modules===88&&g.counts.quarantined===0&&g.quarantined.length===0);
 for(const[start,end,bytes,label]of [[0,62,46252208,"native"],[62,83,8934672,"external"],[0,83,55186880,"combined"]])ck(label+" copied bytes",g.providers.slice(start,end).reduce((n,r)=>n+r.object.bytes,0)===bytes);
 ck("original cache59 retained",M.prior_cache.restored_rows.length===59);
 M.prior_cache.restored_rows.forEach((r,i)=>{const x=g.providers[i];ck("retained provider module "+i,x.module===r.module);ck("retained provider exact source-object "+i,eq(x.source,r.source)&&eq(x.object,r.object));});
 ck("new native pass indices0,1,3",eq(d.rows.map(r=>r.index),[0,1,3]));
 d.rows.forEach((r,i)=>{const x=g.providers[59+i];ck("added native module "+i,x.module===r.module);ck("added native source-object "+i,eq(x.source,r.source)&&eq(x.object,r.object));ck("added native source-type PASS "+i,r.status.includes("PASS")&&r.public_types.status==="PASS");});
 const extra=M.external_descriptor.copy_modules.map(name=>M.external_plan.providers.find(x=>x.module===name&&!x.reuse_current_object));
 ck("external21 and sole reused Foundation",extra.length===21&&M.external_plan.providers.length===22&&M.external_plan.providers.filter(x=>x.reuse_current_object).length===1);
 extra.forEach((r,i)=>{const x=g.providers[62+i];ck("external module "+i,x.module===r.module);ck("external exact source-object "+i,eq(x.source,r.source)&&eq(x.object,r.object));ck("external original scope "+i,eq(x.verification_scope,r.qualification_scope)&&eq(x.source_catalog,r.source_catalog));ck("external full-type credit0 "+i,x.new_full_public_type_credit===0&&x.status==="ORIGINAL_QUALIFIED_COPY_PENDING");});
 const z=m.root361_copy;
 ck("closed external component identity",sp(z.helper,M.pins.external_helper)&&sp(z.descriptor,M.pins.external_descriptor)&&sp(z.independent_peer,M.pins.external_peer)&&M.external_peer.status===z.peer_status);
 ck("external no source/provider/type execution credit",z.source_compiler_invocations===0&&z.provider_compiler_invocations===0&&z.imported_type_audit_invocations===0&&z.new_full_public_type_credit===0);
 ck("bounded exact original archive transport",eq(z.transport,{metadata_requests:19,archive_redirect_requests:19,bounded_public_downloads:19,one_attempt_per_request:true,no_signed_url_persistence:true,no_authorization_on_redirect_download:true,git_binary_requests:0,author_original_endpoint_requests:0}));
 ck("frozen bootstrap same three pins",sp(M.bootstrap_peer.frozen.controller,M.pins.frozen_controller)&&sp(M.bootstrap_peer.frozen.authority,M.pins.frozen_authority)&&sp(M.bootstrap_peer.frozen.workflow,M.pins.frozen_workflow)&&M.bootstrap_peer.open_findings===0);
 return{comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass)};
}

function guard18SubjectChecks(M,H){
 const C=[],eq=H.equal,ck=(name,pass)=>C.push({name,pass:!!pass});
 const p=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),sp=(x,y)=>eq(p(x),p(y)),path=(d,p)=>p.reduce((x,k)=>x?.[k],d);
 const lines=(s,p)=>s.split("\n").filter(x=>x.startsWith(p));
 const m=M.manifest,t=M.types,g=M.graph,b=M.bundle;
 const excluded=new Set([...M.ledger.consumed_source_ids,...g.providers.map(r=>r.source.git_blob),...M.prior_batch.results.map(r=>r.source.git_blob)]);
 const selected=new Map(m.build_order.map(r=>[r.module,r])),providers=new Map(g.providers.map(r=>[r.module,r]));
 ck("five fresh unique IDs",new Set(m.build_order.map(r=>r.source.git_blob)).size===5);
 ck("all source and driver source gates closed",m.source_reviews.all_selected_source_peers_closed&&m.source_reviews.all_current_driver_peers_closed&&m.source_reviews.subjects.length===5);
 ck("source/driver/type complete5 counts",b.rows.length===5&&t.new_modules.length===5&&t.drivers.length===5);
 m.build_order.forEach((r,i)=>{
  const src=b.rows[i],a=M.subjects[i].api,peer=M.subjects[i].peer,driver=M.subjects[i].driver,tm=t.new_modules[i],td=t.drivers[i];
  ck("fresh absent consumed/provider IDs "+i,!excluded.has(r.source.git_blob));
  ck("ordered current module "+i,src.module===r.module&&tm.module===r.module&&g.selected[i].module===r.module);
  ck("complete source hash and bindings "+i,sp(H.textPin(src.full_source),r.source)&&eq(src.source,r.source)&&eq(tm.source,r.source));
  ck("exact source API pin "+i,sp(path(a,r.source_authority_binding.api_source_path),r.source)&&sp(M.subjects[i].api_pin,r.author_api));
  ck("complete source API text "+i,(a.source_text??a.subject.source_text)===src.full_source);
  ck("closed source peer "+i,peer.status===r.source_authority_binding.peer_status&&sp(path(peer,r.source_authority_binding.peer_source_path),r.source)&&sp(M.subjects[i].peer_pin,r.independent_peer));
  ck("closed exact driver peer "+i,peer.status===r.driver_authority.peer_status&&sp(path(peer,r.driver_authority.peer_driver_path),td.source)&&sp(r.driver_authority.independent_peer,r.independent_peer));
  ck("exact per-source counts "+i,r.public_type_count===[24,11,7,20,3][i]&&tm.rows.length===r.public_type_count&&r.audits.length===[18,8,7,11,3][i]);
  ck("driver whole descriptor "+i,eq(r.public_type_audit,td)&&eq(m.public_type_audits_by_module[r.module],td)&&eq(td.audits,r.audits));
  ck("complete driver hash "+i,sp(H.textPin(driver),td.source));
  ck("literal source imports "+i,eq(lines(src.full_source,"import ").map(x=>x.slice(7)),r.imports));
  ck("literal source options "+i,eq(lines(src.full_source,"set_option "),r.options));
  for(const[k,text,lit]of [["source",src.full_source,r.literal_ordered_audits],["driver",driver,td.literal_ordered_audits]]){
   ck(k+" literal ordered audits "+i,eq(lines(text,"#print axioms "),lit));
   ck(k+" full audit-name expansion "+i,lit.length===r.audits.length&&lit.every((x,j)=>x==="#print axioms "+r.audits[j]||x==="#print axioms "+r.audits[j].replace(r.module+".","")));
   ck(k+" no proof bypass "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(text));
  }
  ck("exact imported example count "+i,[...driver.matchAll(/^example\b/gm)].length===r.public_type_count);
  for(const name of r.imports){const e=g.selected_import_edges.find(x=>x.from===r.module&&x.to===name);ck("import graph edge "+i+":"+name,!!e);
   if(providers.has(name)){const p=providers.get(name);ck("qualified import identity "+i+":"+name,!!e&&eq(e.source,p.source)&&eq(e.object,p.object));}
   else{const q=selected.get(name);ck("fresh earlier prerequisite "+i+":"+name,!!q&&q.index<i&&e?.kind==="EARLIER_SELECTED_NEW_SOURCE"&&eq(e.source,q.source)&&e.selected_index===q.index);}
  }
 });
 ck("sole fresh dependency4 to1",eq(g.selected_import_edges.filter(e=>e.kind==="EARLIER_SELECTED_NEW_SOURCE").map(e=>[selected.get(e.from).index,e.selected_index]),[[4,1]]));
 ck("all8 import edges",g.selected_import_edges.length===8&&g.counts.selected_import_edges===8&&m.build_order.reduce((n,r)=>n+r.imports.length,0)===8);
 return{comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass)};
}

function guard18FullTypeChecks(M,H){
 const C=[],eq=H.equal,ck=(name,pass)=>C.push({name,pass:!!pass});
 M.types.new_modules.forEach((mod,i)=>{
  const source=M.bundle.rows[i].full_source,api=M.subjects[i].api,driver=M.subjects[i].driver,decls=api.own_declarations||api.declarations;
  const pubs=decls.filter(x=>x.private!==true&&x.visibility!=="private");
  ck("all public declarations exact ordered coverage "+i,pubs.length===mod.rows.length&&eq(pubs.map(x=>x.full_name||x.qualified_name),mod.rows.map(x=>x.name)));
  mod.rows.forEach((r,j)=>{
   const a=r.author_declaration,d=decls.find(x=>(x.full_name||x.qualified_name)===r.name),tag=i+":"+j;
   ck("complete author declaration "+tag,!!d&&eq(d,a));
   ck("complete header exact source offset "+tag,source.slice(r.source_start_utf16,r.source_start_utf16+r.complete_type_header.length)===r.complete_type_header);
   ck("complete source header retained "+tag,r.complete_type_header===(a.header||a.full_header)&&r.kind===a.kind);
   ck("driver full type retained "+tag,r.full_type===r.driver_full_type);
   let expected=a.full_type||a.header;
   if(i===3)expected=((d)=>d?.expected_type??d?.source_header)(api.public_type_driver.complete_types.find(x=>x.name===r.name));
   if(i===0)expected=a.header;
   ck("exact author type representation "+tag,r.full_type===expected);
   ck("whole literal imported example "+tag,driver.includes(r.example)&&r.example.includes(r.name));
  });
 });
 M.types.new_modules[3].rows.forEach((row,j)=>{const a=M.subjects[3].api.public_type_driver.complete_types.find(x=>x.name===row.name);if(a.expected_header)ck("literal complete ActualTransfer example header "+j,row.example.startsWith(a.expected_header+" :="));});
 return{comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass)};
}

function guard18JsonInverseChecks(M,H){
 const C=[],eq=H.equal,ck=(name,pass)=>C.push({name,pass:!!pass});
 const pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),sp=(a,b)=>eq(pin(a),pin(b));
 const ordered=(d,keys)=>Object.fromEntries(keys.map(k=>[k,d[k]]));
 for(const[k,v]of Object.entries(M.inverses)){
  const w=M.current[k],cur=JSON.parse(w.raw),old=JSON.parse(w.raw);
  ck(k+" current input pin",sp(w.pin,v.after));
  for(let i=v.operations.length-1;i>=0;i--){const o=v.operations[i];ck(k+" reverse field "+o.field,Object.hasOwn(old,o.field)===o.after_present&&(!o.after_present||eq(old[o.field],o.after)));if(o.before_present)old[o.field]=o.before;else delete old[o.field];}
  const oldOrdered=ordered(old,v.original_top_level_field_order),beforeRaw=JSON.stringify(oldOrdered,null,2)+"\n";
  ck(k+" whole reverse identity",sp(H.textPin(beforeRaw),v.before));
  const forward=JSON.parse(beforeRaw);
  for(const o of v.operations){ck(k+" forward field "+o.field,Object.hasOwn(forward,o.field)===o.before_present&&(!o.before_present||eq(forward[o.field],o.before)));if(o.after_present)forward[o.field]=o.after;else delete forward[o.field];}
  const afterRaw=JSON.stringify(ordered(forward,v.current_top_level_field_order),null,2)+"\n";
  ck(k+" whole forward bytes",afterRaw===w.raw&&sp(H.textPin(afterRaw),v.after));
  ck(k+" exact current field order",eq(Object.keys(cur),v.current_top_level_field_order));
  for(const key of v.unchanged_fields)ck(k+" literal retained field "+key,eq(oldOrdered[key],cur[key]));
 }
 return{comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass)};
}

function guard18DeliveryChecks(M,H,parse){
 const C=[],eq=H.equal,ck=(name,pass)=>C.push({name,pass:!!pass});
 const p=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),sp=(x,y)=>eq(p(x),p(y));
 const a=M.api,ix=M.index,ifi=M.interface,w=M.wrappers,dw=M.deliveryWrappers;
 ck("API exact final interface",sp(a.interface,dw.final_interface.pin)&&sp(a.primary_interface,dw.interface.pin));
 ck("index API map interface identities",sp(ix.full_author_api,dw.author_api.pin)&&sp(ix.publication_map,dw.author_map.pin)&&sp(ix.interface,dw.final_interface.pin));
 ck("handoff exact nonrecursive identities",sp(M.handoff.index,dw.author_index.pin)&&sp(M.handoff.api,dw.author_api.pin)&&sp(M.handoff.map,dw.author_map.pin));
 for(const[k,v]of Object.entries(M.primary))if(k!=="inverses")ck("final interface retains primary "+k,eq(v,ifi[k]));
 for(const[k,v]of Object.entries(M.primary.inverses))ck("final interface retains inverse "+k,eq(v,ifi.inverses[k]));
 for(const k of["controller","authority","workflow"]){
  ck("API disabled "+k,sp(a.disabled_controls[k],w[k].pin));
  ck("API Root frozen "+k,sp(a.frozen_controls[k],w["frozen_"+k].pin));
  ck("index frozen "+k,sp(ix.frozen_controls[k],w["frozen_"+k].pin));
  ck("map frozen "+k,sp(M.map.frozen_controls[k],w["frozen_"+k].pin));
 }
 for(const[k,ref]of [["manifest","manifest"],["selection","selection"],["source_bundle","source_bundle"],["public_types","types"],["dependency_graph","graph"],["parent_overlay","overlay"],["root_freeze_inverse","freeze_inverse"],["root_freeze_join","author_freeze_join"]])ck("API exact input "+k,sp(a[k],(dw[ref]||w[ref]).pin));
 ck("whole current source payload exact",eq(a.whole_current_sources,M.bundle.rows));
 ck("whole current selection exact",eq(a.current_targets,M.manifest.build_order));
 ck("whole current complete type payload exact",eq(a.current_public_type_contracts,M.types.new_modules.map(mod=>({...mod,rows:mod.rows.map(row=>Object.fromEntries(Object.entries(row).filter(([key])=>key!=="author_declaration")))}))));
 ck("API counts and limits exact",eq(a.counts,M.manifest.counts)&&eq(a.limits,M.manifest.limits));
 const defs=Object.fromEntries(parse(w.controller.raw).map(x=>[x.name,x.source]));
 for(const[k,name]of [["validate_inputs","validate_inputs"],["main","main"],["activation_guard","activation_guard"],["native_pass_restorer","restore_original_guard17_passes"],["external_copy_wrapper","restore_root361_qualified_providers"]])ck("whole embedded current component "+k,a.current_component_sources[k].trimEnd()+"\n"===defs[name]);
 M.subjectWrappers.forEach((s,i)=>{
  const r=M.manifest.build_order[i],ad=a.whole_imported_type_drivers[i],peer=a.all_closed_source_peer_bindings[i];
  ck("whole imported driver payload "+i,ad.full_source===s.driver.raw&&sp(ad.source,s.driver.pin)&&ad.module===M.types.drivers[i].module);
  ck("whole source peer bindings "+i,peer.module===r.module&&eq(peer.source,r.source)&&sp(peer.author_api,s.api.pin)&&sp(peer.independent_peer,s.peer.pin)&&sp(peer.driver,s.driver.pin));
 });
 for(const[k,v]of Object.entries(M.dataInverseWrappers))ck("final whole data inverse identity "+k,sp(a.all_whole_inverses.data[k],v.pin)&&sp(ifi.inverses.data[k],v.pin));
 ck("83+3 exact author paths",M.map.entries.length===83&&M.append.entries.length===3&&M.entries.length===86&&M.append.total_paths===86);
 ck("map append exact base identity",sp(M.append.base_map,dw.author_map.pin));
 ck("all paths unique",new Set(M.entries.map(x=>x.path)).size===86);
 ck("ACTIVATE excluded",M.entries.every(x=>!/(?:^|\/)ACTIVATE\.json$/.test(x.path))&&M.map.activation_excluded===M.manifest.activation_path&&M.append.activation_excluded===M.manifest.activation_path);
 M.entries.forEach(e=>{
  const r=M.cache[e.sha];ck("full immutable delivery readback "+e.path,!!r&&sp(H.textPin(r.raw),{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256}));
  ck("blob path metadata "+e.path,e.mode==="100644"&&e.type==="blob"&&!e.path.includes(".."));
 });
 for(const[k,sha]of [["CONTROLLER.py",w.frozen_controller.pin.git_blob],["AUTHORITY.json",w.frozen_authority.pin.git_blob],["MANIFEST.json",w.manifest.pin.git_blob],["SELECTION.json",w.selection.pin.git_blob]])ck("primary physical placement "+k,M.entries.some(e=>e.path===M.map.root+"/"+k&&e.sha===sha));
 ck("frozen workflow placement",M.entries.some(e=>e.path===M.manifest.workflow_path&&e.sha===w.frozen_workflow.pin.git_blob));
 M.manifest.build_order.forEach((r,i)=>{ck("selected source physical payload "+i,M.entries.some(e=>e.sha===r.source.git_blob&&e.bytes===r.source.bytes&&e.sha256===r.source.sha256));ck("selected driver physical payload "+i,M.entries.some(e=>e.sha===r.public_type_audit.source.git_blob));});
 ck("history still records prior pending peer",ix.whole_controller_peer.status==="FINAL_DELIVERY_JOIN_PENDING"&&ix.whole_controller_peer.no_native_result_implied===true);
 return{schema:"P196_GUARD18_INDEPENDENT_FINAL_DELIVERY_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass)};
}

function runGuard18WholeReview(rawBySha,catalog){
 const W={},cache={},H={textPin,equal};
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 function wrap(spec){const p=typeof spec==="string"?catalog.roles[spec]:spec;const raw=rawBySha[p.git_blob];if(typeof raw!=="string"||!equal(textPin(raw),pin(p)))throw Error("Unauthenticated input "+p.git_blob);return cache[p.git_blob]={raw,pin:pin(p),readback:true};}
 for(const k of Object.keys(catalog.roles))W[k]=wrap(k);
 const J=k=>JSON.parse(W[k].raw),desc=J("descriptor");
 const data={};
 for(const k of["manifest","selection","authority","frozen_authority","types","prior_types","graph","overlay","ledger","external_plan","external_peer","external_descriptor","bootstrap_peer"])data[k]=J(k);
 Object.assign(data,{bundle:J("source_bundle"),descriptor:desc,prior_manifest:JSON.parse(wrap(desc.original_manifest).raw),prior_cache:JSON.parse(wrap(desc.cache).raw),prior_batch:JSON.parse(wrap(desc.batch).raw),pins:Object.fromEntries(Object.entries(W).map(([k,v])=>[k,v.pin]))});
 data.pins.bundle=W.source_bundle.pin;
 const subjects=catalog.subjects.map(s=>({api:wrap(s.api),peer:wrap(s.peer),driver:wrap(s.driver)}));
 data.subjects=subjects.map(s=>({api:JSON.parse(s.api.raw),peer:JSON.parse(s.peer.raw),driver:s.driver.raw,api_pin:s.api.pin,peer_pin:s.peer.pin}));
 const code={wrappers:Object.fromEntries(catalog.reproduction.code_wrapper_names.map(k=>[k,W[k]])),controller_inverse:J("controller_inverse"),component_inverse:J("component_inverse"),freeze_inverse:J("freeze_inverse"),workflow_inverse:J("workflow_inverse"),parent_peer:J("parent_peer")};
 const inverseWrappers=Object.fromEntries(Object.entries(catalog.data_inverses).map(([k,p])=>[k,wrap(p)]));
 const json={inverses:Object.fromEntries(Object.entries(inverseWrappers).map(([k,v])=>[k,JSON.parse(v.raw)])),current:Object.fromEntries(Object.keys(inverseWrappers).map(k=>[k,W[k]]))};
 for(const e of catalog.author_payload)wrap({git_blob:e.sha,bytes:e.bytes,sha256:e.sha256});
 const delivery={api:J("author_api"),index:J("author_index"),interface:J("final_interface"),primary:J("interface"),map:J("author_map"),append:J("author_append"),handoff:J("author_handoff"),manifest:data.manifest,selection:data.selection,bundle:data.bundle,types:data.types,entries:catalog.author_payload,cache,wrappers:code.wrappers,subjectWrappers:subjects,deliveryWrappers:W,dataInverseWrappers:inverseWrappers};
 const groups=[
 {name:"code",...guard18CodeChecks(code,H,pythonDefinitions)},
 {name:"metadata",...guard18MetadataChecks(data,H)},
 {name:"provider",...guard18ProviderChecks(data,H)},
 {name:"subject",...guard18SubjectChecks(data,H)},
 {name:"type",...guard18FullTypeChecks(data,H)},
 {name:"json_inverse",...guard18JsonInverseChecks(json,H)},
 {name:"delivery",...guard18DeliveryChecks(delivery,H,pythonDefinitions)}
 ];
 return{groups,comparisons:groups.reduce((n,g)=>n+g.comparisons,0),findings:groups.flatMap(g=>g.findings.map(f=>({group:g.name,...f})))};
}
