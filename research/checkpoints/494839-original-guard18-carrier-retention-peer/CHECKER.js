// Independent additive Guard18 object-carrier retention review.
// Text/JSON/hash checks only. No reviewed code, source, provider or endpoint is executed.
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
function guard18RetentionCodeChecks(M,H,parse){
 const C=[],eq=H.equal,ck=(name,pass)=>C.push({name,pass:!!pass});
 const pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),sp=(a,b)=>eq(pin(a),pin(b));
 for(const[k,w]of Object.entries(M.wrappers))ck("exact full UTF8 "+k,sp(H.textPin(w.raw),w.pin));
 for(const key of["controller","workflow"]){
  const d=M.inverses[key],before=M.wrappers["base_"+key],after=M.wrappers[key];let s=d.before.full_text;
  ck(key+" inverse exact base",s===before.raw&&sp(d.before.pin,before.pin));
  ck(key+" inverse exact successor",d.after.full_text===after.raw&&sp(d.after.pin,after.pin));
  ck(key+" exactly one edit",d.edits.length===1);
  for(const[i,e]of d.edits.entries()){ck(key+" forward region "+i,s.slice(e.start_utf16,e.start_utf16+e.before.length)===e.before);s=s.slice(0,e.start_utf16)+e.after+s.slice(e.start_utf16+e.before.length);}
  ck(key+" whole forward",s===after.raw);
  for(let i=d.edits.length-1;i>=0;i--){const e=d.edits[i];ck(key+" reverse region "+i,s.slice(e.start_utf16,e.start_utf16+e.after.length)===e.after);s=s.slice(0,e.start_utf16)+e.before+s.slice(e.start_utf16+e.after.length);}
  ck(key+" whole reverse",s===before.raw);
 }
 const old=Object.fromEntries(parse(M.wrappers.base_controller.raw).map(x=>[x.name,x.source])),cur=Object.fromEntries(parse(M.wrappers.controller.raw).map(x=>[x.name,x.source]));
 ck("same top-level definitions43",Object.keys(old).length===43&&eq(Object.keys(old),Object.keys(cur)));
 for(const n of Object.keys(old))if(n!=="restore_root361_qualified_providers")ck("other complete body unchanged "+n,old[n]===cur[n]);
 ck("old wrapper exact",old.restore_root361_qualified_providers===M.wrappers.base_wrapper.raw.trimEnd()+"\n");
 ck("new wrapper exact",cur.restore_root361_qualified_providers===M.wrappers.wrapper.raw.trimEnd()+"\n");
 const insertion=M.inverses.controller.edits[0];
 ck("strict insertion565B",insertion.before===""&&H.textPin(insertion.after).bytes===565);
 ck("same wrapper after removing insertion",M.wrappers.wrapper.raw.replace(insertion.after,"")===M.wrappers.base_wrapper.raw);
 const wrapper=M.wrappers.wrapper.raw;
 ck("carrier path inside OUT",wrapper.includes('carriers=OUT/"root361_object_carriers"'));
 ck("unique retention directory",wrapper.includes('carriers.mkdir(exist_ok=False)'));
 ck("exact returned21 rows",wrapper.includes("for row in rows:")&&wrapper.includes('require(len(rows)==21'));
 ck("source bytes authenticated against each original object",wrapper.includes('raw=check((imports/(row["module"].replace(".","/")+".olean")).read_bytes(),\n                  row["object"],'));
 ck("deterministic flat module carrier",wrapper.includes('dest=carriers/(row["module"]+".olean")'));
 ck("exclusive write flush fsync",wrapper.includes('with dest.open("xb") as stream:')&&wrapper.includes("stream.write(raw);stream.flush();os.fsync(stream.fileno())"));
 ck("retained carrier readonly",wrapper.includes("dest.chmod(0o444)"));
 ck("retained carrier readback against identical original pin",wrapper.includes('check(dest.read_bytes(),row["object"],'));
 ck("return dictionary and rows literal",wrapper.endsWith("    return updated,rows\n"));
 ck("check returns validated bytes",cur.check.endsWith("    return data\n"));
 const footer=r=>r.slice(r.lastIndexOf("if __name__"));
 ck("failure and all-folder emission footer literal",footer(M.wrappers.base_controller.raw)===footer(M.wrappers.controller.raw));
 ck("carrier dir reached by final emission",footer(M.wrappers.controller.raw).includes('for folder in sorted(OUT.iterdir()):')&&footer(M.wrappers.controller.raw).includes("if folder.is_dir(): emit_cloud_files(folder)"));
 ck("emitter includes all carrier files",cur.emit_cloud_files.includes('folder.rglob("*")')&&cur.emit_cloud_files.includes("raw=path.read_bytes()"));
 ck("copy failures stay before native source entry",cur.main.indexOf("restore_root361_qualified_providers(")<cur.main.indexOf("lean=install_runtime(m)")&&cur.main===old.main);
 ck("unchanged artifact root includes OUT",M.wrappers.workflow.raw.includes("path: ${{ runner.temp }}/p196-original-guard18-${{ github.run_id }}/")&&M.wrappers.workflow.raw.includes("if: always()"));
 const assignment=(raw,k)=>JSON.parse(raw.split("\n").find(x=>x.startsWith(k+"=")).slice(k.length+1));
 ck("frozen authority remains exact",sp(assignment(M.wrappers.controller.raw,"AUTHORITY_PIN"),M.wrappers.authority.pin));
 ck("manifest selection protocol unchanged",eq(assignment(M.wrappers.controller.raw,"MANIFEST_PIN"),assignment(M.wrappers.base_controller.raw,"MANIFEST_PIN")));
 const wp=M.wrappers.workflow.raw.match(/^\s*CONTROLLER_PIN=(\{[^\n]+\})/m);
 ck("new workflow pins exact new controller",!!wp&&sp(JSON.parse(wp[1]),M.wrappers.controller.pin));
 ck("no added request/compile/invoke operation",!/\b(?:get_blob|api_json|download|invoke|compile|import_type_audit)\s*\(/.test(insertion.after));
 return{schema:"P196_GUARD18_OBJECT_RETENTION_INDEPENDENT_CODE_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass)};
}

function guard18RetentionContractChecks(M,H){
 const C=[],eq=H.equal,ck=(name,pass)=>C.push({name,pass:!!pass});
 const p=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),sp=(x,y)=>eq(p(x),p(y));
 const c=M.contract,t=M.template,inv=M.template_inverse;
 ck("contract exact successor controller",sp(c.candidate_controller,M.pins.controller));
 ck("contract exact successor workflow",sp(c.candidate_workflow,M.pins.workflow));
 ck("contract authority/helper/descriptor unchanged",sp(c.unchanged_authority,M.pins.authority)&&sp(c.unchanged_helper,M.pins.helper)&&sp(c.unchanged_descriptor,M.pins.descriptor));
 ck("contract exact21 ordered module identities",c.carriers.length===21&&eq(c.carriers.map(r=>r.module),M.copy_descriptor.copy_modules));
 ck("contract21 unique carrier paths",new Set(c.carriers.map(r=>r.carrier_path)).size===21);
 ck("contract8934672 object bytes",c.carriers.reduce((n,r)=>n+r.original_object.bytes,0)===8934672&&c.counts.total_object_bytes===8934672);
 const by=new Map(M.plan.providers.map(r=>[r.module,r])),scopes=new Map(M.scope_join.row_provenance.map(r=>[r.module,r]));
 c.carriers.forEach((r,i)=>{
  const v=by.get(r.module);
  ck("carrier original source and object "+i,!!v&&!v.reuse_current_object&&eq(r.original_source,v.source)&&eq(r.original_object,v.object));
  ck("carrier exact original scope "+i,eq(r.original_qualification,scopes.get(r.module))&&r.scope_label===v.qualification_scope);
  ck("carrier deterministic OUT relative path "+i,r.index===i&&r.carrier_path==="root361_object_carriers/"+r.module+".olean"&&/^[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+$/.test(r.module));
  ck("carrier zero full-type credit "+i,r.new_full_public_type_credit===0);
 });
 ck("no source/provider/audit/network addition",c.counts.additional_source_compiles===0&&c.counts.additional_provider_compiles===0&&c.counts.additional_type_audits===0&&c.counts.additional_network_requests===0&&c.counts.additional_external_full_public_type_credit===0);
 ck("fixed intake unchanged",eq(c.fixed_intake,{sources:5,source_bytes:53684,ordered_audits:47,public_types:65,combined_prior_objects:83,native_prior_objects:62,external_prior_objects:21}));
 ck("import cache and readiness unchanged contract",c.write_contract.source_import_cache_modified===false&&c.write_contract.ready_dictionary_modified===false&&c.write_contract.return_values_modified===false);
 ck("scope peer exact qualified join",sp(M.scope_peer.qualification,c.scope_qualification)&&sp(M.scope_peer.subject,M.pins.plan)&&M.scope_peer.status==="CLOSED_STATIC_SCOPE_JOIN_ONLY"&&M.scope_peer.counts.complete_literal_public_type_examples_credited===0);
 ck("template exact successor control triple",sp(t.controller,M.pins.controller)&&sp(t.workflow,M.pins.workflow)&&sp(t.authority,M.pins.authority));
 ck("template exact unchanged manifest selection",sp(t.manifest,M.pins.manifest)&&sp(t.selection,M.pins.selection));
 ck("template disabled and no stage",t.status==="TEMPLATE_DISABLED_NO_ACTIVATION"&&t.stage_commit==="ROOT_REPLACE_WITH_EXACT_PREPARED_STAGE_COMMIT"&&t.automatic_retry_allowed===false);
 ck("template inverse old and new hashes",sp(H.textPin(inv.before.full_text),inv.before.pin)&&sp(H.textPin(inv.after.full_text),inv.after.pin)&&inv.after.full_text===M.template_raw);
 ck("template inverse only three pin fields",eq(inv.field_edits.map(e=>e.path),[["controller"],["authority"],["workflow"]]));
 let x=JSON.parse(inv.before.full_text);
 for(const e of inv.field_edits){ck("template before field "+e.path[0],eq(x[e.path[0]],e.before));x[e.path[0]]=e.after;}
 ck("template whole forward",JSON.stringify(x,null,2)+"\n"===M.template_raw);
 for(const e of inv.field_edits.slice().reverse()){ck("template reverse field "+e.path[0],eq(x[e.path[0]],e.after));x[e.path[0]]=e.before;}
 ck("template whole reverse",JSON.stringify(x,null,2)+"\n"===inv.before.full_text);
 return{schema:"P196_GUARD18_OBJECT_RETENTION_INDEPENDENT_CONTRACT_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass)};
}

function guard18RetentionDeliveryChecks(M,H){
 const C=[],eq=H.equal,ck=(name,pass)=>C.push({name,pass:!!pass});
 const p=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),sp=(a,b)=>eq(p(a),p(b));
 const a=M.api;
 ck("exact closed old base index and review",sp(a.historical_base.whole_peer_index,M.base_release.index)&&sp(a.historical_base.whole_peer_review,M.base_release.review));
 for(const k of["controller","authority","workflow","wrapper"])ck("exact current API "+k,sp(a.current[k],M.current[k].pin));
 ck("current template API",sp(a.current.activation_template,M.current.template.pin));
 ck("entire wrapper before and after embedded",a.whole_wrapper_before===M.base_wrapper.raw&&a.whole_wrapper_after===M.current.wrapper.raw);
 ck("exact current output contract",sp(a.output_contract,M.current.contract.pin));
 ck("exact controller inverse",sp(a.controller_inverse,M.current.controller_inverse.pin));
 ck("exact workflow inverse",sp(a.workflow_pin_inverse,M.current.workflow_inverse.pin));
 ck("exact template inverse",sp(a.disabled_template_pin_inverse,M.current.template_inverse.pin));
 for(const[k,pin]of Object.entries(M.unchanged))ck("unchanged reviewed input "+k,sp(a.unchanged[k],pin));
 ck("API/index current and counts identical",eq(M.index.current,a.current)&&eq(M.index.counts,a.counts)&&sp(M.index.api,M.current.api.pin));
 ck("handoff current and API exact",eq(M.handoff.current,a.current)&&sp(M.handoff.api,M.current.api.pin)&&sp(M.handoff.index,M.current.index.pin));
 ck("only two runtime path updates",M.map.runtime_path_updates.length===2&&eq(M.map.runtime_path_updates,a.runtime_path_updates));
 const expected=[{path:"research/checkpoints/494839-original-guard18/CONTROLLER.py",before:M.base_controller.pin,after:M.current.controller.pin},{path:".github/workflows/research-494839-original-guard18-once.yml",before:M.base_workflow.pin,after:M.current.workflow.pin}];
 ck("exact primary controller and workflow replacement",eq(M.map.runtime_path_updates,expected));
 ck("15 distinct historical delivery paths",M.map.entries.length===15&&new Set(M.map.entries.map(x=>x.path)).size===15);
 ck("no ACTIVATE in delta payload",M.map.includes_activation===false&&M.map.entries.every(x=>!/(?:^|\/)ACTIVATE\.json$/.test(x.path)));
 M.map.entries.forEach(e=>{const w=M.cache[e.sha];ck("complete delta delivery readback "+e.path,!!w&&sp(H.textPin(w.raw),{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256}));});
 ck("same5/47/65/83 counts",a.counts.fixed_source_processes===5&&a.counts.fixed_ordered_audits===47&&a.counts.fixed_public_types===65&&a.counts.prior_provider_count===83);
 ck("only21 retained objects8934672B",a.counts.carrier_files===21&&a.counts.carrier_bytes===8934672&&a.counts.additional_controller_bytes===565);
 ck("no extra compiler/type/network calls",a.counts.new_network_requests===0&&a.counts.new_source_calls===0&&a.counts.new_provider_calls===0&&a.counts.new_imported_type_calls===0&&a.counts.new_full_public_type_credit===0);
 return{schema:"P196_GUARD18_OBJECT_RETENTION_INDEPENDENT_DELIVERY_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass)};
}
function runGuard18RetentionReview(rawBySha,spec){
 function decode(v){
  if(v===null||typeof v!=="object")return v;
  const p=v.$utf8||v.$json||v.$text;
  if(p){const raw=rawBySha[p.git_blob];const expected={git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256};if(typeof raw!=="string"||!equal(textPin(raw),expected))throw Error("Unauthenticated immutable text "+p.git_blob);return v.$json?JSON.parse(raw):v.$text?raw:{raw,pin:expected,readback:true};}
  if(Array.isArray(v))return v.map(decode);
  return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,decode(x)]));
 }
 const M=decode(spec),H={textPin,equal};
 const groups=[{name:"code",...guard18RetentionCodeChecks(M.code,H,pythonDefinitions)},{name:"contract",...guard18RetentionContractChecks(M.contract,H)},{name:"delivery",...guard18RetentionDeliveryChecks(M.delivery,H)}];
 return{groups,comparisons:groups.reduce((n,g)=>n+g.comparisons,0),findings:groups.flatMap(g=>g.findings.map(f=>({group:g.name,...f})))};
}
