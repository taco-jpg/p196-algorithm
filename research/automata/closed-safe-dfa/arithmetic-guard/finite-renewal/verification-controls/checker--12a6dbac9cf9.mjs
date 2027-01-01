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

export const checkRenewal = function(x,H){
 const out=[],ck=(label,pass,scope)=>out.push({label,pass:!!pass,...(scope?{scope}:{})}),eq=(a,b)=>H.canonical(a)===H.canonical(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const a=x.api,src=x.source,drv=x.driver;
 ck("complete_source_identity",eq(H.textPin(src),a.subject.source));
 ck("complete_driver_identity",eq(H.textPin(drv),a.subject.driver));
 ck("API_whole_source_literal",a.whole_source_utf8===src);
 ck("API_whole_driver_literal",a.complete_public_type_driver.utf8===drv&&eq(a.complete_public_type_driver.source,a.subject.driver));
 ck("decls_two_public_one",a.own_declarations.length===2&&a.public_types.length===1);
 ck("source_import_exact",eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalPhysicalPeriodicity"]));
 ck("driver_import_exact",eq([...drv.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[a.subject.module]));
 const opts=s=>[...s.matchAll(/^set_option ([^\n]+)$/gm)].map(m=>m[1]);
 ck("source_driver_options_equal",eq(opts(src),opts(drv)));
 ck("options_safe_exact",eq(opts(src),["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"]));
 ck("source_driver_opens_literal",eq([...src.matchAll(/^open ([^\n]+)$/gm)].map(m=>m[1]),[...drv.matchAll(/^open ([^\n]+)$/gm)].map(m=>m[1])));
 ck("source_namespace",src.includes("namespace "+a.subject.namespace+"\n")&&src.endsWith("end "+a.subject.namespace+"\n"));
 ck("driver_namespace",drv.includes("namespace "+a.subject.namespace+"ImportedPublicTypes\n")&&drv.endsWith("end "+a.subject.namespace+"ImportedPublicTypes\n"));
 ck("no_native_evaluation_or_axiom_declarations",![src,drv].some(s=>/^\s*(?:axiom|opaque|unsafe|#eval|#reduce|#synth)\b/m.test(s)));
 for(const d of a.own_declarations){
  const scope=d.qualified_name;
  ck("own_source_owner",eq(d.source,a.subject.source),scope);
  ck("own_full_declaration",src.slice(d.source_start_utf16,d.source_end_utf16).trimEnd()===d.full_declaration,scope);
  ck("own_full_header",src.slice(d.source_header_start_utf16,d.source_header_end_utf16).trimEnd()===d.full_header,scope);
  ck("own_declaration_hash",eq(H.textPin(d.full_declaration),d.declaration_identity),scope);
  ck("own_header_hash",eq(H.textPin(d.full_header),d.header_identity),scope);
  ck("own_namespace",d.module===a.subject.module&&d.namespace===a.subject.namespace&&d.qualified_name===a.subject.namespace+"."+d.name,scope);
 }
 ck("declarations_document_literal",eq(x.declarations.rows,a.own_declarations));
 ck("types_document_literal",eq(x.types.rows,a.public_types));
 for(const t of a.public_types){const d=a.own_declarations.find(d=>d.qualified_name===t.qualified_name),scope=t.qualified_name;
  ck("type_owner_and_driver",eq(t.source,a.subject.source)&&eq(t.driver,a.subject.driver),scope);
  ck("type_complete_header",t.full_header===d.full_header,scope);
  ck("type_complete_type",t.full_type===d.full_type,scope);
  ck("type_header_source_extent",t.source_header_start_utf16===d.source_header_start_utf16&&t.source_header_end_utf16===d.source_header_end_utf16,scope);
  ck("type_source_extent",t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16,scope);
  ck("type_example_exact",drv.slice(t.driver_start_utf16,t.driver_end_utf16).trimEnd()===t.full_imported_example,scope);
  ck("type_header_hash",eq(H.textPin(t.full_header),t.header_identity),scope);
  ck("type_type_hash",eq(H.textPin(t.full_type),t.type_identity),scope);
  ck("type_example_hash",eq(H.textPin(t.full_imported_example),t.example_identity),scope);
  ck("type_all_explicit_arguments",eq(t.explicit_arguments,["q","L","threshold","controls","d","hActual","hControls","hStable"]),scope);
  ck("driver_applies_all_arguments",t.full_imported_example.includes("@"+t.qualified_name+" q L threshold controls d hActual hControls hStable"),scope);
  ck("driver_complete_type_matches",t.full_imported_example.slice(0,t.full_imported_example.indexOf(":=")).trim().replace(/^example\s*/,"")===d.full_header.replace(/^theorem\s+\S+\s*/,"").trim(),scope);
  const header=d.full_header.replace(/^theorem\s+\S+\s*/,"").trim();let depth=0,split=-1;for(let i=0;i<header.length;i++){const ch=header[i];if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(ch===":"&&depth===0){split=i;break;}}const explicit="∀ "+header.slice(0,split).trim()+", "+header.slice(split+1).trim(),norm=s=>s.replace(/\s+/g," ").trim();ck("explicit_forall_type_projection",split>=0&&norm(explicit)===norm(t.full_type),scope);
 }
 ck("source_one_public_audit",eq([...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>a.subject.namespace+"."+m[1]),a.ordered_audits));
 ck("driver_one_public_audit",eq([...drv.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),a.ordered_audits));
 ck("type_order_and_audit_order",eq(a.public_type_order,a.public_types.map(t=>t.qualified_name))&&a.ordered_audits.length===1);
 ck("contract_document_exact",eq(x.contracts.contracts,a.direct_defining_contracts.contracts));
 for(const c of a.direct_defining_contracts.contracts){const w=x.suppliers[c.module],scope=c.qualified_name;
  ck("contract_whole_owner_hash",!!w&&eq(H.textPin(w.raw),c.source),scope);
  ck("contract_complete_declaration",!!w&&w.raw.slice(c.source_start_utf16,c.source_end_utf16).trimEnd()===c.full_declaration,scope);
  ck("contract_complete_header",!!w&&w.raw.slice(c.source_header_start_utf16,c.source_header_end_utf16).trimEnd()===c.full_header,scope);
  ck("contract_declaration_hash",eq(H.textPin(c.full_declaration),c.declaration_identity),scope);
  ck("contract_header_hash",eq(H.textPin(c.full_header),c.header_identity),scope);
  ck("contract_qualified_name",c.qualified_name===c.namespace+"."+c.name,scope);
  if(c.module!=="Init.Data.List.Lemmas"){const p=x.pool.providers.find(p=>p.module===c.module);ck("contract_actual_provider_source",!!p&&eq(p.source,c.source),scope);}
 }
 const cl=x.closure,pr=cl.modules.filter(r=>r.object!==null),own=cl.modules.find(r=>r.module===a.subject.module);
 ck("closure_45_44_1",cl.modules.length===45&&pr.length===44&&cl.counts.qualified_prior_modules===44&&cl.counts.pending_prior_modules===0&&cl.counts.own_pending===1);
 ck("closure_object_bytes",pr.reduce((n,r)=>n+r.object.bytes,0)===32709648);
 ck("closure_own_pending",!!own&&eq(own.source,a.subject.source)&&own.object===null&&own.qualification===null&&eq(own.imports,["P196.CarrySwitchOriginalPhysicalPeriodicity"]));
 ck("closure_embedded_API",eq(Object.fromEntries(Object.entries(a.complete_source_closure).filter(([k])=>k!=="document")),cl));
 for(const r of pr){const scope=r.module,p=x.pool.providers.find(p=>p.module===r.module);ck("prior_exists",!!p,scope);ck("prior_source",!!p&&eq(r.source,p.source),scope);ck("prior_object",!!p&&eq(r.object,p.object),scope);ck("prior_imports",!!p&&eq(r.imports,p.imports),scope);ck("prior_scope_locator",r.qualification.document.git_blob===x.poolPin.git_blob&&eq(r.qualification.path,["providers",x.pool.providers.findIndex(p=>p.module===r.module)]),scope);ck("prior_qualified_status",r.status==="EXISTING_QUALIFIED_PROVIDER_SCOPE_UNCHANGED",scope);}
 const by=new Map(cl.modules.map(r=>[r.module,r])),seen=new Set(),visiting=new Set();let cycle=false,missing=[];
 const walk=n=>{if(["Std","Lean"].includes(n))return;if(visiting.has(n)){cycle=true;return;}if(seen.has(n))return;const r=by.get(n);if(!r){missing.push(n);return;}visiting.add(n);for(const q of r.imports)walk(q);visiting.delete(n);seen.add(n);};walk(a.subject.module);
 ck("exact_transitive_closure",seen.size===45&&missing.length===0&&!cycle);
 ck("topological_order_complete",cl.topological_order.length===45&&new Set(cl.topological_order).size===45&&cl.topological_order.every(n=>by.has(n)));
 for(const r of cl.modules)for(const q of r.imports)if(!["Std","Lean"].includes(q))ck("topological_import",cl.topological_order.indexOf(q)<cl.topological_order.indexOf(r.module),r.module+" -> "+q);
 ck("no_pending_contact_or_control_import",!cl.modules.some(r=>/OriginalContact|ActualProfileControls|FiniteRenewal/.test(r.module)&&r.module!==a.subject.module));
 ck("source_current_unconsumed",!x.context.excluded_source_ids.includes(a.subject.source.git_blob));
 ck("actual32_authority_pins",eq(a.current_authority.provider_table,x.poolPin)&&eq(a.current_authority.actual32_adoption,x.adoptionPin)&&eq(a.current_authority.current953,x.contextPin));
 for(const f of x.addition.files){ck("addition_empty_before",f.before_utf8==="");ck("addition_before_hash",eq(H.textPin(f.before_utf8),f.before));ck("addition_after_hash",eq(H.textPin(f.after_utf8),f.after));ck("addition_exact_subject",f.after_utf8===(f.role==="source"?src:drv));}
 ck("addition_exact_two",x.addition.files.length===2);
 for(const r of x.delivery){ck("author_complete_readback",eq(r.pin,p3(r.expected)),r.path);}
 return out;
};
export { textPin, canonical };
