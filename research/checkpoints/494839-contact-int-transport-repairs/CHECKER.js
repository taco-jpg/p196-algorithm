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

function verifyContactComponents(input,read,identity){
 const checks=[],canon=v=>JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))]))):v);
 const same=(a,b)=>canon(a)===canon(b),p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),doc=x=>JSON.parse(read(x.git_blob)),get=(x,path)=>path.reduce((v,k)=>v?.[k],x);
 const ck=(id,ok)=>checks.push({id,ok:!!ok}),verify=(pin,id)=>ck(id,same(identity(read(pin.git_blob)),p(pin)));
 const old=doc(input.prior_API),src=read(input.source.git_blob),driver=read(input.driver.git_blob),inv=doc(input.inverse),ds=doc(input.components.DECLARATIONS).declarations,ts=doc(input.components.TYPES),cs=doc(input.components.CONTRACTS).contracts,cl=doc(input.components.CLOSURE),copies=doc(input.components.PRIVATE_COPIES).copies,table=doc(input.providers).providers,ctx=doc(input.context),ad=doc(input.adoption);
 for(const [k,v]of Object.entries({source:input.source,driver:input.driver,inverse:input.inverse,prior:input.prior_API,...input.components}))verify(v,"identity."+k);
 ck("source_before",old.whole_source_utf8===inv.before_utf8);ck("source_after",src===inv.after_utf8);
 ck("source_before_hash",same(identity(inv.before_utf8),p(inv.before)));ck("source_after_hash",same(identity(inv.after_utf8),p(inv.after)));
 let cur=inv.before_utf8;for(const [i,r]of inv.regions.entries()){ck("forward."+i,cur.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);cur=cur.slice(0,r.start_utf16)+r.after+cur.slice(r.start_utf16+r.before.length);}ck("forward.complete",cur===src);
 for(const [i,r]of [...inv.regions].reverse().entries()){ck("reverse."+i,cur.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);cur=cur.slice(0,r.start_utf16)+r.before+cur.slice(r.start_utf16+r.after.length);}ck("reverse.complete",cur===inv.before_utf8);
 ck("two_local_regions",inv.regions.length===2);ck("explicit_end_bounds",src.includes("exact ⟨Int.ofNat_le.mpr hPositive,Int.ofNat_le.mpr hSmall⟩"));ck("explicit_phase_bound",src.includes("exact Int.ofNat_le.mpr hPhaseLower"));
 ck("driver_immutable",same(p(input.driver),p(old.subject.driver))&&driver===old.complete_public_type_driver.whole_utf8);
 ck("declaration_order",same(ds.map(x=>x.name),old.own_declarations.map(x=>x.name)));
 let changed=0;for(const [i,x]of ds.entries()){
 const prior=old.own_declarations[i];ck("decl."+i+".source",same(p(x.source),p(input.source)));
 ck("decl."+i+".extent",src.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
 ck("decl."+i+".header_extent",src.slice(x.source_header_start_utf16,x.source_header_end_utf16)===x.full_header);
 ck("decl."+i+".header_retained",x.full_header===prior.full_header);
 ck("decl."+i+".header_hash",same(identity(x.full_header),p(x.header_identity)));ck("decl."+i+".body_hash",same(identity(x.full_declaration),p(x.declaration_identity)));
 if(x.full_declaration!==prior.full_declaration)changed++;
 }ck("one_changed_body",changed===1);
 for(const [i,t]of ts.public_types.entries()){const prior=old.public_types[i],x=get({own_declarations:ds},t.api_declaration_locator);ck("type."+i+".source",same(p(t.source),p(input.source)));
 ck("type."+i+".declaration",x.full_header===t.full_header&&x.full_type===t.full_type);ck("type."+i+".header_retained",t.full_header===prior.full_header);ck("type."+i+".type_retained",t.full_type===prior.full_type);
 ck("type."+i+".example_retained",t.full_imported_example===prior.full_imported_example);ck("type."+i+".driver_extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
 ck("type."+i+".source_extent",src.slice(t.source_header_start_utf16,t.source_header_end_utf16)===t.full_header);}
 const audits=(s,ns)=>[...s.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1].startsWith(ns+".")?x[1]:ns+"."+x[1]);ck("audits_source",same(audits(src,old.subject.namespace),ts.ordered_audits));ck("audits_driver",same(audits(driver,old.subject.namespace),ts.ordered_audits));

 for(const [i,c]of cs.entries()){const raw=read(c.source.git_blob),r=cl.modules.find(x=>x.module===c.module);verify(c.source,"contract."+i+".owner");
 ck("contract."+i+".span",raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ck("contract."+i+".header",c.full_header===old.direct_defining_contracts.contracts[i].full_header);
 ck("contract."+i+".body_hash",same(identity(c.full_declaration),p(c.declaration_identity)));ck("contract."+i+".current_owner",same(p(r.source),p(c.source)));
 }
 for(const [i,c]of copies.entries()){const local=src.slice(...c.local_span),donor=read(c.donor.source.git_blob);ck("copy."+i+".local",local===c.full_declaration);ck("copy."+i+".donor",donor.slice(...c.donor.source_span)===local);ck("copy."+i+".hash",same(identity(local),p(c.declaration_identity)));}
 for(const [i,c]of doc(input.standard).contracts.entries()){verify(c.source,"standard."+i+".source");ck("standard."+i+".span",read(c.source.git_blob).slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);}
 ck("pool58",table.length===58);ck("context960",ctx.count===960);ck("current_source_fresh",!ctx.excluded_source_ids.includes(input.source.git_blob));
 const seen=new Set(),expected=[];ck("closure.unique",new Set(cl.modules.map(x=>x.module)).size===cl.modules.length);ck("closure.order_set",same([...cl.topological_order].sort(),cl.modules.map(x=>x.module).sort()));
 for(const mod of cl.topological_order){const r=cl.modules.find(x=>x.module===mod),id="closure."+mod+".";
 ck(id+"topology",r.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(mod);
 for(const to of r.imports.filter(x=>x.startsWith("P196.")))expected.push(mod+" -> "+to);
 if(r.object){const q=table.find(x=>x.module===mod);ck(id+"qualified_source",!!q&&same(p(r.source),p(q.source)));ck(id+"qualified_object",!!q&&same(p(r.object),p(q.object)));ck(id+"imports",same(r.imports,q.imports));ck(id+"original_scope",r.qualification.original_scope_unchanged===true);}
 else{verify(r.source,id+"pending_source");const im=[...read(r.source.git_blob).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));ck(id+"pending_imports",same(im,r.imports));}
 if(r.original34_uninvoked){const u=get(ad,r.original34_uninvoked.path);ck(id+"historical_uninvoked",!!u&&u.module===r.module&&same(p(u.source),p(r.historical_prior_owner.source)));}
 }
 ck("closure.edges",same(expected.sort(),cl.edges.map(x=>x.from+" -> "+x.to).sort()));
 ck("closure.counts",cl.counts.modules===cl.modules.length&&cl.counts.qualified_providers===cl.modules.filter(x=>x.object).length&&cl.counts.pending_parent_sources===cl.modules.filter(x=>!x.object&&x.module!==old.subject.module).length);
 ck("closure.own",cl.modules.find(x=>x.module===old.subject.module)?.source.git_blob===input.source.git_blob);
 return{schema:"P196_CONTACT_INT_TRANSPORT_AUTHOR_CHECKS_V1",module:old.subject.module,comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks,execution:{source:0,driver:0,original_endpoint:0}};
}
export function verifyContact(input, readSavedText){return verifyContactComponents(input,readSavedText,textPin);}
