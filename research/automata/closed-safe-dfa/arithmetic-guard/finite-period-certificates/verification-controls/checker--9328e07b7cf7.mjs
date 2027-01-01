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

function reviewFiniteDominance(I) {
 const rows=[],C=(name,pass)=>rows.push({name,pass:!!pass}),same=(a,b)=>canonical(a)===canonical(b),clean=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),raw=p=>I.texts[p.git_blob],J=p=>JSON.parse(raw(p)),at=(o,p)=>p.reduce((x,k)=>x?.[k],o),imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 const checkPin=(n,s,p)=>C(n,typeof s==="string"&&same(textPin(s),clean(p)));
 for(const [role,p]of Object.entries(I.refs))checkPin("input."+role,raw(p),p);
 const a=J(I.refs.API),s=raw(I.refs.source),d=raw(I.refs.driver),cd=J(I.refs.contracts),cl=J(I.refs.closure),pool=J(I.refs.actual77),ad=J(I.refs.actual37_adoption),ctx=J(I.refs.context980),dd=J(a.declaration_document),td=J(a.public_type_document),std=J(a.standard_library_reuse.reference),hist=J(a.author_local_proof_history),add=J(I.refs.addition_inverse);
 C("subject.source",same(a.subject.source,I.refs.source));C("subject.driver",same(a.subject.driver,I.refs.driver));
 C("subject.module",a.subject.module==="P196.CarrySwitchOriginalFinitePeriodCertificate");
 C("subject.namespace",a.subject.namespace==="N152CarrySeparation.CarrySwitchOriginalFinitePeriodCertificate");
 C("source.whole",a.whole_source_utf8===s);C("driver.whole",a.complete_public_type_driver.full_source_utf8===d);C("driver.pin",same(a.complete_public_type_driver.source,I.refs.driver));
 C("source.imports",same(imports(s),["P196.CarrySwitchOriginalActualNondepletingTail","P196.CarrySwitchOriginalContactForward"]));C("driver.import",same(imports(d),[a.subject.module]));
 C("declarations.count",a.own_declarations.length===2&&[...s.matchAll(/^theorem\s+\w+/gm)].length===2);
 C("types.count",a.public_types.length===2&&[...d.matchAll(/^example\b/gm)].length===2);
 C("declarations.doc",same(dd.declarations,a.own_declarations));C("types.doc",same(td.public_types,a.public_types));C("types.driver",td.full_driver_utf8===d);
 C("source.audit_order",same(audits(s),a.own_declarations.map(x=>x.name)));C("driver.audit_order",same(audits(d),a.ordered_audits));C("types.audit_order",same(td.ordered_audits,a.ordered_audits));C("types.name_order",same(a.public_type_order,a.own_declarations.map(x=>x.qualified_name)));
 for(const [i,x]of a.own_declarations.entries()){
  const t=a.public_types[i],decl=s.slice(x.start_utf16,x.end_utf16),header=decl.slice(0,decl.indexOf(" := by")).trim(),typ=header.replace(/^theorem\s+\w+\s*/,"").trim(),example=d.slice(t.driver_start_utf16,t.driver_end_utf16);
  C("decl."+i+".owner",same(x.source,I.refs.source));C("decl."+i+".slice",decl===x.complete_declaration);C("decl."+i+".header",header===x.complete_header);C("decl."+i+".public",x.kind==="theorem"&&x.visibility==="public"&&x.private===false);C("decl."+i+".name",x.qualified_name===a.subject.namespace+"."+x.name);
  checkPin("decl."+i+".hash",decl,x.declaration_identity);checkPin("decl."+i+".header_hash",header,x.header_identity);
  C("type."+i+".owners",same(t.source,I.refs.source)&&same(t.driver,I.refs.driver));C("type."+i+".source_extent",t.source_start_utf16===x.start_utf16&&t.source_end_utf16===x.end_utf16);
  C("type."+i+".names",t.name===x.name&&t.source_declaration_name===x.name&&t.qualified_name===x.qualified_name);C("type."+i+".header",t.complete_header===header&&same(t.header_identity,x.header_identity));C("type."+i+".full",t.complete_type===typ&&t.full_type===typ);
  C("type."+i+".example",example===t.full_example&&example===t.full_imported_example);C("type."+i+".example_type",example.slice(0,example.indexOf(" :=\n")).replace(/^example\s*/,"").trim()===typ);
  C("type."+i+".application",example.slice(example.indexOf(" :=\n")+4).trim()===x.qualified_name+" q L threshold ha c hc p hp hReturn n hStart"+(i===1?" hDominates":""));checkPin("type."+i+".example_hash",example,t.example_identity);
  for(const [j,p]of ["(ha : FoldedDecimal.Admissible L q)","(hc : ActualProfile q L threshold c)","(hp : 0<p)","(hReturn : iterate profileSuccessor p c=c)","(n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)"].entries())C("type."+i+".premise."+j,header.includes(p));
  C("type."+i+".no_greatest_low",!/\b(?:GreatestActual|hLow|LowBound)\b/.test(header));
 }
 C("lexical_scope",s.slice(s.indexOf("open "),s.indexOf("/-- Finite")).trim()===d.slice(d.indexOf("open "),d.indexOf("\nexample")).trim());
 for(const [label,x]of [["source",s],["driver",d]]){
  C(label+".autoImplicit",x.includes("set_option autoImplicit false"));C(label+".async",x.includes("set_option Elab.async false"));
  C(label+".no_bypass",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(x.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ")));
 }
 const tail=a.own_declarations[1].complete_header;
 for(const [i,p]of ["(∀ i : Nat, 0≤cycleStockShift c p i)","(∀ k : Nat, Realizes q L threshold c (2*p+3) (n+p*k))","Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)","actualStock q L c n (s+p*k) i =","actualStock q L c n s i+(k : Int)*cycleStockShift c p i)"].entries())C("tail.conclusion."+i,tail.includes(p));
 for(const [i,p]of ["have hReserve : max (3 : Nat) 1+2*p=2*p+3","exact Nat.add_comm 3 (2*p)","supplied_reserve_forward_window q L threshold ha c 3 p n","q L threshold ha c hc p hp hReturn n p hWindow\n      0 1 (by omega)).2 i","simpa only [Nat.mul_one,Nat.zero_add,Int.one_mul] using h","simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_neg hi]","unfold actualStock\n        exact Int.ofNat_nonneg _","c hc p hp hReturn hNonnegative n hStart"].entries())C("body.binding."+i,s.includes(p));

 C("contracts.reference",same(a.direct_defining_contracts.reference,I.refs.contracts));C("contracts.full",same(a.direct_defining_contracts.contracts,cd.contracts));C("contracts.count",cd.contracts.length===21&&a.direct_defining_contracts.count===21);C("contracts.suppliers",cd.whole_suppliers.length===13&&same(a.whole_supplier_sources,cd.whole_suppliers));
 for(const [i,w]of cd.whole_suppliers.entries()){
  checkPin("supplier."+i+".hash",w.complete_source_utf8,w.source);C("supplier."+i+".independent_read",raw(w.source)===w.complete_source_utf8);
  C("supplier."+i+".authority",same(w.qualification.document,I.refs.actual77));const p=at(pool,w.qualification.path);
  C("supplier."+i+".module",p&&p.module===w.module);C("supplier."+i+".source",p&&same(p.source,w.source));C("supplier."+i+".imports",p&&same(p.imports,imports(w.complete_source_utf8)));
 }
 for(const [i,x]of cd.contracts.entries()){
  const whole=raw(x.source),p=at(pool,x.current_qualification.path);
  C("contract."+i+".owner",typeof whole==="string"&&cd.whole_suppliers.some(w=>w.module===x.module&&same(w.source,x.source)));
  C("contract."+i+".span",typeof whole==="string"&&whole.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  C("contract."+i+".header_prefix",x.full_declaration.startsWith(x.full_header));checkPin("contract."+i+".hash",x.full_declaration,x.declaration_identity);checkPin("contract."+i+".header_hash",x.full_header,x.header_identity);
  C("contract."+i+".name",x.qualified_name===x.namespace+"."+x.name);C("contract."+i+".authority",same(x.current_qualification.document,I.refs.actual77));C("contract."+i+".current_source",p&&p.module===x.module&&same(p.source,x.source));
 }
 for(const name of ["supplied_reserve_forward_window","actual_supplied_window_stock_phases","actual_supplied_nondepleting_tail","actualStock","Realizes","ActualProfile"])C("contract.required."+name,cd.contracts.some(x=>x.name===name));
 C("standard.count",std.contracts.length===3&&std.whole_sources.length===2);C("standard.API",same(a.standard_library_reuse.contracts,std.contracts));C("standard.names",same(std.contracts.map(x=>x.qualified_name),["List.getD_eq_getElem?_getD","List.getD_getElem?","Int.ofNat_nonneg"]));
 for(const [i,w]of std.whole_sources.entries()){checkPin("standard.owner."+i+".hash",w.complete_source_utf8,w.source);C("standard.owner."+i+".read",raw(w.source)===w.complete_source_utf8);C("standard.owner."+i+".release",w.url.startsWith("https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/"));}
 for(const [i,x]of std.contracts.entries()){C("standard.contract."+i+".span",raw(x.source).slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);C("standard.contract."+i+".header",x.full_declaration.startsWith(x.full_header));checkPin("standard.contract."+i+".hash",x.full_declaration,x.declaration_identity);}
 const {reference,...embedded}=a.complete_source_closure;C("closure.reference",same(reference,I.refs.closure));C("closure.full",same(embedded,cl));C("closure.root",cl.root===a.subject.module);C("closure.counts",same(cl.counts,{modules:72,qualified_parents:71,pending_parent_sources:0,own_uncompiled:1,edges:103}));
 const mm=new Map(cl.modules.map(m=>[m.module,m])),top=new Map(cl.topological_order.map((m,i)=>[m,i]));C("closure.unique72",cl.modules.length===72&&mm.size===72);C("closure.topology_unique",cl.topological_order.length===72&&top.size===72);
 for(const [i,m]of cl.modules.entries()){
  C("closure."+i+".topology",top.has(m.module));
  if(m.module===a.subject.module){C("closure."+i+".own_source",same(m.source,I.refs.source));C("closure."+i+".own_pending",m.status==="OWN_SOURCE_AND_DRIVER_NATIVE_PENDING"&&m.native_claim===false&&!m.object);C("closure."+i+".own_imports",same(m.imports,imports(s)));}
  else{const p=at(pool,m.qualification.path);
   C("closure."+i+".locator",same(m.qualification.document,I.refs.actual77)&&m.qualification.path[0]==="providers"&&Number.isInteger(m.qualification.path[1])&&m.qualification.path[1]>=0);
   C("closure."+i+".module",p&&p.module===m.module);C("closure."+i+".source",p&&same(p.source,m.source));C("closure."+i+".object",p&&same(p.object,m.object));C("closure."+i+".imports",p&&same(p.imports,m.imports));C("closure."+i+".scope",p&&same(p,m.original_scope_record));C("closure."+i+".status",m.status==="QUALIFIED_ORIGINAL_PROVIDER_EXACT_SCOPE_REUSED");
  }
  for(const dep of m.imports.filter(x=>x.startsWith("P196."))){C("closure."+i+".dep."+dep,mm.has(dep));C("closure."+i+".order."+dep,top.get(dep)<top.get(m.module));}
 }
 const edges=cl.modules.flatMap(m=>m.imports.filter(x=>x.startsWith("P196.")).map(to=>({from:m.module,to})));C("closure.edges",same(cl.edges,edges)&&edges.length===103);
 const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const x of mm.get(m).imports.filter(x=>x.startsWith("P196.")))visit(x);}visit(a.subject.module);C("closure.necessary72",reached.size===72);
 C("authority.pool",same(a.current_authority.actual77,I.refs.actual77));C("authority.adoption",same(a.current_authority.adoption,I.refs.actual37_adoption));C("authority.context",same(a.current_authority.current980,I.refs.context980));
 C("authority.counts",a.current_authority.object_count===77&&a.current_authority.object_bytes===47937200&&a.current_authority.consumed_source_count===980);
 C("authority.pool_counts",pool.providers.length===77&&pool.counts.object_bytes===47937200);C("authority.pool_adoption",same(pool.adoption,I.refs.actual37_adoption));C("authority.pool_context",same(pool.current980,I.refs.context980));
 C("authority.actual_result",Array.isArray(ad.findings)&&ad.findings.length===0&&ad.comparisons===4294&&ad.source_and_type_admissions.length===18);
 C("authority.exclusions",ctx.count===980&&ctx.excluded_source_ids.length===980&&new Set(ctx.excluded_source_ids).size===980);C("authority.fresh",!ctx.excluded_source_ids.includes(a.subject.source.git_blob));
 C("authority.no_pending_parents",cl.modules.filter(m=>m.module!==a.subject.module).every(m=>m.object&&m.qualification));

 C("addition.reference",same(a.whole_addition_inverse,I.refs.addition_inverse));C("addition.unmodified_existing",add.existing_project_source_edits===0&&add.existing_definitions_modified===0);C("addition.two",add.documents.length===2);
 for(const [i,x]of add.documents.entries()){const expected=i===0?s:d,pin=i===0?I.refs.source:I.refs.driver;C("addition."+i+".role",x.role===(i===0?"source":"driver"));C("addition."+i+".empty",x.before==="");checkPin("addition."+i+".before",x.before,x.before_pin);C("addition."+i+".whole",x.after===expected);C("addition."+i+".pin",same(x.after_pin,pin));checkPin("addition."+i+".after",x.after,x.after_pin);}
 checkPin("history.before",hist.before.whole_utf8,hist.before.pin);checkPin("history.after",hist.after.whole_utf8,hist.after.pin);C("history.current",hist.after.whole_utf8===s&&same(hist.after.pin,I.refs.source));C("history.one_region",hist.regions.length===1);
 let forward=hist.before.whole_utf8;for(const [i,x]of hist.regions.entries()){C("history."+i+".unique",forward.split(x.before).length===2);forward=forward.replace(x.before,x.after);}C("history.forward",forward===s);
 let reverse=s;for(const x of [...hist.regions].reverse())reverse=reverse.replace(x.after,x.before);C("history.reverse",reverse===hist.before.whole_utf8);
 C("history.closing_simplification_only",hist.regions[0].after==="          simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_neg hi]");C("history.headers",a.own_declarations.every(x=>hist.before.whole_utf8.includes(x.complete_header)));C("history.imports",same(imports(hist.before.whole_utf8),imports(s)));
 const files=[...J(I.refs.MAP).files,...J(I.refs.APPEND).files];C("delivery.count19",files.length===19);C("delivery.unique19",new Set(files.map(x=>x.path)).size===19);
 for(const [i,x]of files.entries()){checkPin("delivery."+i+".readback",raw(x.pin),x.pin);C("delivery."+i+".research",x.path.startsWith("research/checkpoints/494839-original-finite-period-certificate/")&&!/ACTIVATE|^P196\//.test(x.path));}
 C("claim.actuality",a.mathematical_contract.actuality_boundary.includes("ActualProfile remains a cofinal/unbounded premise")&&a.mathematical_contract.actuality_boundary.includes("not an entirely finite certificate"));
 C("claim.no_existence",a.mathematical_contract.existence==="No actual dominating return is constructed.");C("claim.outside38",a.selection_scope==="OUTSIDE_GUARD38_FIXED10; NO_NATIVE_SELECTION_OR_ENTRY");C("claim.no_execution",Object.values(a.execution).every(x=>x===0));C("claim.native_pending",a.status==="COMPLETE_SOURCE_DRIVER_API_STATIC_CLOSED_NATIVE_PENDING");
 return {schema:"P196_FINITE_DOMINANCE_FRONTIER_CHECKS_V1",status:rows.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,execution:{Lean:0,source:0,driver:0,provider:0,observer:0,native:0,original_endpoints:0,archives:0,ref_mutations:0}};
}

export { reviewFiniteDominance };
