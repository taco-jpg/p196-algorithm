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

export async function checkPeriodicSafety(refs, readText) {
  const checks=[], findings=[], data={}, raw={};
  const C=(name,pass,detail=null)=>{const r={name,pass:!!pass};if(detail!==null)r.detail=detail;checks.push(r);if(!r.pass)findings.push(r);};
  const eq=(a,b)=>canonical(a)===canonical(b);
  const pin=(x)=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  for(const [name,p] of Object.entries(refs.roles)) {
    const s=await readText(p.git_blob); raw[name]=s;
    C("whole identity "+name,eq(textPin(s),pin(p)));
    if(name!=="source"&&name!=="driver") data[name]=JSON.parse(s);
  }
  const S=raw.source,D=raw.driver,A=data.actual77,cl=data.closure;
  const expected=refs.expected;
  C("exact own source",eq(refs.subject.source,textPin(S)));
  C("exact own driver",eq(refs.subject.driver,textPin(D)));
  C("source single accepted import",eq([...S.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalActualNondepletingTail"]));
  C("driver exact own import",D.startsWith("import "+refs.subject.module+"\n"));
  C("source correct namespace",S.includes("namespace "+refs.subject.namespace+"\n"));
  C("declaration count",data.declarations.declarations.length===expected.declarations);
  C("private helper count",data.declarations.declarations.filter(d=>d.private).length===expected.private);
  const publics=data.declarations.declarations.filter(d=>!d.private);
  C("public type count",data.types.public_types.length===expected.public_types&&publics.length===expected.public_types);
  const names=new Set();
  for(const d of data.declarations.declarations) {
    C("unique declaration "+d.name,!names.has(d.name));names.add(d.name);
    C("full declaration slice "+d.name,S.slice(d.start_utf16,d.end_utf16)===d.complete_declaration);
    C("header slice "+d.name,d.complete_declaration.startsWith(d.complete_header+" :=")||d.complete_declaration.startsWith(d.complete_header+"\n:="));
    C("declaration owner "+d.name,eq(d.source,refs.subject.source));
    C("declaration identity "+d.name,eq(textPin(d.complete_declaration),d.declaration_identity));
    C("header identity "+d.name,eq(textPin(d.complete_header),d.header_identity));
  }
  for(let i=0;i<publics.length;i++) {
    const d=publics[i],t=data.types.public_types[i];
    C("full public name "+i,t.qualified_name===d.qualified_name);
    C("full public header "+i,t.complete_header===d.complete_header);
    C("full public source extent "+i,t.source_start_utf16===d.start_utf16&&t.source_end_utf16===d.end_utf16);
    C("full example slice "+i,D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_example);
    C("full example identity "+i,eq(textPin(t.full_example),t.example_identity));
    C("current public source owner "+i,eq(t.source,refs.subject.source));
    C("current public driver owner "+i,eq(t.driver,refs.subject.driver));
    if(d.kind==="theorem")C("literal imported theorem type "+i,t.full_example.startsWith(d.complete_header.replace("theorem "+d.name,"example")+" :="));
    else C("definition equality example "+i,t.full_example.includes("badControl c =")&&t.full_example.endsWith(":= rfl\n"));
  }
  C("full driver document",data.types.full_driver_utf8===D);
  const audits=publics.filter(d=>d.kind==="theorem").map(d=>d.qualified_name);
  C("exact audit count",audits.length===expected.audits);
  C("ordered full audits",eq(data.types.ordered_audits,audits));
  C("driver ordered audit text",eq([...D.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),audits));
  C("source ordered audit text",eq([...S.matchAll(/^#print axioms (\S+)/gm)].map(m=>refs.subject.namespace+"."+m[1]),audits));
  C("actual77 qualified count",A.providers.length===77&&A.counts.providers===77);
  C("actual77 adopted exact37",eq(A.adoption,refs.roles.adoption));
  C("actual980 current count",data.current980.count===980&&data.current980.excluded_source_ids.length===980);
  C("own source not consumed",!data.current980.excluded_source_ids.includes(refs.subject.source.git_blob));
  C("exact source closure count",cl.modules.length===expected.modules&&cl.counts.qualified_parents===expected.qualified_parents);
  C("no pending parent",cl.counts.pending_parent_sources===0&&cl.counts.own_uncompiled===1);
  const modules=new Map(cl.modules.map(m=>[m.module,m])), order=cl.topological_order;
  const derivedEdges=[];
  for(const m of cl.modules) {
    if(m.module===refs.subject.module) {
      C("own closure source",eq(m.source,refs.subject.source));
      C("own closure uncompiled",m.status==="OWN_SOURCE_AND_DRIVER_NATIVE_PENDING"&&m.native_claim===false);
      continue;
    }
    const q=m.qualification,p=A.providers[q.path[1]];
    C("current owner locator "+m.module,eq(q.document,refs.roles.actual77)&&q.path[0]==="providers"&&Number.isInteger(q.path[1])&&q.path[1]>=0);
    C("current exact source "+m.module,!!p&&p.module===m.module&&eq(p.source,m.source));
    C("current exact object "+m.module,!!p&&eq(p.object,m.object));
    C("preserved full scope "+m.module,eq(p,m.original_scope_record));
    const s=await readText(m.source.git_blob);
    C("full source identity "+m.module,eq(textPin(s),m.source));
    C("literal import list "+m.module,eq([...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),m.imports));
  }
  for(const m of cl.modules)for(const d of m.imports)if(d!=="Std"&&d!=="Init"){
    derivedEdges.push({from:m.module,to:d});
    C("complete import "+m.module+" -> "+d,modules.has(d));
    C("topological import "+m.module+" -> "+d,order.indexOf(d)<order.indexOf(m.module));
  }
  C("exact complete edge list",eq(derivedEdges,cl.edges));
  const reach=new Set();function visit(m){if(reach.has(m))return;reach.add(m);for(const d of modules.get(m).imports)if(modules.has(d))visit(d);}visit(refs.subject.module);
  C("no extraneous closure modules",reach.size===cl.modules.length);
  C("project defining contract count",data.contracts.contracts.length===expected.contracts);
  C("complete supplier count",data.contracts.whole_suppliers.length===expected.whole_suppliers);
  const suppliers=new Map(data.contracts.whole_suppliers.map(s=>[s.module,s]));
  for(const s of suppliers.values()) {
    C("whole defining source "+s.module,eq(textPin(s.complete_source_utf8),s.source));
    C("defining supplier current closure "+s.module,eq(modules.get(s.module).source,s.source));
  }
  for(const c of data.contracts.contracts){
    const s=suppliers.get(c.module);
    C("complete contract slice "+c.qualified_name,s.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    C("complete contract header "+c.qualified_name,c.full_declaration.startsWith(c.full_header));
    C("contract current owner "+c.qualified_name,eq(c.source,s.source));
    C("contract header identity "+c.qualified_name,eq(textPin(c.full_header),c.header_identity));
    C("contract declaration identity "+c.qualified_name,eq(textPin(c.full_declaration),c.declaration_identity));
  }
  C("standard contract count",data.standard.contracts.length===expected.standard_contracts);
  for(const s of data.standard.whole_sources)C("official whole source "+s.url,eq(textPin(s.complete_source_utf8),s.source)&&s.url.includes("/v4.19.0/src/Init/"));
  for(const c of data.standard.contracts){
    const s=data.standard.whole_sources.find(s=>s.source.git_blob===c.source.git_blob);
    C("standard exact slice "+c.qualified_name,!!s&&s.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    C("standard complete header "+c.qualified_name,c.full_declaration.startsWith(c.full_header));
  }
  C("whole addition only two new files",data.inverse.documents.length===2&&data.inverse.existing_project_source_edits===0);
  for(const d of data.inverse.documents){
    const s=d.role==="source"?S:D;
    C("whole addition before "+d.role,d.before===""&&eq(textPin(d.before),d.before_pin));
    C("whole addition after "+d.role,d.after===s&&eq(textPin(d.after),d.after_pin));
    C("whole inverse exact "+d.role,d.after.slice(0,d.after.length)===s&&d.before.length===0);
  }
  C("same supplied n interface",S.includes("(n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)"));
  C("positive reduced run proof",S.includes("Nat.ne_of_gt hr.1")&&S.includes("List.forall_mem_replicate"));
  C("true center proof",S.includes("physical_carry_tracks q L hSym")&&S.includes("h.1.2.2"));
  C("complete dependent return",S.includes("hReturn : iterate profileSuccessor p c = c"));
  C("finite prefix includes n",S.includes("(hPrefix : ∀ j : Nat, j ≤ n →"));
  C("original numeric supplier",S.includes("OverflowCarryNormalization.iterPairs_representation")&&S.includes("FoldedDecimal.representedBy_next_not_palindrome"));
  C("literal196 proposition",S.includes("Lychrel196.Decimal196Conjecture")&&S.includes("196 d q L threshold hCanonical hColumns"));
  C("all work execution counts zero",Object.values(data.work.execution).every(v=>v===0));
  return {schema:"P196_PERIODIC_SAFETY_AUTHOR_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_STATIC_CHECKS_PASS",subject:refs.subject,comparisons:checks.length,findings,checks,scope:"Pure text/pin/type/import/contract joins only; no Lean or source execution."};
}
