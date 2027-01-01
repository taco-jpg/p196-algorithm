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

function checkFirstLoss34(input, read, identity) {
  const checks=[]; const canonical=v=>JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(canonical(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canonical(v[k]))]))):v);
  const same=(a,b)=>canonical(a)===canonical(b);
  const check=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok?{detail}: {})});
  const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const doc=p=>JSON.parse(read(p.git_blob));
  const verify=(p,id)=>check(id,same(identity(read(p.git_blob)),pin(p)),p.git_blob);
  const deref=(o,path)=>path.reduce((v,k)=>v?.[k],o);
  const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const audit=(s,ns)=>[...s.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1].startsWith(ns+".")?m[1]:ns+"."+m[1]);
  const providers=doc(input.authority.providers).providers,adoption=doc(input.authority.adoption),context=doc(input.authority.context);
  for(const [k,p] of Object.entries(input.authority))verify(p,"authority.identity."+k);
  check("authority.current58",providers.length===58);
  check("authority.current960",context.count===960&&context.excluded_source_ids.length===960&&new Set(context.excluded_source_ids).size===960);
  check("authority.four_admissions",adoption.source_and_type_admissions.length===4);
  let subjectIndex=0;
  for(const s of input.subjects) {
    const a=doc(s.API),prior=doc(a.historical_API),inv=doc(s.inverse),src=read(a.subject.source.git_blob),driver=read(a.subject.driver.git_blob),prefix="subject"+subjectIndex+".";
    for(const [label,p] of Object.entries({API:s.API,source:a.subject.source,driver:a.subject.driver,inverse:s.inverse,prior_API:a.historical_API,prior_peer:s.prior_peer}))verify(p,prefix+"identity."+label);
    check(prefix+"whole_API_source",src===a.whole_source_utf8);
    check(prefix+"whole_API_driver",driver===a.complete_public_type_driver.whole_utf8);
    check(prefix+"source_before",same(identity(inv.before_utf8),pin(inv.before))&&prior.whole_source_utf8===inv.before_utf8);
    check(prefix+"source_after",same(identity(inv.after_utf8),pin(inv.after))&&src===inv.after_utf8);
    let current=inv.before_utf8;
    inv.regions.forEach((r,i)=>{check(prefix+"inverse.forward."+i,current.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);current=current.slice(0,r.start_utf16)+r.after+current.slice(r.start_utf16+r.before.length);});
    check(prefix+"inverse.forward_complete",current===src);
    [...inv.regions].reverse().forEach((r,i)=>{check(prefix+"inverse.reverse."+i,current.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);current=current.slice(0,r.start_utf16)+r.before+current.slice(r.start_utf16+r.after.length);});
    check(prefix+"inverse.reverse_complete",current===inv.before_utf8);
    check(prefix+"driver_unchanged",same(pin(a.subject.driver),pin(prior.subject.driver)));
    check(prefix+"no_unsupported_tactic",!/^\s*by_contra\b/m.test(src));
    check(prefix+"imports_unchanged",same(imports(src),imports(inv.before_utf8)));
    check(prefix+"declaration_order",same(a.own_declarations.map(x=>x.name),prior.own_declarations.map(x=>x.name)));
    for(const d of a.own_declarations){
      const old=prior.own_declarations.find(x=>x.name===d.name),id=prefix+"decl."+d.name+".";
      check(id+"extent",src.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
      check(id+"header_retained",d.full_header===old.full_header);
      check(id+"header_hash",same(identity(d.full_header),pin(d.header_identity)));
      check(id+"body_hash",same(identity(d.full_declaration),pin(d.declaration_identity)));
      check(id+"current_owner",same(pin(d.source),pin(a.subject.source)));
      check(id+"change_flag",d.body_changed===(d.full_declaration!==old.full_declaration));
    }
    for(const [i,t] of a.public_types.entries()){
      const old=prior.public_types[i],d=deref(a,t.api_declaration_locator),id=prefix+"type."+i+".";
      check(id+"declaration",d?.full_header===t.full_header&&d?.qualified_name===t.qualified_name);
      check(id+"full_type_unchanged",t.full_type===old.full_type);
      check(id+"header_unchanged",t.full_header===old.full_header);
      check(id+"example_unchanged",t.full_imported_example===old.full_imported_example);
      check(id+"source_header_extent",src.slice(t.source_header_start_utf16,t.source_header_end_utf16)===t.full_header);
      check(id+"driver_extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
      check(id+"example_identity",same(identity(t.full_imported_example),pin(t.example_identity)));
      check(id+"current_source",same(pin(t.source),pin(a.subject.source)));
      check(id+"current_driver",same(pin(t.driver),pin(a.subject.driver)));
    }
    check(prefix+"audits_retained",same(a.ordered_audits,prior.ordered_audits.map(x=>typeof x==="string"?x:x.qualified_name)));
    check(prefix+"source_audits",same(audit(src,a.subject.namespace),a.ordered_audits));
    check(prefix+"driver_audits",same(audit(driver,a.subject.namespace),a.ordered_audits));
    for(const [i,c] of a.direct_defining_contracts.contracts.entries()){
      const owner=read(c.source.git_blob),id=prefix+"contract."+i+".";
      verify(c.source,id+"owner");
      check(id+"complete_span",owner.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
      check(id+"header",c.full_declaration.includes(c.full_header));
      check(id+"declaration_hash",same(identity(c.full_declaration),pin(c.declaration_identity)));
      check(id+"header_hash",same(identity(c.full_header),pin(c.header_identity)));
      const row=a.complete_source_closure.modules.find(x=>x.module===c.module);
      check(id+"current_cone_owner",!!row&&same(pin(row.source),pin(c.source)));
    }
    for(const [i,c] of a.standard_library_dependencies.contracts.entries()){
      verify(c.source,prefix+"standard."+i+".owner");
      check(prefix+"standard."+i+".full_span",read(c.source.git_blob).slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
      check(prefix+"standard."+i+".identity",same(identity(c.full_declaration),pin(c.declaration_identity)));
    }
    const cl=a.complete_source_closure,mods=cl.modules,seen=new Set(),order=cl.topological_order;
    const {reference,...embedded}=cl;check(prefix+"closure.standalone",same(embedded,doc(reference)));
    check(prefix+"declarations.standalone",same(a.own_declarations,doc(a.declaration_document).declarations));
    check(prefix+"types.standalone",same(a.public_types,doc(a.public_type_document).public_types));
    check(prefix+"contracts.standalone",same(a.direct_defining_contracts.contracts,doc(a.direct_defining_contracts.reference).contracts));
    const priorPeer=doc(s.prior_peer);check(prefix+"prior_peer_source",same(pin(priorPeer.subject.source),pin(inv.before)));
    check(prefix+"prior_peer_driver",same(pin(priorPeer.subject.driver),pin(a.subject.driver)));
    check(prefix+"fresh_not_consumed",!context.excluded_source_ids.includes(a.subject.source.git_blob));
    if(subjectIndex===0){const rejection=adoption.rejected_sources.find(x=>x.module===a.subject.module);check(prefix+"measured_rejection",rejection?.status==="REJECTED"&&same(pin(rejection.source),pin(inv.before)));check(prefix+"stdout_identity",rejection.evidence.source_stdout.git_blob===inv.diagnostic.git_blob);}
    else check(prefix+"preventive_not_entered",!adoption.consumed.some(x=>x.module===a.subject.module));
    check(prefix+"closure.unique",new Set(mods.map(x=>x.module)).size===mods.length);
    check(prefix+"closure.order_set",same([...order].sort(),mods.map(x=>x.module).sort()));
    const expectedEdges=[];
    for(const row of mods){
      const id=prefix+"closure."+row.module+".";
      for(const m of row.imports.filter(x=>x.startsWith("P196.")))expectedEdges.push({from:row.module,to:m});
      if(row.object){
        const q=providers.find(x=>x.module===row.module);
        check(id+"qualified_source",!!q&&same(pin(q.source),pin(row.source)));
        check(id+"qualified_object",!!q&&same(pin(q.object),pin(row.object)));
        check(id+"qualified_imports",!!q&&same(q.imports,row.imports));
        check(id+"qualification_locator",same(deref(doc(row.qualification.document),row.qualification.path),q));
        check(id+"original_scope",row.qualification.original_scope_unchanged===true);
      } else {
        verify(row.source,id+"pending_source");
        check(id+"pending_imports",same(imports(read(row.source.git_blob)),row.imports));
        check(id+"no_object",row.object==null);
        if(row.qualification?.document?.git_blob===input.authority.adoption.git_blob){const q=deref(adoption,row.qualification.path);check(id+"uninvoked_locator",!!q&&q.module===row.module&&same(pin(q.source),pin(row.source))&&row.qualification.path[0]==="uninvoked");}
      }
    }
    const normalize=es=>es.map(x=>x.from+" -> "+x.to).sort();
    check(prefix+"closure.complete_edges",same(normalize(expectedEdges),normalize(cl.edges)));
    for(const mod of order){const row=mods.find(x=>x.module===mod);check(prefix+"topology."+mod,row.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(mod);}
    const own=mods.find(x=>x.module===a.subject.module);
    check(prefix+"closure.own",own?.object===null&&same(pin(own.source),pin(a.subject.source)));
    check(prefix+"closure.counts",mods.length===(subjectIndex===0?53:72)&&mods.filter(x=>!!x.object).length===(subjectIndex===0?52:56));
    const walk=(v,path=[])=>{if(!v||typeof v!=="object")return;for(const [k,x] of Object.entries(v)){if(k==="original34_uninvoked"){const got=deref(adoption,x.path);check(prefix+"uninvoked."+path.join("."),x.path?.[0]==="uninvoked"&&Number.isInteger(x.path[1])&&x.path[1]>=0&&!!got,{path:x.path});}else walk(x,[...path,k]);}};
    walk(a);
    subjectIndex++;
  }
  const rootPeer=doc(input.current_rank_stock_peer);verify(input.current_rank_stock_peer,"current_parent_peer.identity");
  for(const p of rootPeer.subjects){const a=doc(input.subjects[1].API),row=a.complete_source_closure.modules.find(x=>x.source.git_blob===p.source.git_blob);check("current_parent_peer."+p.source.git_blob,!!row&&same(pin(row.source),pin(p.source)));verify(p.API,"current_parent_API."+p.source.git_blob);}
  for(const [which,m] of [["map",doc(input.author_map)],["append",doc(input.author_append)]])for(const row of m.files||[])verify(row,"delivery."+which+"."+row.path);
  return {schema:"P196_FIRST_LOSS34_DISTINCT_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks,execution:{native_invocations:0,original_endpoint_requests:0}};
}
export function verifyFirstLoss34(input, readSavedText) { return checkFirstLoss34(input, readSavedText, textPin); }
