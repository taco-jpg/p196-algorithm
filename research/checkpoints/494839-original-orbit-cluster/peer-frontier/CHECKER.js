function reviewOrbitClusterFinal(input){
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

  const checks=[],findings=[],raw=r=>input.texts[input.roles[r].git_blob],doc=r=>JSON.parse(raw(r));
  const eq=(a,b)=>canonical(a)===canonical(b),pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),same=(a,b)=>!!a&&!!b&&eq(pin(a),pin(b)),at=(o,path)=>path.reduce((v,k)=>v==null?undefined:v[k],o);
  const check=(id,v)=>{const z={id,pass:!!v};checks.push(z);if(!v)findings.push(z);};
  const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),norm=s=>s.replace(/\s+/g," ").trim();
  const a=doc("API"),s=raw("source"),dr=raw("driver"),bp=doc("body_peer"),p=doc("source_packet"),dd=doc("declarations"),td=doc("types"),cs=doc("contracts"),sup=doc("suppliers"),g=doc("closure"),inv=doc("inverse");
  const actual=doc("current.actual59"),ctx=doc("current.current962"),adoption=doc("current.original36_adoption"),root=doc("current.root_current_graph"),bm=new Map(g.modules.map(m=>[m.module,m]));
  for(const [role,identity]of Object.entries(input.roles))check("input."+role,same(textPin(raw(role)),identity));
  for(const k of["source","driver"]){check("subject.API."+k,same(a.subject[k],input.roles[k]));check("subject.Root.packet."+k,same(p.subject[k],input.roles[k]));check("subject.closed.body."+k,same(bp.subject[k],input.roles[k]));}
  check("whole.source.API",a.whole_source_utf8===s);
  check("whole.driver.API",a.complete_public_type_driver.whole_driver_utf8===dr&&same(a.complete_public_type_driver.source,input.roles.driver));
  check("body.peer.closed.exact",bp.status==="BODY_AND_FOUR_FULL_DRIVER_TYPES_REVIEWED_CURRENT_API_PENDING"&&bp.comparisons===33&&bp.findings.length===0);
  check("body.peer.reference",same(a.independent_body_peer.document,input.roles.body_peer)&&a.independent_body_peer.comparisons===33&&a.independent_body_peer.status===bp.status);
  for(const k of["source","driver"])check("body.peer.locator."+k,same(at(bp,a.independent_body_peer[k+"_path"]),input.roles[k]));
  check("body.peer.six.topics",bp.mathematical_topics.length===6);
  check("own.counts",a.own_declarations.length===8&&a.counts.declarations===8&&a.counts.private_declarations===4&&a.public_types.length===4&&a.ordered_audits.length===2);
  check("own.parsed.declaration.order",eq([...s.matchAll(/^(?:private )?(?:def|theorem)\s+(\S+)/gm)].map(m=>m[1]),a.own_declarations.map(z=>z.name)));
  for(const[i,z]of a.own_declarations.entries()){
    const prior=bp.declarations.find(c=>c.name===z.name);
    check("declaration."+i+".source",same(z.source,input.roles.source));
    check("declaration."+i+".full.extent",s.slice(z.source_start_utf16,z.source_end_utf16)===z.full_declaration);
    check("declaration."+i+".UTF8.extent",utf8(s.slice(0,z.source_start_utf16)).length===z.source_start_byte&&utf8(s.slice(0,z.source_end_utf16)).length===z.source_end_byte);
    check("declaration."+i+".header.prefix",z.full_declaration.startsWith(z.full_header+" :="));
    check("declaration."+i+".header.identity",same(textPin(z.full_header),z.header_identity));
    check("declaration."+i+".whole.identity",same(textPin(z.full_declaration),z.declaration_identity));
    check("declaration."+i+".name",z.qualified_name===a.subject.namespace+"."+z.name&&z.module===a.subject.module);
    check("declaration."+i+".visibility",z.private===(z.visibility==="private")&&z.full_header.startsWith((z.private?"private ":"")+z.kind+" "+z.name));
    check("declaration."+i+".full.type",z.full_type===z.full_header.slice(((z.private?"private ":"")+z.kind+" "+z.name).length).trim());
    check("declaration."+i+".retained.body.header",prior&&prior.header===z.full_header&&prior.kind===z.kind&&prior.private===z.private);
  }
  check("declaration.document.exact",eq(dd.declarations,a.own_declarations)&&eq(dd.subject,a.subject)&&dd.counts.all===8&&dd.counts.private===4);
  check("source.import.inventory",eq(imports(s),a.direct_imports.map(z=>z.module))&&eq(imports(s),["P196.CarrySwitchConditionedActual","P196.CarrySwitchOriginalPeriodicFamily"]));
  check("driver.import.inventory",eq(imports(dr),[a.subject.module]));
  check("driver.four.examples",[...dr.matchAll(/^example\b/gm)].length===4);
  check("types.order",eq(a.public_type_order,a.public_types.map(z=>z.qualified_name))&&eq(a.public_types.map(z=>z.declaration_name),["CandidateAt","OrbitCluster","cofinal_actual_candidate_cluster","actual_stable_orbit_cluster_alternative"]));
  for(const[i,t]of a.public_types.entries()){
    const z=a.own_declarations.find(z=>z.name===t.declaration_name);
    check("type."+i+".source.driver",same(t.source,input.roles.source)&&same(t.driver,input.roles.driver));
    check("type."+i+".complete.source",t.complete_source_header===z.full_header&&t.complete_source_type===z.full_type);
    check("type."+i+".header.identity",same(t.source_header_identity,z.header_identity));
    check("type."+i+".own.extents",t.source_declaration_start_utf16===z.source_start_utf16&&t.source_declaration_end_utf16===z.source_end_utf16);
    check("type."+i+".example.extent",dr.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);
    check("type."+i+".example.UTF8.extent",utf8(dr.slice(0,t.driver_example_start_utf16)).length===t.driver_example_start_byte&&utf8(dr.slice(0,t.driver_example_end_utf16)).length===t.driver_example_end_byte);
    check("type."+i+".example.identity",same(textPin(t.complete_imported_example),t.imported_example_identity));
    check("type."+i+".explicit.arguments",eq(t.explicit_arguments,z.explicit_arguments));
    if(z.kind==="def"){
      const params=z.full_type.slice(0,z.full_type.lastIndexOf(" : Prop"));
      const body=z.full_declaration.slice(z.full_declaration.indexOf(" :=")+3).trim();
      const expected="example "+params+" : "+z.name+" "+z.explicit_arguments.join(" ")+" = ("+body+") := rfl";
      check("type."+i+".complete.definition.equality",norm(expected)===norm(t.complete_imported_example));
      check("type."+i+".definition.binding.kind",t.binding_kind==="DEFINITION_EQUALITY_RFL"&&t.complete_imported_example.endsWith(":= rfl"));
    }else{
      const expected=z.full_header.replace("theorem "+z.name,"example")+" :=\n  "+z.name+" "+z.explicit_arguments.join(" ");
      check("type."+i+".complete.theorem.application",norm(expected)===norm(t.complete_imported_example));
      check("type."+i+".theorem.binding.kind",t.binding_kind==="FULL_THEOREM_TYPE_APPLICATION");
    }
  }
  check("type.document.exact",eq(td.public_types,a.public_types)&&eq(td.public_type_order,a.public_type_order)&&eq(td.ordered_audits,a.ordered_audits));
  check("type.document.whole.driver",td.whole_driver_utf8===dr);
  check("type.document.lexical.opens",td.driver_open_context===dr.slice(0,dr.indexOf("example")));
  check("driver.definition.and.theorem.groups",eq(a.complete_public_type_driver.definition_equality_examples,[0,1])&&eq(a.complete_public_type_driver.theorem_type_examples,[2,3]));
  check("source.named.audit.order",eq(audits(s).map(n=>a.subject.namespace+"."+n),a.ordered_audits));
  check("driver.named.audit.order",eq(audits(dr),a.ordered_audits)&&eq(a.complete_public_type_driver.ordered_audits,a.ordered_audits));
  check("audit.excludes.definitions",eq(a.ordered_audits,a.public_types.filter(t=>t.kind==="theorem").map(t=>t.qualified_name)));
  check("explicit.implicit.options",s.includes("set_option autoImplicit false")&&dr.includes("set_option autoImplicit false"));
  for(const [r,pin0]of[["declarations",a.declaration_document],["types",a.public_type_document],["source_packet",a.Root_source_packet],["contracts",a.direct_defining_contracts.document],["closure",a.complete_source_closure.document],["suppliers",a.whole_supplier_sources.document],["inverse",a.whole_addition_inverse]])check("API.document."+r,same(pin0,input.roles[r]));
  check("contracts.count",cs.contracts.length===25&&cs.count===25&&Array.isArray(cs.source_modules)&&cs.source_modules.length===12&&eq(cs.source_modules,[...new Set(cs.contracts.map(c=>c.module))])&&new Set(cs.contracts.map(c=>c.qualified_name)).size===25);
  for(const[i,c]of cs.contracts.entries()){
    const text=input.texts[c.source.git_blob],cur=bm.get(c.module),owned=at(actual,c.current_owner_locator.path);
    check("contract."+i+".complete.slice",typeof text==="string"&&text.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    check("contract."+i+".header.prefix",c.full_declaration.startsWith(c.full_header));
    check("contract."+i+".header.identity",same(textPin(c.full_header),c.header_identity));
    check("contract."+i+".whole.identity",same(textPin(c.full_declaration),c.declaration_identity));
    check("contract."+i+".current.source",cur&&same(cur.source,c.source));
    check("contract."+i+".actual59.locator",same(c.current_owner_locator.document,input.roles["current.actual59"])&&owned?.module===c.module&&same(owned.source,c.source));
    check("contract."+i+".actual59.object",cur?.object&&same(owned?.object,cur.object)&&c.current_owner_locator.scope_unchanged===true);
    check("contract."+i+".public.visibility",c.visibility==="public");
  }
  const donor=doc("donor_contracts");
  check("contracts.donor.pin",same(a.prior_work_credit.donor_contracts,input.roles.donor_contracts));
  check("contracts.donor.indices",eq(a.prior_work_credit.donor_indices,cs.reused_contract_indices)&&cs.reused_contract_indices.length===20);
  for(const [i,j]of cs.reused_contract_indices.entries()){const c=cs.contracts[i],old=donor.contracts[j],loc=c.literal_contract_provenance;check("contract.donor."+i+".exact",same(loc.document,input.roles.donor_contracts)&&eq(loc.path,["contracts",j])&&c.full_header===old.full_header&&c.full_declaration===old.full_declaration&&same(c.source,old.source)&&c.source_start_utf16===old.source_start_utf16&&c.source_end_utf16===old.source_end_utf16);}
  check("supplier.count",sup.count===12&&sup.suppliers.length===12&&new Set(sup.suppliers.map(s=>s.module)).size===12);
  for(const[i,z]of sup.suppliers.entries()){
    const cur=bm.get(z.module),owned=at(actual,z.qualification.path);
    check("supplier."+i+".whole.text",z.complete_source_utf8===input.texts[z.source.git_blob]);
    check("supplier."+i+".whole.identity",same(textPin(z.complete_source_utf8),z.source));
    check("supplier."+i+".current.source.object",same(z.source,cur?.source)&&same(z.object,cur?.object));
    check("supplier."+i+".literal.imports",eq(imports(z.complete_source_utf8),z.source_imports)&&eq(z.source_imports,cur?.imports));
    check("supplier."+i+".qualification.locator",same(z.qualification.document,input.roles["current.actual59"])&&owned?.module===z.module);
    check("supplier."+i+".whole.original.scope",eq(z.original_qualified_record,owned));
    check("supplier."+i+".contract.indices",eq(z.contracts,cs.contracts.map((c,i)=>({c,i})).filter(v=>v.c.module===z.module).map(v=>({index:v.i,qualified_name:v.c.qualified_name}))));
  }
  check("closure.count",g.modules.length===37&&g.counts.qualified_prior_modules===36&&g.counts.pending_prior_modules===0&&g.counts.own_source_only_modules===1);
  check("closure.root",g.root===a.subject.module);
  check("closure.unique",bm.size===37&&new Set(g.topological_order).size===37&&eq([...g.topological_order].sort(),g.modules.map(m=>m.module).sort()));
  const order=new Map(g.topological_order.map((m,i)=>[m,i]));
  for(const[i,m]of g.modules.entries()){
    check("closure."+i+".whole.source",same(textPin(input.texts[m.source.git_blob]),m.source));
    check("closure."+i+".imports",eq(imports(input.texts[m.source.git_blob]),m.imports));
    check("closure."+i+".topological",m.imports.every(dep=>dep.startsWith("P196.")?bm.has(dep)&&order.get(dep)<order.get(m.module):["Std","Lean"].includes(dep)));
    if(m.module!==a.subject.module){
      const owned=at(actual,m.current_qualified_provider.path),rootrow=at(root,m.current_graph_locator.path);
      check("closure."+i+".qualified",m.status==="QUALIFIED_SAVED_PROVIDER"&&!!m.object);
      check("closure."+i+".actual59.locator",same(m.current_qualified_provider.document,input.roles["current.actual59"])&&owned?.module===m.module);
      check("closure."+i+".source.object.scope",same(owned?.source,m.source)&&same(owned?.object,m.object)&&eq(owned?.imports,m.imports)&&m.current_qualified_provider.original_scope_unchanged===true);
      check("closure."+i+".root77.locator",same(m.current_graph_locator.document,input.roles["current.root_current_graph"])&&rootrow?.module===m.module&&same(rootrow.source,m.source)&&same(rootrow.object,m.object));
    }else{
      check("closure.own.native.pending",m.object===null&&m.status==="SOURCE_ONLY_NATIVE_UNINVOKED"&&m.fixed37_selection==="EXCLUDED");
      check("closure.own.source.and.body.peer",same(m.source,input.roles.source)&&same(m.qualification.body_peer,input.roles.body_peer)&&same(m.qualification.source_packet,input.roles.source_packet));
    }
  }
  const reachable=new Set();function visit(n){if(reachable.has(n))return;reachable.add(n);for(const p of bm.get(n).imports)if(bm.has(p))visit(p);}visit(a.subject.module);
  check("closure.necessary.no.extra",reachable.size===37&&g.modules.every(m=>reachable.has(m.module)));
  const prior=g.modules.filter(m=>m.module!==a.subject.module);
  check("closure.qualified.object.bytes",prior.reduce((v,m)=>v+m.object.bytes,0)===28869680&&g.counts.qualified_object_bytes===28869680);
  check("closure.qualified.source.bytes",prior.reduce((v,m)=>v+m.source.bytes,0)===553678&&g.counts.qualified_source_bytes===553678);
  check("closure.no.pending.contact.parent",prior.every(m=>!!m.object)&&!g.modules.some(m=>m.module.includes("Contact")));
  check("closure.direct.imports",eq(g.direct_imports,imports(s)));
  for(const[i,m]of a.direct_imports.entries()){
    const row=at(actual,m.qualification.path);
    check("direct."+i+".qualified.source.object",row?.module===m.module&&same(row.source,m.source)&&same(row.object,m.object));
    check("direct."+i+".current.scope",same(m.qualification.document,input.roles["current.actual59"])&&m.qualification.original_scope_unchanged===true&&m.status==="EXISTING_QUALIFIED_PROVIDER_SCOPE_UNCHANGED");
  }
  for(const[k,ref]of Object.entries(a.current_authority))check("current.authority."+k,same(ref,input.roles["current."+k])&&same(g.current_authority[k],ref));
  check("current59.count",actual.providers.length===59&&actual.counts.providers===59&&actual.counts.object_bytes===38932776);
  check("current59.adoption",same(actual.adoption,input.roles["current.original36_adoption"]));
  check("current962.count",ctx.count===962&&ctx.excluded_source_ids.length===962&&new Set(ctx.excluded_source_ids).size===962);
  check("current962.own.not.consumed",!ctx.excluded_source_ids.includes(a.subject.source.git_blob));
  check("current36.original.scope",adoption.source_and_type_admissions.length===1&&adoption.rejected_sources.length===1&&adoption.uninvoked.length===17&&adoption.findings.length===0);
  for(const role of["source","driver"]){
    const v=inv[role];
    check("inverse."+role+".empty.before",v.before===""&&same(textPin(""),v.before_identity));
    check("inverse."+role+".whole.after",v.after===raw(role)&&same(v.after_identity,input.roles[role]));
  }
  check("inverse.source.packet",same(inv.source_owner_packet,input.roles.source_packet)&&Object.values(inv.execution).every(v=>v===0));
  check("scope.no.native",Object.values(a.execution).every(v=>v===0));
  check("scope.outside37",a.fixed37_selection==="EXCLUDED"&&p.fixed37_selection==="EXCLUDED");
  const index=doc("INDEX"),map=doc("MAP"),append=doc("APPEND"),leaves=[...map.files,...append.files];
  check("index.subject.and.API",eq(index.subject,a.subject)&&same(index.API,input.roles.API));
  check("index.counts",eq(index.counts,a.counts)&&same(index.prior_body_peer,input.roles.body_peer));
  check("delivery.20.unique.paths",leaves.length===20&&new Set(leaves.map(z=>z.path)).size===20);
  for(const[i,v]of leaves.entries())check("delivery."+i+".full.readback",same(textPin(input.texts[v.git_blob]),v)&&same(input.roles["delivery."+v.path],v));
  check("delivery.research.paths",leaves.every(v=>v.path.startsWith(map.root+"/")&&v.path.startsWith("research/checkpoints/")&&!v.path.split("/").includes("..")));
  return{schema:"P196_ORIGINAL_ORBIT_CLUSTER_FRONTIER_FINAL_CHECKS_V1",status:findings.length?"FINDINGS_RETAINED":"CURRENT_API_CLOSURE_DELIVERY_JOIN_PASS",subject:{...a.subject,API:input.roles.API},comparison_count:checks.length,retained_body_comparisons:33,retained_body_peer:input.roles.body_peer,findings,checks,counts:{declarations:8,private_declarations:4,public_types:4,definition_equality_examples:2,theorem_examples:2,ordered_audits:2,contracts:25,whole_suppliers:12,qualified_parents:36,pending_parents:0,own_uncompiled:1,author_placements:20},execution:{Lean:0,native:0,provider:0,driver:0,original_endpoint:0,binary_acquisition:0,ref_mutation:0}};
}
