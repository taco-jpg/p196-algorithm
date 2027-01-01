function reviewOriginalBoundedLow(input) {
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

  const checks=[], findings=[];
  const raw=r=>{const p=input.roles[r];if(!p)throw Error("Missing role "+r);const s=input.texts[p.git_blob];if(typeof s!=="string")throw Error("Missing UTF8 text "+r);return s;};
  const doc=r=>JSON.parse(raw(r)), eq=(a,b)=>canonical(a)===canonical(b);
  const pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  function check(id,ok,detail){const z={id,pass:!!ok};if(!ok&&detail!==undefined)z.detail=detail;checks.push(z);if(!ok)findings.push(z);}
  const samePin=(a,b)=>!!a&&!!b&&eq(pin(a),pin(b));
  const at=(o,p)=>p.reduce((v,k)=>v==null?undefined:v[k],o);
  const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const audit=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  function stripComments(s){let out="",i=0,depth=0,str=false;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(str){out+=s[i];if(s[i]==="\\"){out+=s[i+1]||"";i+=2;}else{if(s[i]==='"')str=false;i++;}}else if(s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else{if(s[i]==='"')str=true;out+=s[i++];}}return out;}
  const a=doc("API"), src=raw("source"), drv=raw("driver"), decl=a.own_declarations[0], typ=a.public_types[0];
  const g=doc("closure"), cs=doc("contracts"), ss=doc("suppliers"), qp=doc("parent_qualification");
  const parent=doc("parent_API"), pp=doc("parent_peer"), pg=doc("parent_closure");
  const actual=doc("current.actual59"), ctx=doc("current.current962"), adoption=doc("current.actual36_adoption");
  const root=doc("current.current_root77_graph"), owner=doc("current.current_root77_owner");
  const byModule=new Map(g.modules.map(m=>[m.module,m])), parentBy=new Map(pg.modules.map(m=>[m.module,m]));
  const map=doc("MAP"), append=doc("APPEND"), index=doc("INDEX");
  for(const [r,p]of Object.entries(input.roles))check("input.identity."+r,samePin(textPin(raw(r)),p));
  check("own.source.API",samePin(a.subject.source,input.roles.source));
  check("own.driver.API",samePin(a.subject.driver,input.roles.driver));
  check("own.whole.source",a.whole_source_utf8===src);
  check("own.whole.driver",a.complete_public_type_driver.whole_utf8===drv);
  check("own.one.declaration",a.own_declarations.length===1&&a.counts.complete_declarations===1&&a.counts.private_declarations===0);
  check("own.one.full.type",a.public_types.length===1&&a.counts.public_types===1);
  check("own.one.audit",a.ordered_audits.length===1&&a.counts.ordered_audits===1);
  check("own.complete.top.level",eq([...stripComments(src).matchAll(/^(?:private\s+)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]),[decl.name]));
  check("own.declaration.source",samePin(decl.source,a.subject.source));
  check("own.declaration.namespace",decl.namespace===a.subject.namespace&&decl.qualified_name===decl.namespace+"."+decl.name);
  check("own.declaration.kind",decl.kind==="theorem"&&decl.visibility==="public");
  check("own.declaration.extent",src.slice(decl.source_start_utf16,decl.source_end_utf16)===decl.full_declaration);
  check("own.declaration.partition",decl.full_declaration===decl.full_header+decl.body);
  check("own.declaration.header.hash",samePin(textPin(decl.full_header),decl.header_identity));
  check("own.declaration.whole.hash",samePin(textPin(decl.full_declaration),decl.declaration_identity));
  check("own.type.source",samePin(typ.source,input.roles.source));
  check("own.type.driver",samePin(typ.driver,input.roles.driver));
  check("own.type.header",typ.complete_source_header===decl.full_header);
  check("own.type.complete",typ.complete_source_type===decl.full_header.slice(("theorem "+decl.name).length).trim());
  check("own.type.extent",typ.source_start_utf16===decl.source_start_utf16&&typ.source_end_utf16===decl.source_end_utf16&&typ.source_declaration_index===0);
  check("own.type.locator",eq(typ.source_declaration_locator,{document:"FULL_API",path:["own_declarations",0]}));
  check("own.example.extent",drv.slice(typ.driver_example_start_utf16,typ.driver_example_end_utf16)===typ.complete_imported_example);
  check("own.example.hash",samePin(textPin(typ.complete_imported_example),typ.imported_example_identity));
  const expectedExample=decl.full_header.replace("theorem "+decl.name,"example")+" := by\n  exact "+decl.qualified_name+"\n    q L B threshold ha hLow";
  check("own.example.full.statement.and.arguments",typ.complete_imported_example===expectedExample);
  check("own.example.singleton",[...stripComments(drv).matchAll(/^example\b/gm)].length===1);
  check("own.driver.import",eq(imports(drv),[a.subject.module]));
  check("own.source.imports",eq(imports(src),a.direct_imports)&&eq(a.direct_imports,["P196.CarrySwitchOriginalLeastRankTail","P196.CarrySwitchOriginalPhysicalPeriodicity"]));
  check("own.source.audit",eq(audit(src).map(n=>n.includes(".")?n:a.subject.namespace+"."+n),a.ordered_audits));
  check("own.driver.audit",eq(audit(drv),a.ordered_audits));
  check("own.type.audit",typ.ordered_qualified_audit===a.ordered_audits[0]&&eq(a.public_type_order,a.ordered_audits));
  check("own.driver.examples.API",eq(a.complete_public_type_driver.examples,a.public_types));
  check("own.driver.audit.API",eq(a.complete_public_type_driver.ordered_audits,a.ordered_audits));
  const lexical=s=>s.slice(s.indexOf("\nopen PaperThreeRun"),s.indexOf("\n\n"+(s===src?"theorem ":"example\n")));
  check("own.lexical.open.and.options",lexical(src)===lexical(drv));
  for(const [r,s]of[["source",src],["driver",drv]])check("own.no.proof.escape."+r,!/\b(?:sorry|admit|axiom|unsafe|implemented_by)\b/.test(stripComments(s)));
  check("own.autoImplicit.false",src.includes("set_option autoImplicit false")&&drv.includes("set_option autoImplicit false"));
  for(const [r,ref]of[["declarations",a.declaration_document],["types",a.public_type_document],["contracts",a.direct_defining_contracts.document],["closure",a.complete_source_closure.document],["suppliers",a.whole_supplier_sources.document],["parent_qualification",a.current_parent_peer_qualification],["inverse",a.whole_addition_inverse]])check("API.document."+r,samePin(ref,input.roles[r]));
  const dd=doc("declarations"),td=doc("types");
  check("own.declaration.document",dd.count===1&&eq(dd.declarations,a.own_declarations)&&samePin(dd.source,input.roles.source));
  check("own.type.document",eq(td.public_types,a.public_types)&&samePin(td.source,input.roles.source)&&samePin(td.driver,input.roles.driver));
  check("own.type.document.audit.and.whole",eq(td.ordered_qualified_audits,a.ordered_audits)&&td.full_driver_utf8===drv);
  check("parent.API.source",samePin(parent.subject.source,input.roles.parent_source));
  check("parent.API.driver",samePin(parent.subject.driver,input.roles.parent_driver));
  check("parent.API.whole.source",parent.whole_source_utf8===raw("parent_source"));
  check("parent.closed.status",pp.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
  for(const k of["source","driver","API"])check("parent.closed.subject."+k,samePin(pp.subject[k],input.roles["parent_"+k]));
  const pbind=a.current_parent_bindings[0];
  check("parent.binding.module",pbind.module===parent.subject.module);
  for(const k of["source","driver","API"])check("parent.binding."+k,samePin(pbind[k],input.roles["parent_"+k]));
  check("parent.binding.peer",samePin(pbind.independent_review.document,input.roles.parent_peer)&&pbind.independent_review.status===pp.status);
  for(const k of["source","driver","API"])check("parent.binding.peer.locator."+k,samePin(at(pp,pbind.independent_review[k+"_path"]),input.roles["parent_"+k]));
  const parentHeader=parent.public_types[0].complete_source_header;
  const transformed=parentHeader.replace("theorem least_actual_rank_tail_or_strict_extension","theorem "+decl.name).replace("\n    (c : Candidate) (hc : ActualProfile q L threshold c)","");
  check("parent.full.header.remove.only.external.actual.witness",transformed===decl.full_header);
  check("parent.entire.conclusion.literal",parentHeader.slice(parentHeader.indexOf("    ∃ d : Candidate,"))===decl.full_header.slice(decl.full_header.indexOf("    ∃ d : Candidate,")));
  check("parent.native.pending",byModule.get(parent.subject.module).object===null&&pbind.native_status==="SOURCE_ONLY_NOT_COMPILED");
  const witnessBody=" := by\n  obtain ⟨n,points,hn,_,hFamily,_⟩ :=\n    N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity.original_periodic_profile_family\n      q L B threshold ha hLow\n  let i : Fin n := ⟨0,hn⟩\n  have hActual : ActualProfile q L threshold (points i) :=\n    ((hFamily (points i)).mp ⟨i,rfl⟩).1\n  exact N152CarrySeparation.CarrySwitchOriginalLeastRankTail.least_actual_rank_tail_or_strict_extension\n    q L B threshold ha hLow (points i) hActual";
  check("body.exact.nonempty.witness.parent.application",decl.body===witnessBody);
  const family=cs.contracts.find(c=>c.name==="original_periodic_profile_family"),greatest=cs.contracts.find(c=>c.name==="GreatestActual");
  check("body.family.full.input",family.full_header.includes("(ha : FoldedDecimal.Admissible L q)")&&family.full_header.includes("(transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :"));
  check("body.family.nonempty.and.membership",family.full_header.includes("∃ n, ∃ points : Fin n → Candidate,\n      0 < n ∧")&&family.full_header.includes("(∀ c, (∃ i, points i = c) ↔ GreatestActual q L threshold c)"));
  check("body.GreatestActual.first.projection",greatest.full_declaration==="def GreatestActual (q : Nat → Nat) (L threshold : Nat) (c : Candidate) : Prop :=\n  ActualProfile q L threshold c ∧\n    ∀ b, ActualProfile q L threshold b → rank b ≤ rank c");
  const physical=a.current_parent_bindings[1],savedPhysical=actual.providers[physical.current_saved_provider_index];
  const phyAdopt=at(doc("physical_original_adoption"),physical.qualification.path);
  check("physical.source.read",samePin(physical.source,input.roles.physical_source));
  check("physical.original.adoption.document",samePin(physical.qualification.document,input.roles.physical_original_adoption));
  for(const k of["module","source","object"])check("physical.original.adoption."+k,eq(phyAdopt[k],physical[k]));
  check("physical.original.admission.status",phyAdopt.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
  check("physical.original.type.scope",physical.public_type_count===6&&phyAdopt.public_types===6&&savedPhysical.original_public_types===6);
  check("physical.original.audit.scope",eq(phyAdopt.ordered_source_audits,physical.ordered_audits)&&eq(phyAdopt.ordered_type_audits,physical.ordered_audits)&&eq(savedPhysical.original_ordered_audits,physical.ordered_audits));
  for(const k of["module","source","object"])check("physical.current.saved."+k,eq(savedPhysical[k],physical[k]));
  check("physical.no.new.credit",physical.new_native_credit===0&&savedPhysical.new_full_public_type_credit===0);
  check("contracts.count",cs.contracts.length===45&&cs.count===45&&cs.source_modules===23&&a.direct_defining_contracts.count===45);
  check("contracts.unique",new Set(cs.contracts.map(c=>c.qualified_name)).size===45);
  const parentContracts=doc("parent_contracts").contracts, additional=doc("additional_contracts").contracts;
  const union=new Map([...parentContracts,...additional].map(c=>[c.qualified_name,c]));
  check("contracts.exact.parent.plus.additions",eq([...union.keys()].sort(),cs.contracts.map(c=>c.qualified_name).sort()));
  for(const [i,c]of cs.contracts.entries()){
    const s=input.texts[c.source.git_blob],cur=byModule.get(c.module),donor=union.get(c.qualified_name);
    check("contract."+i+".whole.source",typeof s==="string"&&samePin(textPin(s),c.source));
    check("contract."+i+".extent",s.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    check("contract."+i+".header",c.full_declaration.startsWith(c.full_header));
    check("contract."+i+".header.identity",samePin(textPin(c.full_header),c.header_identity));
    check("contract."+i+".declaration.identity",samePin(textPin(c.full_declaration),c.declaration_identity));
    check("contract."+i+".current.owner",cur&&samePin(cur.source,c.source));
    check("contract."+i+".owner.locator",samePin(c.current_owner_locator.document,input.roles.closure)&&at(g,c.current_owner_locator.path)?.module===c.module&&samePin(at(g,c.current_owner_locator.path)?.source,c.source));
    check("contract."+i+".literal.parent.or.addition",donor&&c.full_header===donor.full_header&&c.full_declaration===donor.full_declaration&&samePin(c.source,donor.source));
  }
  check("suppliers.count",ss.suppliers.length===23&&ss.count===23&&new Set(ss.suppliers.map(s=>s.module)).size===23);
  for(const [i,s]of ss.suppliers.entries()){
    const cur=byModule.get(s.module),names=cs.contracts.filter(c=>c.module===s.module).map(c=>c.qualified_name);
    check("supplier."+i+".whole.identity",samePin(textPin(input.texts[s.source.git_blob]),s.source));
    check("supplier."+i+".current.source",samePin(s.source,cur?.source));
    check("supplier."+i+".imports",eq(imports(input.texts[s.source.git_blob]),cur?.imports)&&eq(s.imports,cur?.imports)&&eq(s.project_imports_from_current_closure,cur?.imports));
    check("supplier."+i+".contract.names",eq(s.qualified_names,names));
    check("supplier."+i+".locator",samePin(s.current_owner_locator.document,input.roles.closure)&&at(g,s.current_owner_locator.path)?.module===s.module);
  }
  check("graph.counts",g.modules.length===83&&g.counts.modules===83&&g.counts.qualified_providers===59&&g.counts.pending_parent_sources===23&&g.counts.own_uncompiled===1);
  check("graph.unique",byModule.size===83&&new Set(g.topological_order).size===83);
  check("graph.topological.inventory",eq([...g.topological_order].sort(),g.modules.map(m=>m.module).sort()));
  const order=new Map(g.topological_order.map((m,i)=>[m,i]));
  for(const [i,m]of g.modules.entries()){
    check("graph."+i+".whole.source.identity",samePin(textPin(input.texts[m.source.git_blob]),m.source));
    check("graph."+i+".literal.imports",eq(imports(input.texts[m.source.git_blob]),m.imports));
    check("graph."+i+".predecessor.order",m.imports.every(dep=>dep.startsWith("P196.")?byModule.has(dep)&&order.get(dep)<order.get(m.module):g.standard_imports.includes(dep)));
  }
  const need=new Set();function visit(m){if(need.has(m))return;need.add(m);for(const dep of byModule.get(m).imports)if(byModule.has(dep))visit(dep);}visit(a.subject.module);
  check("graph.all.necessary.no.extra",need.size===83&&g.modules.every(m=>need.has(m.module)));
  const objects=g.modules.filter(m=>m.object),pending=g.modules.filter(m=>!m.object&&m.module!==a.subject.module);
  check("graph.object.partition",objects.length===59&&pending.length===23&&byModule.get(a.subject.module).object===null);
  check("graph.object.byte.total",objects.reduce((n,m)=>n+m.object.bytes,0)===38932776&&g.counts.necessary_object_bytes===38932776);
  for(const [i,p]of actual.providers.entries()){
    const m=byModule.get(p.module);
    check("provider."+i+".literal.source.object.imports",m&&samePin(m.source,p.source)&&samePin(m.object,p.object)&&eq(m.imports,p.imports));
    check("provider."+i+".scope.preserved",m?.status==="QUALIFIED_SAVED_PROVIDER");
  }
  check("provider.current59.count",actual.providers.length===59&&actual.counts.providers===59&&actual.counts.object_bytes===38932776);
  check("provider.current59.adoption",samePin(actual.adoption,input.roles["current.actual36_adoption"]));
  check("provider.current59.context",samePin(actual.current962,input.roles["current.current962"]));
  check("current.adoption.partition",adoption.source_and_type_admissions.length===1&&adoption.rejected_sources.length===1&&adoption.uninvoked.length===17&&adoption.consumed.length===2);
  check("current.adoption.verified",adoption.status==="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION"&&adoption.findings.length===0&&adoption.provider_count_after_admission===59);
  check("current.context962",ctx.count===962&&ctx.excluded_source_ids.length===962&&new Set(ctx.excluded_source_ids).size===962&&ctx.entered_guard36_count===2);
  check("current.context.adoption",samePin(ctx.guard36_adoption,input.roles["current.actual36_adoption"]));
  check("current.context.source.not.consumed",!ctx.excluded_source_ids.includes(a.subject.source.git_blob));
  check("current.context.pending.not.consumed",pending.every(m=>!ctx.excluded_source_ids.includes(m.source.git_blob)));
  check("current.root77.owner",samePin(owner.current_graph,input.roles["current.current_root77_graph"])&&owner.findings.length===0);
  check("current.root77.count",root.modules.length===77&&root.counts.qualified_providers===59&&root.counts.uninvoked_sources===18);
  for(const [i,m]of root.modules.entries()){
    const n=byModule.get(m.module);
    check("current.root77."+i+".source.object.imports",n&&samePin(m.source,n.source)&&eq(m.object,n.object)&&eq(m.imports,n.imports));
  }
  const added=g.modules.filter(m=>!root.modules.some(r=>r.module===m.module)).map(m=>m.module);
  check("current.root77.six.additions",eq(added,["P196.CarrySwitchOriginalActualFixedContacts","P196.CarrySwitchOriginalActualContactQuotients","P196.CarrySwitchOriginalActualContactApproach","P196.CarrySwitchOriginalActualContactDescent","P196.CarrySwitchOriginalLeastRankTail",a.subject.module]));
  for(const k of["actual36_adoption","current962","actual59","current_root77_graph","current_root77_owner"]){
    check("current.API.authority."+k,samePin(a.current_authority[k],input.roles["current."+k]));
    check("current.qualification.authority."+k,samePin(qp.current_authority[k],input.roles["current."+k]));
  }
  check("qualification.parent.API",samePin(qp.historical_parent_API,input.roles.parent_API)&&samePin(qp.historical_parent_closure,input.roles.parent_closure));
  check("qualification.parent.peer",samePin(qp.closed_parent_review.document,input.roles.parent_peer));
  const differences=pg.modules.filter(m=>{const n=byModule.get(m.module);return !n||!samePin(m.source,n.source)||!eq(m.object||null,n.object||null);});
  for(const module of ["P196.CarrySwitchOriginalActualCycleGrowth","P196.CarrySwitchOriginalActualTailAlternative"]){const old=parentBy.get(module),cur=byModule.get(module);check("qualification.absent.object."+module,!old.object&&cur.object===null&&samePin(old.source,cur.source));}
  check("qualification.complete.difference.inventory",eq(differences.map(m=>m.module),qp.source_identity_differences.map(m=>m.module))&&differences.length===9);
  for(const [i,z]of qp.source_identity_differences.entries()){
    const old=parentBy.get(z.module),cur=byModule.get(z.module);
    check("qualification."+i+".prior",samePin(z.prior_source,old?.source)&&eq(z.prior_object,old?.object));
    check("qualification."+i+".current",samePin(z.current_source,cur?.source)&&eq(z.current_object,cur?.object));
    check("qualification."+i+".authority",samePin(z.authority,input.roles[i===8?"current.actual_approach_peer":"current.current_root77_owner"]));
  }
  const approach=doc("current.actual_approach_peer");
  check("qualification.approach.closed",approach.status==="CLOSED_CURRENT_SOURCE_DRIVER_API_NATIVE_PENDING"&&approach.findings.length===0);
  check("qualification.approach.source.API",samePin(approach.subject.source,qp.current_actual_approach.source)&&samePin(approach.subject.API,qp.current_actual_approach.API));
  check("qualification.approach.delta",samePin(approach.whole_inverse,qp.current_actual_approach.proof_delta)&&samePin(qp.current_actual_approach.proof_delta,input.roles["current.actual_approach_delta"]));
  check("qualification.parent.byte.preservation",qp.parent_API_bytes_unchanged===true&&qp.unchanged_contract_source_owners===45);
  const inv=doc("inverse");
  check("addition.exact.two.files",inv.files.length===2&&inv.files.every(f=>f.before===null&&f.inverse==="REMOVE_ONLY_THIS_NEW_FILE_IF_ITS_IDENTITY_IS_EXACT"));
  for(const [i,f]of inv.files.entries())check("addition."+i+".whole.after",f.whole_after===raw(i===0?"source":"driver")&&samePin(f.after,textPin(f.whole_after)));
  check("addition.parent.literal",samePin(inv.parent_source_unchanged,input.roles.parent_source)&&inv.executed===false&&inv.public_output_literal===true);
  check("execution.no.native.actions",Object.values(a.execution).every(v=>v===0)&&a.current_authority.native_credit===0);
  check("scope.pending.outside37",a.status==="SOURCE_ONLY_NOT_COMPILED_OUTSIDE_FIXED_GUARD37"&&byModule.get(a.subject.module).native_credit===0);
  check("scope.strict.branch.retained",a.scope_limits.some(s=>s.includes("strict-extension contradiction"))&&decl.full_header.includes("¬ Extends u (iterate profileSuccessor j d).2"));
  check("delivery.index.subject",eq(index.subject,a.subject)&&samePin(index.API,input.roles.API)&&samePin(index.MAP,input.roles.MAP));
  check("delivery.index.counts",eq(index.counts,a.counts)&&index.native_credit===0&&index.guard37_scope_unchanged===true);
  check("delivery.append.map",samePin(append.base_map,input.roles.MAP));
  const leaves=[...map.files,...append.files];
  check("delivery.path.count.unique",leaves.length===17&&new Set(leaves.map(f=>f.path)).size===17);
  for(const [i,f]of leaves.entries())check("delivery."+i+".full.readback",samePin(textPin(input.texts[f.pin.git_blob]),f.pin)&&samePin(input.roles["delivery."+f.path],f.pin));
  check("delivery.research.paths",leaves.every(f=>f.path.startsWith(map.root+"/")&&f.path.startsWith("research/checkpoints/")&&!f.path.split("/").includes("..")));
  return {schema:"P196_ORIGINAL_BOUNDED_LOW_FRONTIER_CHECKS_V1",status:findings.length?"FINDINGS_RETAINED":"PASS_STATIC_SOURCE_DRIVER_API_CLOSURE_JOIN",comparison_count:checks.length,findings,checks,subject:{...a.subject,API:input.roles.API},counts:{declarations:1,public_types:1,ordered_audits:1,contracts:45,suppliers:23,closure_modules:83,qualified_providers:59,pending_parent_sources:23,own_uncompiled:1,author_placements:17},execution:{Lean:0,native:0,provider:0,imported_type_driver:0,original_endpoint:0,ref_mutation:0}};
}
