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

export const buildMeasuredRepairAPI = function(name,prior,priorPin,oldSource,currentSource,driver,inversePin,stdoutPin,hash){
  const clean=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const d=JSON.parse(JSON.stringify(prior));
  const raw=currentSource.raw, old=oldSource.raw;
  const indent=name==="positive"?"    ":"      ";
  const before=indent+"simpa only [hReturn,iterate,Nat.add_zero] using hOnce";
  const after=indent+"rw [hReturn] at hOnce\n"+indent+"simpa only [iterate,Nat.add_zero] using hOnce";
  const at=old.indexOf(before);
  if(at<0||old.indexOf(before,at+1)!==-1||old.replace(before,after)!==raw)throw Error("Invalid exact source repair");
  d.schema="P196_MEASURED_ORIGINAL33_SUCCESSOR_FULL_API_V1";
  d.status="SOURCE_ONLY_UNCOMPILED_MEASURED_ORIGINAL33_REPAIR_CURRENT54_PRESERVED";
  d.subject.source=clean(currentSource.pin);
  d.whole_source_utf8=raw;
  d.prior_complete_API=clean(priorPin);
  d.own_declarations=prior.own_declarations.map(r=>{
    if(old.slice(r.source_start_utf16,r.source_end_utf16)!==r.full_declaration)throw Error("Old declaration extent "+r.name);
    const a=JSON.parse(JSON.stringify(r));
    a.full_declaration=r.full_declaration.includes(before)?r.full_declaration.replace(before,after):r.full_declaration;
    const start=raw.indexOf(a.full_declaration);
    if(start<0||raw.indexOf(a.full_declaration,start+1)!==-1)throw Error("Nonunique current declaration "+r.name);
    a.source=clean(currentSource.pin);a.source_start_utf16=start;a.source_end_utf16=start+a.full_declaration.length;
    a.source_header_start_utf16=start;a.source_header_end_utf16=start+a.full_header.length;
    a.declaration_identity=hash(a.full_declaration);
    return a;
  });
  d.public_types=prior.public_types.map(r=>{
    const a=JSON.parse(JSON.stringify(r)), decl=d.own_declarations[r.api_declaration_locator[1]];
    if(decl.qualified_name!==r.qualified_name)throw Error("Type locator "+r.name);
    a.source=clean(currentSource.pin);
    for(const key of ["source_start_utf16","source_end_utf16","source_header_start_utf16","source_header_end_utf16"])a[key]=decl[key];
    a.historical_original33_API=clean(priorPin);return a;
  });
  d.literal_private_adapter_copies=prior.literal_private_adapter_copies.map(r=>{
    const a=JSON.parse(JSON.stringify(r)),decl=d.own_declarations.find(x=>x.name===r.name);
    if(!decl||decl.full_declaration!==r.full_declaration)throw Error("Private adapter changed "+r.name);
    a.current_source=clean(currentSource.pin);
    if(Array.isArray(a.current_span)){a.current_span=[decl.source_start_utf16,decl.source_end_utf16];}
    else { const span=a.current_span; for(const key of Object.keys(span??{})){if(/start/.test(key))span[key]=decl.source_start_utf16;if(/end/.test(key))span[key]=decl.source_end_utf16;}}
    return a;
  });
  const own=d.complete_source_closure.modules.find(r=>r.module===d.subject.module);
  own.source=clean(currentSource.pin);own.object=null;
  own.status="MEASURED_ORIGINAL33_REPAIR_SOURCE_ONLY_UNCOMPILED";
  own.qualification_locator={document:clean(inversePin),path:["after_utf8"]};
  d.historical_independent_source_review=d.independent_source_review;
  d.independent_source_review={current_source:clean(currentSource.pin),current_driver:clean(driver.pin),current_body_peer:null,current_API_join:"PENDING_DISTINCT_ROOT_PEER",native_admission:false,prior_complete_API:clean(priorPin)};
  d.previous_measured_proof_delta=d.proof_delta;
  d.proof_delta={source_changed:true,sites:1,private_sites:0,public_body_sites:1,public_headers_changed:0,driver_bytes_changed:0,whole_inverse:clean(inversePin),complete_prior_source:clean(oldSource.pin),measured_original33_stdout:clean(stdoutPin),repair:"Keep the accepted zero/one normalization. After unfolding actualStock, explicitly rw [hReturn] at hOnce before simpa only [iterate,Nat.add_zero]. This replaces the returning full Candidate before simplifying the zero phase.",before_utf8:before,after_utf8:after};
  d.original33_measured_scope={run_id:53088104682,job_id:164393109065,source_status:"REJECTED",source_invocations:1,imported_type_audit_status:"UNINVOKED",new_admission:false,latest_boundary_status:"PENDING_ROOT_ADOPTION_AND_955_CONTEXT_ADDITIVE_JOIN",provider_pool_unchanged:true};
  d.historical_limits=d.limits;
  if(name==="positive")d.limits=d.limits.filter(s=>!s.startsWith("Current affine legacy"));
  d.limits=[...d.limits,"The current source has not been compiled. The previous source was rejected in original33; no source or imported-driver replay is performed during authoring.","Every imported source/object identity and qualification scope is retained from the exact current54 table. Original33 zero-admission custody and current955 nonreentry will be bound separately when Root seals them."];
  d.execution={source:0,driver:0,provider:0,compiler:0,original_endpoint:0,native:0,refs:0,static_text_only:true};
  d.static={status:"PENDING_CURRENT_EXACT_TEXT_CHECKS",scope:"Whole reversible one-site repair; all public headers, driver/examples, ordered audits, current owner extents and imported54 qualification scopes."};
  return d;
};
export const checkMeasuredRepairs = function(inputs,hash,canonical){
 const checks=[]; const add=(name,ok,detail)=>checks.push({name,pass:!!ok,...(!ok?{detail}: {})});
 const eq=(a,b)=>canonical(a)===canonical(b);
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const audits=raw=>[...raw.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
 for(const name of ["positive","tail"]){
   const x=inputs[name],p=x.prior,a=x.current,old=x.oldSource,raw=x.currentSource,driver=x.driver,inv=x.inverse;
   const pre=name+":";
   add(pre+"prior_source_hash",pinEq(hash(old),p.subject.source));
   add(pre+"current_source_hash",pinEq(hash(raw),a.subject.source));
   add(pre+"unchanged_driver_hash",pinEq(hash(driver),a.subject.driver)&&pinEq(a.subject.driver,p.subject.driver));
   add(pre+"prior_whole_source_literal",p.whole_source_utf8===old);
   add(pre+"current_whole_source_literal",a.whole_source_utf8===raw);
   add(pre+"complete_driver_literal",eq(a.complete_public_type_driver,p.complete_public_type_driver)&&a.complete_public_type_driver.whole_utf8===driver);
   add(pre+"one_inverse_region",inv.regions.length===1);
   let f=inv.before_utf8;for(const r of inv.regions){add(pre+"inverse_old_span",f.slice(r.start_utf16,r.end_utf16)===r.before_utf8);f=f.slice(0,r.start_utf16)+r.after_utf8+f.slice(r.end_utf16);}
   add(pre+"whole_forward_inverse",inv.before_utf8===old&&inv.after_utf8===raw&&f===raw);
   let b=inv.after_utf8;for(const r of [...inv.regions].reverse()){add(pre+"inverse_new_span",b.slice(r.start_utf16,r.start_utf16+r.after_utf8.length)===r.after_utf8);b=b.slice(0,r.start_utf16)+r.before_utf8+b.slice(r.start_utf16+r.after_utf8.length);}
   add(pre+"whole_reverse_inverse",b===old);
   add(pre+"explicit_return_rewrite_order",/unfold actualStock at hOnce\n\s+rw \[hReturn\] at hOnce\n\s+simpa only \[iterate,Nat\.add_zero\] using hOnce/.test(raw));
   add(pre+"old_failed_simplifier_removed",!raw.includes("simpa only [hReturn,iterate,Nat.add_zero] using hOnce"));
   add(pre+"arithmetic_normalization_retained",raw.includes("rw [Nat.mul_one,Nat.zero_add,Int.one_mul] at hOnce"));
   add(pre+"measured_stdout_exact_hash",pinEq(hash(x.stdout),a.proof_delta.measured_original33_stdout));
   add(pre+"measured_remaining_term",x.stdout.includes("iterate profileSuccessor p c")&&x.stdout.includes("type mismatch"));
   add(pre+"all_declaration_count",a.own_declarations.length===p.own_declarations.length);
   let changed=[];
   for(let i=0;i<a.own_declarations.length;i++){
     const d=a.own_declarations[i],o=p.own_declarations[i],label=pre+"decl:"+d.name+":";
     add(label+"full_current_slice",raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
     add(label+"whole_prior_slice",old.slice(o.source_start_utf16,o.source_end_utf16)===o.full_declaration);
     add(label+"header_literal",d.full_header===o.full_header&&raw.slice(d.source_header_start_utf16,d.source_header_end_utf16)===o.full_header);
     add(label+"header_identity",pinEq(hash(d.full_header),d.header_identity)&&pinEq(d.header_identity,o.header_identity));
     add(label+"declaration_identity",pinEq(hash(d.full_declaration),d.declaration_identity));
     add(label+"current_source_owner",pinEq(d.source,a.subject.source));
     add(label+"type_and_qualified_name_literal",d.full_type===o.full_type&&d.qualified_name===o.qualified_name);
     if(d.full_declaration!==o.full_declaration)changed.push(d.name);
   }
   add(pre+"exact_changed_declaration",eq(changed,[name==="positive"?"profile_cycle_has_positive_stock_shift":"supplied_period_restores_reserve"]));
   add(pre+"all_public_type_count",a.public_types.length===p.public_types.length);
   for(let i=0;i<a.public_types.length;i++){
     const t=a.public_types[i],o=p.public_types[i],d=a.own_declarations[t.api_declaration_locator[1]],label=pre+"type:"+t.name+":";
     add(label+"literal_type_header_example",t.full_type===o.full_type&&t.full_header===o.full_header&&t.full_imported_example===o.full_imported_example);
     add(label+"current_owner",pinEq(t.source,a.subject.source)&&pinEq(t.driver,a.subject.driver));
     add(label+"source_declaration_locator",d.qualified_name===t.qualified_name&&d.full_type===t.full_type);
     add(label+"full_current_source_extent",raw.slice(t.source_start_utf16,t.source_end_utf16)===d.full_declaration&&raw.slice(t.source_header_start_utf16,t.source_header_end_utf16)===t.full_header);
     add(label+"whole_imported_example_extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
     add(label+"example_identity",pinEq(hash(t.full_imported_example),t.example_identity));
   }
   add(pre+"public_order_literal",eq(a.public_type_order,p.public_type_order));
   add(pre+"ordered_audit_metadata_literal",eq(a.ordered_audits,p.ordered_audits));
   add(pre+"source_audit_order",eq(audits(raw),a.ordered_audits.map(r=>r.source_label)));
   add(pre+"driver_audit_order",eq(audits(driver),a.ordered_audits.map(r=>r.driver_label)));
   add(pre+"all_defining_contracts_literal",eq(a.direct_defining_contracts,p.direct_defining_contracts));
   const contract=a.direct_defining_contracts.contracts.find(r=>r.name==="actualStock");
   add(pre+"actualStock_whole_owner_slice",inputs.cycleSupplier.slice(contract.source_start_utf16,contract.source_end_utf16)===contract.full_declaration);
   add(pre+"actualStock_exact_current_owner",pinEq(hash(inputs.cycleSupplier),contract.source));
   add(pre+"actualStock_both_return_projections",contract.full_declaration.includes("(iterate profileSuccessor j c).1.1")&&contract.full_declaration.includes("(iterate profileSuccessor j c).2"));
   add(pre+"imports_literal",eq([...raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[...old.matchAll(/^import (.+)$/gm)].map(m=>m[1])));
   add(pre+"source_lexical_opens_options_literal",eq(raw.split("\n").filter(l=>/^(open|set_option|namespace|end) /.test(l)),old.split("\n").filter(l=>/^(open|set_option|namespace|end) /.test(l))));
   add(pre+"closure_order_count_literal",eq(a.complete_source_closure.topological_order,p.complete_source_closure.topological_order)&&a.complete_source_closure.modules.length===p.complete_source_closure.modules.length);
   const modules=new Map(a.complete_source_closure.modules.map(r=>[r.module,r]));
   for(let i=0;i<a.complete_source_closure.modules.length;i++){
     const r=a.complete_source_closure.modules[i],o=p.complete_source_closure.modules[i],label=pre+"closure:"+r.module+":";
     if(r.module===a.subject.module){
       add(label+"fresh_source_only",pinEq(r.source,a.subject.source)&&r.object===null);
       add(label+"whole_inverse_locator",pinEq(r.qualification_locator.document,a.proof_delta.whole_inverse)&&eq(r.qualification_locator.path,["after_utf8"]));
     } else {
       add(label+"prior_qualification_row_literal",eq(r,o));
       const q=inputs.qualified54.providers.find(z=>z.module===r.module);
       add(label+"actual54_source_object",!!q&&pinEq(r.source,q.source)&&pinEq(r.object,q.object)&&eq(r.imports,q.imports));
       add(label+"topological_imports",r.imports.every(m=>!m.startsWith("P196.")||modules.has(m)&&a.complete_source_closure.topological_order.indexOf(m)<a.complete_source_closure.topological_order.indexOf(r.module)));
     }
   }
   for(const c of a.literal_private_adapter_copies){
     const d=a.own_declarations.find(r=>r.name===c.name);const label=pre+"credited_adapter:"+c.name+":";
     add(label+"literal_credited_body",c.full_declaration===d.full_declaration);
     add(label+"current_owner_span",pinEq(c.current_source,a.subject.source)&&raw.slice(c.current_span[0],c.current_span[1])===c.full_declaration);
   }
   add(pre+"provider_authority_unchanged",eq(a.current_authority,p.current_authority)&&pinEq(a.current_authority.qualified54,inputs.qualified54Pin));
   add(pre+"fresh_subject_not_in_prior953",!JSON.stringify(inputs.prior953).includes(a.subject.source.git_blob));
   add(pre+"no_native_claim",a.execution.source===0&&a.execution.driver===0&&a.execution.compiler===0&&a.independent_source_review.native_admission===false);
 }
 return{schema:"P196_ORIGINAL33_MEASURED_REPAIR_AUTHOR_TEXT_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,execution:{source:0,driver:0,provider:0,compiler:0,native:0,original_endpoints:0,refs:0,pure_JS_text_checks:true}};
};
