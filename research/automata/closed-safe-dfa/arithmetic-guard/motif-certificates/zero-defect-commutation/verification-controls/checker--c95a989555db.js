
function utf8(s){const out=[];for(const ch of s){let c=ch.codePointAt(0);if(c>=0xD800&&c<=0xDFFF)c=0xFFFD;if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function padded(a){const b=a.slice(),n=a.length;b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);return b;}
function hex(words){return words.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(a){const p=padded(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,q;if(i<20){f=(b&c)|(~b&d);q=0x5a827999;}else if(i<40){f=b^c^d;q=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);q=0x8f1bbcdc;}else{f=b^c^d;q=0xca62c1d6;}const t=(rol(a,5)+f+e+q+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}h[0]=(h[0]+a)|0;h[1]=(h[1]+b)|0;h[2]=(h[2]+c)|0;h[3]=(h[3]+d)|0;h[4]=(h[4]+e)|0;}return hex(h);}
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],p=padded(a),ro=(x,n)=>(x>>>n)|(x<<(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((ro(x,7)^ro(x,18)^(x>>>3))+w[i-16]+(ro(y,17)^ro(y,19)^(y>>>10))+w[i-7])|0;}let [a,b,c,d,e,f,g,z]=h;for(let i=0;i<64;i++){const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))|0;z=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}const q=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+q[i])|0;}return hex(h);}
function textPin(raw){const b=utf8(raw);return{git_blob:sha1(utf8("blob "+b.length+"\0").concat(b)),bytes:b.length,sha256:sha256(b)};}
function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object"){const o={};for(const k of Object.keys(v).sort())o[k]=canon(v[k]);return o;}return v;}
function equal(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}

function validate(I) {
  const checks=[];
  const check=(name,ok)=>checks.push({name,ok:!!ok});
  const eq=(name,a,b)=>check(name,equal(a,b));
  const D=I.documents, get=k=>JSON.parse(D[k].raw);
  for(const [k,d] of Object.entries(D)) eq("whole_document_"+k,textPin(d.raw),d.pin);
  const old=D.old_source.raw, src=D.source.raw, driver=D.driver.raw;
  const inv=get("inverse"), ds=get("declarations"), oldds=get("old_declarations");
  const types=get("types"), oldtypes=get("old_types"), cc=get("contracts");
  const oldcc=get("old_contracts"), sdk=get("standard"), oldsdk=get("old_standard");
  const cl=get("closure"), providers=get("authority").providers, current=get("current");
  const add=get("addition"), reuse=get("reuse"), packet=get("source_packet");
  const own=ds.module, changed="centralDefect_zero_iff_commutation";
  eq("inverse_whole_before",inv.whole_before_utf8,old);
  eq("inverse_whole_after",inv.whole_after_utf8,src);
  eq("inverse_before_pin",inv.before,D.old_source.pin);
  eq("inverse_after_pin",inv.after,D.source.pin);
  eq("single_exact_region",inv.ordered_edits.length,1);
  let f=old;
  for(const e of inv.ordered_edits) {
    eq("region_original_slice",f.slice(e.character_offset,e.character_offset+e.before.length),e.before);
    eq("region_utf8_offset",textPin(f.slice(0,e.character_offset)).bytes,e.utf8_offset);
    f=f.slice(0,e.character_offset)+e.after+f.slice(e.character_offset+e.before.length);
  }
  eq("whole_forward",f,src);
  let b=src;
  for(const e of [...inv.ordered_edits].reverse()) {
    eq("region_successor_slice",b.slice(e.character_offset,e.character_offset+e.after.length),e.after);
    b=b.slice(0,e.character_offset)+e.before+b.slice(e.character_offset+e.after.length);
  }
  eq("whole_reverse",b,old);
  eq("driver_literal",driver,D.old_driver.raw);
  eq("inverse_driver",inv.unchanged_driver,D.driver.pin);
  check("explicit_same_M",src.includes("have hv : coefficientValue (f.motif ++ M) =\n        coefficientValue (M ++ f.motif.reverse) :=\n      congrArg coefficientValue hs\n    rw [hdef, hv, Int.sub_self]"));
  check("measured_stdout",D.stdout.raw.includes("omega")&&D.stdout.raw.includes(":192:"));
  eq("all_declarations",ds.declarations.length,15);
  eq("public_declarations",ds.declarations.filter(d=>!d.private).length,3);
  for(let i=0;i<ds.declarations.length;i++) {
    const d=ds.declarations[i],o=oldds.declarations[i],label="decl_"+i;
    eq(label+"_name",d.name,o.name);eq(label+"_header_literal",d.full_header,o.full_header);
    eq(label+"_visibility",d.visibility,o.visibility);eq(label+"_owner",d.source,D.source.pin);
    eq(label+"_whole_extent",src.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
    eq(label+"_header_hash",textPin(d.full_header),d.header_identity);
    eq(label+"_body_hash",textPin(d.full_declaration),d.declaration_identity);
    eq(label+"_utf8_start",textPin(src.slice(0,d.source_start_utf16)).bytes,d.source_start_byte);
    eq(label+"_utf8_end",textPin(src.slice(0,d.source_end_utf16)).bytes,d.source_end_byte);
    if(d.name!==changed) eq(label+"_other_body_literal",d.full_declaration,o.full_declaration);
  }
  const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  eq("ordered_driver_audits",audits(driver),types.ordered_qualified_audits);
  eq("ordered_source_audits",audits(src),types.ordered_qualified_audits);
  eq("ordered_old_audits",types.ordered_qualified_audits,oldtypes.ordered_qualified_audits);
  eq("types_count",types.types.length,3);
  for(let i=0;i<types.types.length;i++) {
    const t=types.types[i],o=oldtypes.types[i],d=ds.declarations.find(x=>x.qualified_name===t.qualified_name),label="type_"+i;
    eq(label+"_type_literal",t.full_public_type,o.full_public_type);
    eq(label+"_example_literal",t.full_imported_example,o.full_imported_example);
    eq(label+"_header_literal",t.full_source_header,o.full_source_header);
    eq(label+"_source",t.source,D.source.pin);eq(label+"_driver",t.driver,D.driver.pin);
    eq(label+"_source_header",t.full_source_header,d.full_header);
    eq(label+"_source_extents",[t.source_start_utf16,t.source_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
    eq(label+"_example_extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_imported_example);
    eq(label+"_type_hash",textPin(t.full_public_type),t.type_identity);
    eq(label+"_example_hash",textPin(t.full_imported_example),t.example_identity);
  }
  eq("project_contract_count",cc.contracts.length,19);
  for(let i=0;i<cc.contracts.length;i++) {
    const c=cc.contracts[i],o=oldcc.contracts[i],w=cc.whole_suppliers.find(x=>x.module===c.module),label="project_"+i;
    eq(label+"_header_literal",c.full_header,o.full_header);eq(label+"_body_literal",c.full_declaration,o.full_declaration);
    eq(label+"_owner_literal",c.source,o.source);eq(label+"_extent",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
    eq(label+"_body_hash",textPin(c.full_declaration),c.declaration_identity);
    const q=c.current_qualification,row=providers[q.path[1]];
    eq(label+"_qualification_authority",q.authority,D.authority.pin);
    eq(label+"_qualified_row",q.complete_original_scope,row);
    eq(label+"_qualified_source",row.source,c.source);
  }
  eq("sdk_contract_count",sdk.contracts.length,37);
  eq("sdk_old_36_literal",sdk.contracts.slice(0,36),oldsdk.contracts);
  eq("sdk_whole_owners_literal",sdk.whole_sources,oldsdk.whole_sources);
  for(let i=0;i<sdk.contracts.length;i++) {
    const c=sdk.contracts[i],w=sdk.whole_sources.find(x=>x.module===c.module),label="sdk_"+i;
    eq(label+"_owner",c.source,w.source);
    eq(label+"_extent",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
    eq(label+"_header_hash",textPin(c.full_header),c.header_identity);
    eq(label+"_body_hash",textPin(c.full_declaration),c.declaration_identity);
  }
  eq("new_sdk_only",sdk.contracts[36].qualified_name,"Int.sub_self");
  eq("new_sdk_full",sdk.contracts[36].full_declaration,inv.standard_contract.full_declaration);
  eq("closure_counts",cl.counts,{project_modules:15,qualified_imported:14,pending_imported:0,own_uncompiled:1});
  eq("authority_count",providers.length,143);eq("current_count",current.count,1053);
  check("fresh_source_not_consumed_in_current",!current.excluded_source_ids.includes(D.source.pin.git_blob));
  for(const n of cl.nodes) {
    const label="node_"+n.index;
    eq(label+"_source_bytes",textPin(n.full_source_utf8),n.source);
    if(n.module===own) {eq(label+"_own_source",n.source,D.source.pin);eq(label+"_object",n.object,null);eq(label+"_status",n.status,"OWN_SOURCE_ONLY_UNCOMPILED");}
    else {
      const q=n.qualification,row=providers[q.path[1]];
      eq(label+"_authority",q.authority,D.authority.pin);eq(label+"_whole_original_scope",q.complete_original_scope,row);
      eq(label+"_module",n.module,row.module);eq(label+"_source",n.source,row.source);eq(label+"_object",n.object,row.object);
    }
  }
  eq("closure_old_graph",cl.edges,get("old_closure").edges);
  eq("closure_old_topology",cl.topological_order,get("old_closure").topological_order);
  eq("addition_source",add.after.source_utf8,src);eq("addition_driver",add.after.driver_utf8,driver);
  eq("addition_empty_before",add.before,{source_utf8:"",driver_utf8:""});
  eq("source_packet_source",packet.source_utf8,src);eq("source_packet_driver",packet.driver_utf8,driver);
  for(const r of reuse.literal_private_adapters) {
    eq("donor_"+r.name+"_literal",src.slice(r.consumer.start_utf16,r.consumer.end_utf16),r.donor.full_declaration);
    eq("donor_"+r.name+"_hash",textPin(r.donor.full_declaration),r.donor.declaration_identity);
    eq("donor_"+r.name+"_current_owner",r.consumer.source,D.source.pin);
  }
  const findings=checks.filter(x=>!x.ok);
  return {schema:"P196_ZERO_COMMUTATION_NATIVE17_REPAIR_STATIC_RESULT_V1",status:findings.length?"FINDINGS":"PASS",subject:{source:D.source.pin,driver:D.driver.pin},comparisons:checks.length,findings,checks,execution:{compiler_invocations:0,provider_replays:0,original_endpoint_requests:0}};
}
