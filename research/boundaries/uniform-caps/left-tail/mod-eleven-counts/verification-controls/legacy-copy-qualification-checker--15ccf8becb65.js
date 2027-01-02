// Pure text/JSON checks of the exact reused legacy-two validator. No payload, endpoint or native action.
function checkImage449LegacyTwo(input,identityOf) {
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),rows=[];
 const ck=(label,test)=>{rows.push({label,passed:test===true});if(test!==true)throw Error(label);};
 const {providers:p,minimal_catalog:min,current11,authorities:a}=input;
 ck("minimal exact two",p.accepted_pairs.length===2&&eq(p.accepted_pairs,min.accepted_pairs));
 ck("copy count",p.count===3&&p.required_union===3&&p.unused_providers===0);
 ck("one factor only",p.compiled_proof_providers.length===1&&p.native_inline_providers.length===0&&p.donors.length===0);
 ck("four literal authority pins",eq(p.authorities,min.authorities));
 ck("literal original runtime",eq(p.runtime,min.runtime));
 const d={};for(const[n,e]of Object.entries(a)){ck("full authority "+n,eq(identityOf(e.full_text),p.authorities[n]));d[n]=JSON.parse(e.full_text);}
 ck("four authorities complete",Object.keys(d).length===4);
 const r=d.retiming628,reg=d.providers528,authority=d.foundation_original_authority,desc=d.foundation_carrier_descriptor;
 ck("retiming original status",r.status==="strict compile, same-object replay, imported type and axiom audit passed");
 ck("retiming original checkpoint",r.original_verified_checkpoint==="8ce9f686d30d0af455a120af59f16ee839d58f9a");
 ck("retiming Lean runtime",r.lean===p.runtime.lean&&r.checker_supplied_toolchain===p.runtime.toolchain);
 ck("retiming checker",r.checker_binary_sha256===p.runtime.checker_sha256);
 ck("original77 status",authority.status==="ACTUAL_COMPLETE_ORIGINAL37_PARTITION_ADOPTED"&&authority.providers.length===77);
 const available=new Set(),edges=[];
 for(const x of p.accepted_pairs){
  const m=x.module,original=reg[m],dep=r.dependencies[m];
  ck(m+" original source",eq(original.source,x.source)&&dep.source_sha256===x.source.sha256);
  ck(m+" original object",eq(original.object,x.object)&&dep.object_sha256===x.object.sha256);
  ck(m+" original imports",eq(original.imports,x.imports));
  ck(m+" unique copied module",!available.has(m));
  for(const imp of x.imports){if(imp.startsWith("P196.")){ck(m+" predecessor "+imp,available.has(imp));edges.push({module:m,dependency:imp});}else ck(m+" standard import",imp==="Std");}
  available.add(m);
  const matches=authority.providers.filter(z=>z.module===m);ck(m+" unique original77 row",matches.length===1);
  const z=matches[0],c=z.retained_carrier;
  ck(m+" restoration status",z.status==="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT");
  for(const field of ["source","object","imports"])ck(m+" exact restored "+field,eq(z[field],x[field])&&eq(c[field],x[field]));
  ck(m+" carrier module",c.module===m);
  ck(m+" zero restoration compiler counters",z.source_compiler_invocations===0&&z.provider_compiler_invocations===0);
  ck(m+" retained carrier route",c.route===x.transport.kind&&eq(c.payload,x.transport.payload));
  if(x.transport.kind==="RAW_GIT")ck(m+" raw object equality",eq(x.transport,{kind:"RAW_GIT",payload:x.object}));
  else ck(m+" unique bounded Foundation",x.transport.kind==="BOUNDED_ZLIB_GIT"&&m==="P196.Foundations.LychrelDigitSums");
 }
 const f=p.accepted_pairs[0],tr=f.transport;
 ck("descriptor pin",eq(tr.descriptor,p.authorities.foundation_carrier_descriptor));
 ck("bounded decompression limit",tr.maximum_decoded_bytes===f.object.bytes+1);
 ck("descriptor schema",desc.schema==="p196-exact-zlib-object-carrier-v1"&&desc.algorithm==="zlib");
 ck("descriptor exact object",eq(desc.object,f.object));
 ck("descriptor exact compressed payload",eq(desc.compressed,tr.payload));
 ck("descriptor verified bytes",desc.byte_verification==="ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED");
 ck("original77 descriptor binding",eq(authority.providers.find(z=>z.module===f.module).retained_carrier.carrier_descriptor,tr.descriptor));
 const factor=p.compiled_proof_providers[0];ck("factor exact inherited specification",eq(factor,current11.compiled_proof_providers[0]));
 ck("factor closed imports",factor.imports.every(m=>available.has(m)));edges.push(...factor.imports.map(m=>({module:factor.module,dependency:m})));available.add(factor.module);
 ck("exact project edges",eq(edges,p.project_edges));
 ck("exact topological order",eq([...available],p.topological_order));
 ck("copied byte sums",p.source_bytes===p.accepted_pairs.reduce((n,x)=>n+x.source.bytes,0)+factor.source.bytes&&p.object_bytes===p.accepted_pairs.reduce((n,x)=>n+x.object.bytes,0)+factor.object.bytes);
 const h=p.preserved_current11_qualification;
 ck("canonical first two records literal",eq(h.canonical_provider_records,current11.canonical_provider_records.slice(0,2)));
 ck("first two original receipts literal",eq(h.original_qualified_receipts,current11.original_first_eight_qualified_receipts.slice(0,2)));
 ck("historical canonical pin literal",eq(h.canonical_catalog,current11.authorities.current_provider_catalog));
 for(const e of h.original_qualified_receipts)ck("historical full receipt "+e.module,eq(identityOf(e.full_text),e.identity));
 return {schema:"B581_IMAGE449_MINIMAL_LEGACY_CHECKS_V1",status:"ALL_PASS",count:rows.length,checks:rows,native_processes:0,payload_acquisitions:0};
}