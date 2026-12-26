function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}



function verifyFollowonNineAssembly(I) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
 function ck(id,ok,evidence){checks.push({id,pass:!!ok,...(evidence===undefined?{}:{evidence})});}
 const identity=s=>({git_blob:gitBlob(s),bytes:utf8(s).length,sha256:sha256Text(s)});
 const same=(s,r)=>eq(identity(s),{git_blob:r.git_blob||r.computed_git_blob,bytes:r.bytes,sha256:r.sha256});
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 function hdr(s,name){const m=new RegExp("^theorem\\s+"+name+"\\b","m").exec(s);if(!m)throw Error("missing theorem "+name);const e=s.indexOf(":= by",m.index);if(e<0)throw Error("delimiter");return s.slice(m.index,e);}
 function formal(h){let i=h.indexOf("\n"),names=[];while(i>=0&&i<h.length){while(/\s/.test(h[i]||""))i++;if(h[i]!=="("&&h[i]!=="{")break;const o=h[i],c=o==="("?")":"}";let b=++i,d=1;for(;i<h.length;i++){if(h[i]===o)d++;if(h[i]===c&&!--d)break;}const t=h.slice(b,i),p=t.indexOf(":");if(p<0)throw Error("binder");names.push(...t.slice(0,p).trim().split(/\s+/));i++;}while(/\s/.test(h[i]||""))i++;if(h[i]!==":")throw Error("caller boundary");return{names,prefix:h.slice(h.indexOf("\n"),i+1),result:h.slice(i+1)};}
 const F=I.files,J=JSON.parse(I.complete_inverse_raw),Inv=JSON.parse(F["Inventory.json"]),Types=JSON.parse(F["FullPublicTypes.json"]),API=JSON.parse(F["PublicAPI.json"]),DAG=JSON.parse(F["SourceClosure.json"]),NS=JSON.parse(F["NamespaceDefinitions.json"]),Status=JSON.parse(F["SupplierStatus.json"]),Origins=JSON.parse(F["OriginalInterfaces.json"]),Overlay=JSON.parse(F["SupplierSelectionOverlay.json"]),Registry=JSON.parse(F["Registry.json"]);
 const old=JSON.parse(I.original_fixed22_author_index_raw),accepted=JSON.parse(I.original279_acceptance_peer_raw),report=JSON.parse(I.raw285_report),repair=JSON.parse(I.source_repair_peer_raw);
 const P="P196.Actual196NongrowthAdjacency.",project="serotine90_source35_correlated_zero_prefix_nine",dir="research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope";
 const expected=[
 ["ZeroGapSource35SuccessorZeroPrefix","6ce1f4f24b532198c08452c62a8664f44a19a1b3","b7e598a658f2b1095c31690fa3fec7be7738182a",[10,9]],
 ["ZeroGapActualSource35SuccessorZeroPrefix","0b3806d290e42b661de3668edf421c6704ef0d56","b59704b495bba9e52e56c55672d5a066d735368a",[13]],
 ["ZeroGapMirrorSevenNextCorrelatedProfile","10102deab9f004a6190d347ad555435690cf748c","ea34849e19fa5bd5a24e65cd376f41a3d47eb960",[24]],
 ["ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile","e9d4f613be377899f24cf0cb8601e6a83b0759f7","830022d4899a8833be6787e3ac1a4729ac2a3898",[13]],
 ["ZeroGapMirrorEightNextCorrelatedProfile","d3c10a3032ef6c3151a2f6227cf1d9a62dba0195","d8245a192fef62fd5c31058766fb118d42b3a52b",[24]],
 ["ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile","d55f8bacb8eb35ae9e2da5fe90e3431a17259c74","d63c1b16e4ab473e80262fee8c0a76fe5466fb1e",[13]],
 ["ZeroGapNongrowingZeroIntervalTransport","d5d4cc1663377a22aee4c07ff1a657e694c089bc","d84d2f053dda90448b9075e84f0207f3c908d061",[11]],
 ["ZeroGapActualSource35FollowingZeroPrefix","e5de27624368c473481a2e5418f554f9a138598d","0dc6b955339abad7902b3c48bc11226015d90ad2",[13]],
 ["ZeroGapActualSource35TwoFurtherZeroPrefixes","639d97fb46fb7359d7810f0d76f0133c521c16e0","7a51f2fa53bdacf62c955aa160bded4df13f71ec",[13]]
 ];
 const groups={
 zero_prefix:["36ce7b9568a56953696604b0fcca31e75e3a9ae7","e7dbeccb3c40b27559d56791d5d8715bb71db5fb"],
 mirror7:["ffa8d4472d1dace71b4e890c5e5dd66dee4ff834","3f2edcaf5c8da638d08c558963569322dbd6ac8a"],
 mirror8:["753c63bd49310badf7f7854a30acdf4db2c116fe","fede9a604593f83637e11457353c76335a49b0c7"],
 same_y:["03fba4d2e40927ee198414e68f1d1962446694ca","843c8d968eb85a5ab7b226eeb7a59337d25d12c9"],
 two_further:["64ad914adac8e12f122fd5eb0c223aad36df9f68","1680b9091517830f5a0e4e3f0c83fed4854689cf"]
 };
 ck("authority.fixed22_original_index",gitBlob(I.original_fixed22_author_index_raw)==="f24198ad9565e148c9fbc547089f721815c69455");
 ck("authority.original279_scoped_acceptance",gitBlob(I.original279_acceptance_peer_raw)==="1c35282286feac1da1c7ea3cbdfc0f50e5e6c32c"&&accepted.failed===0&&accepted.scope.new_FIRST_same_object_replays===5);
 ck("authority.saved285_raw_report",gitBlob(I.raw285_report)==="e0f4c7b44be2f2d25fcbdc1d4a33be8117fa5fe2");
 ck("authority.root_selected_repair_peer",gitBlob(I.source_repair_peer_raw)==="175d907e4d3f6806f2343069c99dc06e1dae8f65");
 ck("scope.exact_nine_order",eq(Inv.ordered_targets.map(t=>t.module),expected.map(e=>P+e[0])));
 ck("scope.no_fixed22_new_root_overlap",Inv.ordered_targets.every(t=>!old.selected_fresh_sources.some(o=>o.module===t.module)));
 ck("scope.nine_ten_143",Inv.counts.new_modules===9&&Inv.counts.full_endpoints===10&&Inv.counts.explicit_arguments===143);
 ck("scope.arity_vector",eq(Types.endpoints.map(e=>e.explicit_arguments),[10,9,13,24,13,24,13,11,13,13]));
 ck("scope.project39_edges57",DAG.nodes.length===39&&DAG.edges.length===57);
 ck("scope.only_Std_external",eq(DAG.external_imports,["Std"]));
 ck("scope.no_host_builder",!Object.keys(F).some(p=>/\.py$|\.ya?ml$|candidate-inputs/.test(p)));
 ck("scope.no_new_lean_mutation",eq(Inv.new_lean_changes,[])&&eq(Inv.fixed22_original_packet_changes,[]));
 ck("inverse.exact84_file_set",J.files.length===84&&Object.keys(F).length===84&&eq(J.files.map(r=>r.relative_path).sort(),Object.keys(F).sort()));
 ck("inverse.copy_creation_partition",J.files.filter(r=>r.kind==="byte_exact_donor_copy").length===74&&J.files.filter(r=>r.kind==="authored_metadata_creation").length===10);
 ck("inverse.paths_and_empty_baseline",J.directory===dir&&J.files.every(r=>r.destination===dir+"/"+r.relative_path&&J.source_pool[r.before_ref]===""));
 for(const [pin,body] of Object.entries(J.source_pool))ck("inverse.pool."+pin,gitBlob(body)===pin);
 for(const r of J.files){
  const before=J.source_pool[r.before_ref],after=J.source_pool[r.after_ref],s=r.stages[0],v=r.inverse[0];
  ck("inverse.forward."+r.relative_path,r.stages.length===1&&s.operation==="create_from_exact_pool"&&s.before_ref===r.before_ref&&s.after_ref===r.after_ref&&s.offset===0&&before===""&&after===F[r.relative_path]);
  ck("inverse.reverse."+r.relative_path,r.inverse.length===1&&v.operation==="remove_if_exact_pool"&&v.before_ref===r.after_ref&&v.after_ref===r.before_ref&&v.offset===0&&same(after,r.after_identity));
  if(r.kind==="byte_exact_donor_copy")ck("inverse.donor_identity."+r.relative_path,same(after,r.donor));
 }
 for(let ix=0;ix<expected.length;ix++){
  const e=expected[ix],t=Inv.ordered_targets[ix],s=F[t.source_copy],a=F[t.audit_copy];
  ck("target.source_pin."+e[0],gitBlob(s)===e[1]&&same(s,t.source));
  ck("target.audit_pin."+e[0],gitBlob(a)===e[2]&&same(a,t.audit));
  ck("target.canonical_path."+e[0],t.canonical_path==="lean/"+t.module.replace(/\./g,"/")+".lean");
  ck("target.namespace."+e[0],s.includes("\nnamespace "+t.module+"\n")&&s.trimEnd().endsWith("end "+t.module));
  ck("target.audit_import."+e[0],eq(imports(a).filter(x=>x.startsWith("P196.")),[t.module]));
  const names=[...s.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]),eps=Types.endpoints.filter(x=>x.module===t.module);
  ck("target.complete_public_endpoints."+e[0],eq(names.map(n=>t.module+"."+n),t.endpoints)&&eq(eps.map(x=>x.explicit_arguments),e[3]));
  ck("target.native_pending."+e[0],t.native_status==="SOURCE_ONLY_NATIVE_PENDING");
 }


 for(const e of Types.endpoints){
  const s=F[e.source_copy],a=F[e.audit_copy],h=hdr(s,e.local_name),b=formal(h),p=e.name;
  ck("endpoint.full_source_header."+p,h===e.full_source_header&&count(s,h+e.source_header_delimiter)===1);
  ck("endpoint.full_imported_header."+p,count(a,e.full_imported_header+e.imported_header_delimiter)===1&&e.source_header_delimiter===":= by"&&e.imported_header_delimiter===":= by");
  ck("endpoint.literal_statement_correspondence."+p,h.replace(/^theorem\s+\S+/,"example").trimEnd()===e.full_imported_header.trimEnd());
  ck("endpoint.all_explicit_callers."+p,eq(b.names,e.argument_names)&&b.names.length===e.explicit_arguments);
  ck("endpoint.complete_result_and_prefix."+p,b.prefix===e.full_caller_prefix&&b.result===e.full_result_type);
  const norm=a.replace(/\s+/g," "),apps=[e.local_name,e.name].map(n=>"exact "+n+" "+e.argument_names.join(" "));
  ck("endpoint.full_application."+p,apps.reduce((z,app)=>z+count(norm,app),0)===1);
  const prints=[...a.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),matched=prints.filter(n=>n===e.local_name||n===e.name).length;
  ck("endpoint.original_axiom_observation_commands."+p,count(s,"#print axioms "+e.local_name)===1&&(e.family==="mirror8"?prints.length===0:matched===1),{source_command:1,original_audit_command:matched});
  ck("endpoint.api_retains_literal_header."+p,API.full_public_headers[p]===h);
  ck("endpoint.full_copy_identities."+p,same(s,e.source)&&same(a,e.audit));
 }
 ck("endpoint.ordered_coverage",eq(Types.endpoints.map(e=>e.name),Inv.ordered_endpoints.map(e=>e.name))&&eq(API.full_endpoint_order,Types.endpoints.map(e=>e.name)));
 ck("endpoint.143_derived",Types.endpoints.reduce((n,e)=>n+formal(e.full_source_header).names.length,0)===143);
 const nodes=new Map(DAG.nodes.map(n=>[n.module,n])),pos=new Map(DAG.topological_order.map((m,i)=>[m,i])),newset=new Set(expected.map(e=>P+e[0]));
 const oldnew=new Map(old.selected_fresh_sources.map(n=>[n.module,n.git_blob]));
 const oldaccepted=new Map([...old.source_dependencies.accepted,...old.source_dependencies.conditional].map(n=>[n.module,n.source_git_blob]));
 const derivedEdges=[],external=new Set(),oldSelection="22264a3314a5dc9af5a1a1e6137de5bf03ea936d",newSelection="d109976d9f33b38c40453a4758911400c616c729";
 ck("dag.unique39_topology",nodes.size===39&&pos.size===39&&eq(DAG.topological_order,DAG.nodes.map(n=>n.module)));
 ck("dag.exact_nine_roots",eq(DAG.roots,expected.map(e=>P+e[0])));
 ck("dag.inventory_nodes_literal",eq(DAG.nodes,Inv.ordered_sources));
 for(const n of DAG.nodes){
  const s=F[n.relative_copy],im=imports(s),pi=im.filter(x=>x.startsWith("P196."));
  for(const x of im){if(x.startsWith("P196."))derivedEdges.push({from:n.module,to:x});else external.add(x);}
  ck("dag.source_identity."+n.module,same(s,n.source)&&n.canonical_path==="lean/"+n.module.replace(/\./g,"/")+".lean");
  ck("dag.literal_imports."+n.module,eq(im,n.imports)&&eq(pi,n.project_imports));
  ck("dag.all_dependencies_before_user."+n.module,pi.every(x=>nodes.has(x)&&pos.get(x)<pos.get(n.module))&&n.topological_ordinal===pos.get(n.module));
  let classified=false;
  if(newset.has(n.module))classified=n.role==="new_followon_target"&&n.status==="SOURCE_ONLY_NATIVE_PENDING"&&n.acceptance_authority===null;
  else if(oldnew.has(n.module))classified=n.role==="fixed22_prerequisite_pending"&&n.status.includes("PENDING")&&n.acceptance_authority===null&&oldnew.get(n.module)===(n.source.git_blob===newSelection?oldSelection:n.source.git_blob);
  else classified=n.role==="historically_accepted_prerequisite"&&n.status==="HISTORICAL_ACCEPTED_SOURCE_ONLY_AUTHORITY"&&oldaccepted.get(n.module)===n.source.git_blob&&n.acceptance_authority==="1c35282286feac1da1c7ea3cbdfc0f50e5e6c32c";
  ck("dag.historical_vs_pending_scope."+n.module,classified);
  const st=Status.sources.find(x=>x.module===n.module);
  ck("dag.status_without_object_admission."+n.module,!!st&&st.role===n.role&&st.status===n.status&&eq(st.source,n.source)&&st.selected_current_accepted_object===null);
 }
 ck("dag.exact_source_derived_edges",eq(derivedEdges,DAG.edges)&&eq([...external].sort(),["Std"]));
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const i of nodes.get(m).project_imports)visit(i);}DAG.roots.forEach(visit);
 ck("dag.no_extra_or_missing_node",seen.size===39&&DAG.nodes.every(n=>seen.has(n.module)));
 ck("dag.source_status_partition",DAG.nodes.filter(n=>n.role==="new_followon_target").length===9&&DAG.nodes.filter(n=>n.role==="historically_accepted_prerequisite").length===13&&DAG.nodes.filter(n=>n.role==="fixed22_prerequisite_pending").length===17);
 const defs=[...NS.public_definitions,...NS.private_internal_definitions],decls=[];
 for(const n of DAG.nodes.filter(n=>n.module!=="P196.Foundations.LychrelDigitSums")){
  for(const m of F[n.relative_copy].matchAll(/^(private )?def\s+(\S+)/gm))decls.push({module:n.module,local:m[2],visibility:m[1]?"private":"public"});
 }
 ck("support.complete_nonfoundation_definition_set",decls.length===13&&defs.length===13&&decls.every(x=>defs.some(d=>d.module===x.module&&d.local_name===x.local&&d.visibility===x.visibility)));
 ck("support.twelve_public_one_private",NS.public_definitions.length===12&&NS.private_internal_definitions.length===1);
 ck("support.two_new_definitions",defs.filter(d=>newset.has(d.module)).length===2);
 for(const d of defs){
  const n=nodes.get(d.module),s=F[n.relative_copy],key=d.module+"."+d.local_name;
  ck("support.full_literal_declaration."+key,count(s,d.declaration)===1&&d.source_blob===n.source.git_blob);
  ck("support.qualified_visibility."+key,d.visibility==="public"?d.name===key:d.publicly_callable_name===null&&d.source_qualified_label===key&&d.declaration.startsWith("private def "));
 }
 ck("support.original_foundation_full_body",NS.foundation.source_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&nodes.get(NS.foundation.module).source.git_blob===NS.foundation.source_blob);
 for(const m of NS.selected_modules)ck("namespace.selected."+m.module,m.namespace===m.module&&m.source_blob===nodes.get(m.module).source.git_blob&&eq(m.imports,nodes.get(m.module).imports));
 ck("namespace.selected_count",NS.selected_modules.length===9);
 for(const e of Types.endpoints)ck("support.public_endpoint_references."+e.name,e.support_definitions.every(n=>NS.public_definitions.some(d=>d.name===n)));
 for(const g of Origins.families){
  const base="origins/"+g.family+"/",ar=F[base+"AuthorIndex.json"],pr=F[base+"IndependentSourcePeer.json"],ap=F[base+"PublicAPI.json"],ty=F[base+"FullPublicTypes.json"],cl=F[base+"SourceClosure.json"],targets=Inv.ordered_targets.filter(t=>t.family===g.family);
  ck("origin.author_and_peer_exact."+g.family,gitBlob(ar)===groups[g.family][0]&&gitBlob(pr)===groups[g.family][1]&&g.author_index===groups[g.family][0]&&g.independent_source_peer===groups[g.family][1]);
  ck("origin.original_interface_copies."+g.family,gitBlob(ap)===g.original_api&&gitBlob(ty)===g.original_full_types&&gitBlob(cl)===g.original_closure);
  ck("origin.selected_source_and_audit_order."+g.family,eq(targets.map(t=>t.source.git_blob),g.selected_sources)&&eq(targets.map(t=>t.audit.git_blob),g.selected_audits));
  ck("origin.source_peer_correspondence."+g.family,g.selected_sources.every(p=>ar.includes(p)&&pr.includes(p))&&g.selected_audits.every(p=>ar.includes(p)&&pr.includes(p)));
  const eps=Types.endpoints.filter(e=>e.family===g.family);
  ck("origin.complete_original_headers."+g.family,g.original_headers.length===eps.length&&g.original_headers.every(h=>eps.some(e=>e.name===h.name&&e.full_source_header===h.assembled_exact_header&&h.original_header.trimEnd()===h.assembled_exact_header.trimEnd())));
  ck("origin.native_pending."+g.family,g.source_status==="SOURCE_ONLY_NATIVE_PENDING");
 }
 ck("origin.five_families",eq(Origins.families.map(g=>g.family),Object.keys(groups)));
 ck("origin.no_invented_author_checker",Origins.families.filter(g=>["zero_prefix","mirror8"].includes(g.family)).every(g=>g.author_checker===null));
 ck("origin.original_peer_selection",Inv.source_peer_indexes.every(g=>g.index===groups[g.family][1]&&eq(g.source_pins,Origins.families.find(x=>x.family===g.family).selected_sources)));


 function applyExact(s,st){if(s.slice(st.offset,st.offset+st.before.length)!==st.before||count(s,st.before)!==st.occurrences)throw Error("overlay target");return s.slice(0,st.offset)+st.after+s.slice(st.offset+st.before.length);}
 ck("repair.old_and_new_full_identity",same(Overlay.before_body,Overlay.before)&&same(Overlay.after_body,Overlay.after)&&Overlay.before.git_blob===oldSelection&&Overlay.after.git_blob===newSelection);
 ck("repair.one_identifier_forward",Overlay.forward_stages.length===1&&applyExact(Overlay.before_body,Overlay.forward_stages[0])===Overlay.after_body);
 ck("repair.one_identifier_inverse",Overlay.inverse_stages.length===1&&applyExact(Overlay.after_body,Overlay.inverse_stages[0])===Overlay.before_body);
 const os=Overlay.forward_stages[0];
 ck("repair.exact_reviewed_identifier_span",os.before==="NormalizationBridge.outer_large_overflow"&&os.after==="OverflowNormalizationNine.outer_large_overflow"&&os.offset===12028&&os.occurrences===1);
 ck("repair.original_history_body_retained",F["history/ZeroGapActualSource35NextGrowingOutput-before285.lean.txt"]===Overlay.before_body);
 ck("repair.current_dag_selects_only_repaired_dependency",F[nodes.get(Overlay.module).relative_copy]===Overlay.after_body&&nodes.get(Overlay.module).source.git_blob===newSelection&&!Inv.ordered_targets.some(t=>t.module===Overlay.module));
 const onames=[...Overlay.before_body.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]);
 ck("repair.full_public_header_unchanged",onames.length===1&&hdr(Overlay.before_body,onames[0])===hdr(Overlay.after_body,onames[0])&&formal(hdr(Overlay.after_body,onames[0])).names.length===13);
 ck("repair.imports_options_unchanged",eq(imports(Overlay.before_body),imports(Overlay.after_body))&&eq(Overlay.before_body.match(/^set_option.*$/gm),Overlay.after_body.match(/^set_option.*$/gm)));
 ck("repair.exact_accepted_helper_namespace",Overlay.after_body.includes("OverflowNormalizationNine.outer_large_overflow")&&F[nodes.get("P196.Foundations.LychrelDigitSums").relative_copy].includes("namespace OverflowNormalizationNine"));
 ck("repair.peer95_and_author157_scope",repair.source.git_blob===newSelection&&repair.historical_source===oldSelection&&repair.scope.independent_checks===95&&repair.scope.author_checks===157&&repair.scope.identifier_replacements===1&&repair.native===null);
 ck("repair.peer_identity_propagated",same(I.source_repair_peer_raw,Overlay.independent_repair_peer)&&same(I.source_repair_peer_raw,Inv.repair_peer)&&same(I.source_repair_peer_raw,Status.repair_source_peer));
 ck("repair.inverse_correspondence_exact",J.supplier_selection_correspondence.before_ref===oldSelection&&J.supplier_selection_correspondence.after_ref===newSelection&&eq(J.supplier_selection_correspondence.forward,Overlay.forward_stages)&&eq(J.supplier_selection_correspondence.inverse,Overlay.inverse_stages));
 ck("repair.only_one_separate_selection",Inv.dependency_selection_changes.length===1&&Inv.dependency_selection_changes[0].before===oldSelection&&Inv.dependency_selection_changes[0].after===newSelection&&eq(Overlay.selected_nine_source_changes,[]));
 ck("repair.no_relabelled_compilation",Overlay.repaired_source_native_status==="PENDING_NOT_EXECUTED"&&Overlay.historical_failed_source_only===oldSelection);
 ck("failure.actual285_source_binding",report.source_commit===Status.fixed22_attempt_status.source_commit&&report.base===Status.fixed22_attempt_status.base&&report.source_commit===Overlay.actual_failure_evidence.source_commit);
 ck("failure.exact_saved_report_identity",same(I.raw285_report,Status.fixed22_attempt_status.raw_report)&&same(I.raw285_report,Overlay.actual_failure_evidence.raw_report));
 ck("failure.build_rules_only",report.status==="failed"&&eq(Object.keys(report.phases).sort(),["build","rules"])&&report.phases.rules.status==="passed"&&report.phases.build.status==="failed"&&report.phases.build.returncode===1);
 ck("failure.observed_unknown_identifier",report.phases.build.diagnostic_tail.includes("unknown identifier 'NormalizationBridge.outer_large_overflow'")&&report.phases.build.diagnostic_tail.includes("ZeroGapActualSource35NextGrowingOutput.lean:247"));
 ck("failure.no_kernel_or_axiom_credit",Status.fixed22_attempt_status.kernel_replay_phase_present===false&&Status.fixed22_attempt_status.full_axiom_audit_phase_present===false&&Status.fixed22_attempt_status.status==="FAILED_BUILD_WITH_NO_NEW_ACCEPTANCE");
 ck("failure.old_report_does_not_authenticate_repair",report.source_modules_sha256[Overlay.module]===Overlay.before.sha256&&report.source_modules_sha256[Overlay.module]!==Overlay.after.sha256);
 const refs={full_types:"FullPublicTypes.json",api:"PublicAPI.json",registry:"Registry.json",closure:"SourceClosure.json",supplier_status:"SupplierStatus.json",original_interfaces:"OriginalInterfaces.json",namespace_definitions:"NamespaceDefinitions.json",supplier_selection_overlay:"SupplierSelectionOverlay.json"};
 for(const[k,path]of Object.entries(refs))ck("metadata.inventory_pin."+k,same(F[path],Inv[k]));
 for(const[k,path]of Object.entries({full_types:"FullPublicTypes.json",namespaces_and_support:"NamespaceDefinitions.json",source_closure:"SourceClosure.json",original_interfaces:"OriginalInterfaces.json",dependency_selection_overlay:"SupplierSelectionOverlay.json"}))ck("metadata.api_pin."+k,same(F[path],API[k]));
 ck("metadata.shared_counts",eq(Inv.counts,Types.counts)&&eq(Inv.counts,API.counts)&&eq(Inv.counts,DAG.counts));
 ck("metadata.shared_target_order",eq(API.modules,Inv.ordered_targets));
 ck("metadata.registry_exact_fragment",eq(Object.keys(Registry),[project])&&eq(Registry[project].modules,expected.map(e=>P+e[0]))&&eq(Registry[project].roots,expected.map(e=>P+e[0])));
 ck("metadata.registry_endpoints_and_owners",eq(Registry[project].endpoints,Types.endpoints.map(e=>e.name))&&eq(Registry[project].endpoint_modules,Object.fromEntries(Types.endpoints.map(e=>[e.name,e.module]))));
 for(const[name,m]of Object.entries({"Inventory.json":Inv,"FullPublicTypes.json":Types,"NamespaceDefinitions.json":NS,"SourceClosure.json":DAG,"SupplierStatus.json":Status,"OriginalInterfaces.json":Origins,"PublicAPI.json":API,"SupplierSelectionOverlay.json":Overlay})){
  ck("metadata.future_runtime_null."+name,Object.keys(m.runtime).length>=6&&Object.values(m.runtime).every(x=>x===null));
  ck("metadata.source_only_status."+name,m.status==="SOURCE_ONLY_NATIVE_PENDING");
 }
 ck("metadata.assembly_authorship_disclosed",I.authorship.assembler==="/root/zero_gap_review"&&I.authorship.new_lean_source_authorship===false&&eq(I.authorship.prior_dependency_source_authorship,["507eea9eaeac8ec55925169f6c1ba8dbc7b72d71","2a800f2dfb4351ba1818896e875a3693774a6ab4"]));
 ck("metadata.no_new_mathematical_peer_claim",Origins.authorship.new_lean_authorship===false&&Origins.authorship.claim.includes("Inventory/API/copy correspondence only")&&Origins.authorship.claim.includes("prior dependency sources"));
 ck("metadata.no_disallowed_operations",Object.keys(I.operations).length===9&&Object.values(I.operations).every(x=>x===false));
 ck("metadata.inactive_directory_only",Inv.directory===dir&&Inv.project===project&&Inv.source_only===true);
 ck("metadata.unconditional_same_y_selected",Inv.ordered_targets[7].source.git_blob==="e5de27624368c473481a2e5418f554f9a138598d"&&!Inv.ordered_targets.some(t=>t.source.git_blob.startsWith("95d32")));
 ck("metadata.notes_keep_status_and_scope",F["Notes.md"].includes("No mathematical proof or audit was edited.")&&F["Notes.md"].includes("source/API/closure assembly")&&F["Notes.md"].includes("No repaired-source compilation or acceptance is inferred."));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-followon-nine-assembly-author-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY",passed:checks.length-failed.length,failed:failed.length,counts:Inv.counts,assembly:{full_pairs:J.files.length,creation_stages:J.files.length,donor_copies:74,metadata_creations:10,supplier_selection_stages:1},qualifications:["Pure JavaScript source/copy/API/inverse/closure checks only.","All nine Lean sources and audits remain unchanged.","No Lean, kernel, Python, controller, provider, original, or ref action.","Historical source authorities do not admit objects; fixed22 native acceptance remains pending after failed285.","The separately selected d109 supplier is independently reviewed and unexecuted.","Prior dependency source authorship is disclosed; this is not an independent mathematical peer of those proofs."],checks};
}
