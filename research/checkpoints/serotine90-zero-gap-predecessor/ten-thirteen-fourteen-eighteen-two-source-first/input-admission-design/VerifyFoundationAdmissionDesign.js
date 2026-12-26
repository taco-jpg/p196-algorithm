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
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}
function pyConstants(source){
  const ms=[...source.matchAll(/^([A-Z_0-9]+)\s*=\s*/gm)],out={};
  for(let i=0;i<ms.length;i++){
    const m=ms[i],raw=source.slice(m.index+m[0].length,ms[i+1]?.index??source.length).trim();
    out[m[1]]=JSON.parse(raw);
  }
  return out;
}
function splitHeader(header){
  const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);
  if(!lead)throw Error("Missing theorem");
  const names=[];let i=lead[0].length;
  while(i<header.length){
    while(/\s/.test(header[i]||""))i++;
    if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim()};
    if(header[i]!=="(")throw Error("Unexpected binder "+i);
    const start=++i;let depth=1;
    for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
    if(depth)throw Error("Unbalanced binder");
    const body=header.slice(start,i-1),colon=body.indexOf(":");
    if(colon<1)throw Error("Missing binder type");
    names.push(...body.slice(0,colon).trim().split(/\s+/));
  }
  throw Error("No theorem result");
}
function runPair(before,after,stages){
  let f=before;
  for(const s of stages){
    if(gitBlob(f)!==s.before_git_blob)throw Error("Stage before "+s.label);
    if(s.occurrences!==s.positions.length)throw Error("Stage count "+s.label);
    for(const p of [...s.positions].reverse()){
      if(f.slice(p,p+s.old_text.length)!==s.old_text)throw Error("Stage old "+s.label);
      f=f.slice(0,p)+s.new_text+f.slice(p+s.old_text.length);
    }
    if(gitBlob(f)!==s.after_git_blob)throw Error("Stage after "+s.label);
  }
  if(f!==after)throw Error("Full forward");
  let b=after;
  for(const s of [...stages].reverse()){
    if(gitBlob(b)!==s.after_git_blob)throw Error("Reverse before");
    const delta=s.new_text.length-s.old_text.length,positions=s.positions.map((p,i)=>p+i*delta);
    for(const p of [...positions].reverse()){
      if(b.slice(p,p+s.new_text.length)!==s.new_text)throw Error("Inverse new "+s.label);
      b=b.slice(0,p)+s.old_text+b.slice(p+s.new_text.length);
    }
    if(gitBlob(b)!==s.before_git_blob)throw Error("Reverse after");
  }
  if(b!==before)throw Error("Full inverse");
  return true;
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

function verifyFoundationInputDesign(input) {
 const checks=[];
 function check(name,ok,detail=null){checks.push({name,passed:!!ok,detail});if(!ok)throw Error(name);}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function pinned(record,pin){check("raw Git "+pin,gitBlob(record.text)===pin);return record.text;}
 function exactJSON(raw) {
  return JSON.parse(raw, function(k,v,context) {
   if(typeof v==="number" && !Number.isSafeInteger(v) && context && typeof context.source==="string")
    return {exact_decimal:context.source};
   return v;
  });
 }
 const d=JSON.parse(pinned(input.design,input.design.git_blob));
 const f=JSON.parse(pinned(input.foundationInput,"f7a5ac628372b294233bc88bef006e10987b83b9"));
 const c=JSON.parse(pinned(input.sourceContract,"8569c28c8629078503a2875a5abc30d1ba681bd7"));
 const s=JSON.parse(pinned(input.original239Spec,"e3a7e73d41d84b9044ed06af91cbd91bd7c4773d"));
 const a=JSON.parse(pinned(input.historicalAdmission,"b1d3c6e272dd43a96124bd18ceaaba5f8542bac1"));
 const report=JSON.parse(pinned(input.original239Report,"a30724860f17b056743485e02943c2986f4a894a"));
 const audits=exactJSON(pinned(input.original239Audits,"f39eb381bcf1eb797dac5371f6213021b762a499"));
 const collector=pinned(input.collector,"f70c88147036b3535f8593a3895de7a31bfd90e0");
 const keySource=pinned(input.supplier,"e38e1bf330db30f47b46a6f6842317c14c683bc6");
 const F="P196.Foundations.LychrelDigitSums";
 const byPath=Object.fromEntries(d.minimum_raw_members.map(x=>[x.capsule_path,x]));
 check("source-only status",d.status==="SOURCE_ONLY_UNBOUND_INPUT_DESIGN_NOT_RUNTIME_ADMISSION");
 check("exact immutable two source selection",eq(d.scope.fresh_source_blobs,c.selected.map(x=>x.source_git_blob)));
 check("exact target names",eq(d.scope.fresh_module_names,c.selected.map(x=>x.module)));
 check("exact target canonical paths",eq(d.scope.fresh_canonical_paths,c.selected.map(x=>x.canonical_path)));
 check("exact imported audit pins",eq(d.scope.full_imported_audit_blobs,c.selected.map(x=>x.audit_git_blob)));
 check("scope2/2/6/51",d.scope.fresh_modules===2&&d.scope.first_replays===2&&d.scope.full_endpoints===6&&d.scope.explicit_arguments===51);
 check("arity sum",eq(d.scope.arities,[8,8,8,8,10,9])&&d.scope.arities.reduce((n,x)=>n+x,0)===51);
 check("only Foundation retained",d.scope.retained_modules===1&&d.foundation.module===F&&c.actual_import_graph.old_dependency_count===1);
 check("three-node graph",c.actual_import_graph.nodes.length===3&&eq(c.actual_import_graph.nodes[0].direct_imports,["Std"]));
 check("no accepted build/replay",d.scope.accepted_input_compilations===0&&d.scope.accepted_input_replays===0);
 check("product scopes7/14/21",d.scope.retained_products===7&&d.scope.fresh_products===14&&d.scope.final_products===21);
 check("raw member exact15",d.minimum_raw_members.length===15&&Object.keys(byPath).length===15);
 check("only eight installed members",d.minimum_raw_members.filter(x=>x.install===true).length===8);
 check("raw/source/authority counts",d.member_counts.canonical_products===7&&d.member_counts.authority_receipts===5&&d.member_counts.source_toolchain_identity_files===2);
 check("derived manifest separately classified",d.member_counts.derived_export_manifest_files===1&&d.member_counts.total_capsule_files_if_manifest_present===16&&d.derived_export_manifest.acceptance_claimed===false);
 check("exact manifest member set",eq(d.derived_export_manifest.exact_raw_member_set,d.minimum_raw_members.map(x=>x.capsule_path)));
 check("Foundation source bytes",gitBlob(f.source_body)===f.source.computed_git_blob&&sha256Text(f.source_body)===f.source.sha256&&utf8(f.source_body).length===218799);
 check("source Std-only",eq(f.source_body.split("\n").filter(x=>/^import /.test(x)),["import Std"]));
 check("source canonical identity",eq(byPath["lean/P196/Foundations/LychrelDigitSums.lean"].expected,{bytes:218799,sha256:f.source.sha256,computed_git_blob:f.source.computed_git_blob}));
 check("source not overwritten",byPath["lean/P196/Foundations/LychrelDigitSums.lean"].install===false&&byPath["lean/P196/Foundations/LychrelDigitSums.lean"].current_checkout_source_must_already_match===true);
 const toolchain=f.toolchain+"\n";
 check("toolchain exact25",utf8(toolchain).length===25&&gitBlob(toolchain)==="7aca1d8a939cc24c413eddd793671cdce7070b74");
 check("toolchain member",eq(byPath["lean/lean-toolchain"].expected,{bytes:25,sha256:sha256Text(toolchain),computed_git_blob:gitBlob(toolchain)})&&byPath["lean/lean-toolchain"].install===false);
 check("original239 source/status",report.source_commit===s.source_commit&&report.base===s.base_commit&&report.status==="passed");
 check("original239 source hash Foundation",report.source_modules_sha256[F]===f.source.sha256);
 check("original239 exact compiler/toolchain",report.toolchain===f.toolchain&&report.compiler_version===f.compiler_version);
 check("original239 accepted map is eighteen only",Object.keys(report.phases.kernel_replay.accepted_module_keys).length===18&&!(F in report.phases.kernel_replay.accepted_module_keys));
 check("separate accepted key preserved",s.all_parent_keys[F]===f.module_key&&d.foundation.accepted_object_key===f.module_key&&f.module_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
 check("canonical existing key formula retained",keySource.includes('h = hashlib.sha256(toolchain.encode())')&&keySource.includes('h.update(olean)')&&keySource.includes('h.update(trace)')&&d.foundation.key_formula.includes('exact .olean bytes || exact .trace bytes'));
 check("ledger missing premise explicit",d.foundation.ledger_membership==="MUST_BE_ABSENT"&&byPath["lean/.lake/kernel-replay-ok.json"].foundation_entry_required_absent===true);
 check("genuine original239 ledger raw tuple",eq(byPath["lean/.lake/kernel-replay-ok.json"].expected,s.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"]));
 check("genuine ledger install as original bytes",byPath["lean/.lake/kernel-replay-ok.json"].install===true&&byPath["lean/.lake/kernel-replay-ok.json"].copy_original_bytes===true);
 check("unavailable ledger not reconstructed",d.unresolved.original239_ledger_raw_body_available_in_git===false&&d.unresolved.original239_ledger_raw_body_policy.includes("do not synthesize"));
 check("original239 binding tuple exact",eq(byPath["authority/original239-binding.json"].expected,s.raw_receipt_pins["artifact-bindings.json"]));
 check("original239 report tuple exact",eq(byPath["authority/original239-verification.json"].expected,s.raw_receipt_pins[f.canonical_report.member]));
 check("original239 audit tuple exact",eq(byPath["authority/original239-full-imported-audits.json"].expected,s.raw_receipt_pins[f.full_imported_audit.member]));
 check("historical imported status/source",audits.status==="ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"&&audits.source_commit===s.source_commit&&audits.full_example_count===29);
 check("historical ledger epoch exact",eq(audits.ledger_before,audits.ledger_after)&&eq(audits.ledger_before,{bytes:10148,sha256:s.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"].sha256}));
 let productTotal=0;
 for(const row of f.products) {
  const out=byPath[row.path],before=audits.all441_product_fingerprints_before[row.path],after=audits.all441_product_fingerprints_after[row.path];
  check("exact selected product "+row.path,out?.role==="unchanged_accepted_product"&&out.install===true&&out.expected.bytes===row.bytes&&out.expected.sha256===row.sha256&&out.expected.computed_git_blob===null);
  check("same product historical fingerprints "+row.path,eq(before,after)&&eq(before,exactJSON(row.original_before_fingerprint_raw_json))&&eq(after,exactJSON(row.original_after_fingerprint_raw_json))&&before.bytes===row.bytes&&before.size===row.bytes&&before.sha256===row.sha256);
  check("exact unsafe timestamp token "+row.path,typeof before.mtime_ns==="object"&&typeof before.ctime_ns==="object"&&/^[0-9]+$/.test(before.mtime_ns.exact_decimal)&&/^[0-9]+$/.test(before.ctime_ns.exact_decimal));
  check("nested-only product export with two binding maps "+row.path,out.current_top_level_copy_required===false&&out.only_nested_original239_bytes_admitted===true&&!Object.prototype.hasOwnProperty.call(out,"current_carrier_duplicate_member")&&!Object.prototype.hasOwnProperty.call(out,"require_current_binding_copy_equal"));
  productTotal+=row.bytes;
 }
 check("measured byte total",productTotal===14676363&&d.byte_counts.seven_products===productTotal);
 check("installed input byte total",d.byte_counts.products_and_genuine_ledger===productTotal+10148);
 check("source input byte total",d.byte_counts.source_plus_products_and_ledger===productTotal+10148+218799);
 check("known selected raw total",d.byte_counts.known_raw_member_bytes===d.minimum_raw_members.reduce((n,x)=>n+(x.expected.bytes??0),0)&&d.byte_counts.known_raw_member_bytes===27986004);
 check("total unread remains null",d.byte_counts.final_raw_total===null);
 const expectedOld208=s.nested_original235_prefix+a.future_carrier.original208_view;
 const expectedAuthority=expectedOld208+f.acceptance_authority.path;
 check("exact historical208 join",d.route.original239_to_original208===expectedOld208);
 check("exact historical92af join",d.route.original239_to_foundation_authority===expectedAuthority&&byPath["authority/foundation-original-verification.json"].original239_member===expectedAuthority);
 check("exact future239 collector prefix",collector.includes('prefix == "original/original247/"')&&collector.includes('"original239": prefix + CARRIER["original239_prefix"]')&&d.route.future_original239_root==="original/original247/original/original239/");
 check("frozen parent source mapping",d.minimum_raw_members.filter(x=>x.source_kind==="original239_retained_member").every(x=>x.carrier_member===d.route.future_original239_root+x.original239_member));
 check("no basename or suffix acceptance",d.route.basename_matching_permitted===false&&d.route.path_suffix_matching_permitted===false);
 check("old raw92af not fabricated",Object.values(byPath["authority/foundation-original-verification.json"].expected).every(x=>x===null)&&byPath["authority/foundation-original-verification.json"].pin_resolution.includes("NULL does not waive"));
 check("actual future binding unresolved",byPath["authority/carrier-binding.json"].carrier_member==="artifact-bindings.json"&&Object.values(byPath["authority/carrier-binding.json"].expected).every(x=>x===null));
 check("all future provider fields null",Object.values(d.unresolved.future_carrier).every(x=>x===null));
 check("future evidence view has no separate transport",Object.entries(d.unresolved.future_capsule).filter(([k])=>k!=="separate_transport_permitted").every(([,x])=>x===null)&&d.unresolved.future_capsule.separate_transport_permitted===false);
 check("all new native fields null",Object.values(d.unresolved.native2).every(x=>x===null));
 check("original239 acquisition remains spent",d.original239.acquisition_policy==="SPENT; never acquire original239 again");
 check("selected-object scope not full carrier claim",d.original239.whole_63_module_reauthentication_claimed===false&&d.original239.full_acceptance_raw_exported===false);
 check("no guessed resource increase",d.export_bounds.single_raw_member_bytes===33554432&&d.export_bounds.total_raw_member_bytes===67108864&&d.export_bounds.base64_raw_chunk_bytes===49152&&d.export_bounds.reject_excess_without_cap_increase===true);
 check("raw byte exports only",d.export_bounds.json_reserialization===false);
 check("all15 required predicate ids distinct",d.provenance_predicates.length===15&&new Set(d.provenance_predicates.map(x=>x.id)).size===15);
 check("repository base and controls unresolved",Object.entries(d.current_repository_prerequisites).filter(([k])=>k!=="rule").every(([,v])=>v===null));
 check("no execution operations",Object.values(d.operations).every(x=>x===0));
 check("selected native2 controller packet",d.implementation_packet==="research/checkpoints/serotine90-zero-gap-predecessor/ten-thirteen-fourteen-eighteen-native2");
 check("one retained parent intake",d.transport_selection.mode==="ONE_FUTURE_PARENT_INTAKE_WITH_IN_WORKFLOW_READ_ONLY_VIEW"&&d.transport_selection.whole_parent_authenticated_and_retained_once===true&&d.transport_selection.separate_capsule_downloads===0);
 check("no new parent success predicate",d.transport_selection.current_parent_terminal_status_required_to_be_success===false&&d.transport_selection.current_parent_native_acceptance_required===false);
 check("no new parent product predicate",d.transport_selection.current_parent_new_product_presence_required===false&&d.transport_selection.current_parent_new_replay_keys_imported===false);
 check("retained Foundation authenticity still mandatory",d.transport_selection.all_foundation_members_read_only_from_complete_nested_original239===true&&d.transport_selection.failure_affecting_foundation_authenticity_blocks_admission===true);
 check("actual failed-parent identity is not fabricated",d.transport_selection.actual_current_parent_identity===null&&d.transport_selection.actual_current_parent_observed_status===null);

 const pass=(base,current,keys)=>{
  if(F in base||F in current)return false;
  if(d.scope.fresh_module_names.some(n=>n in base))return false;
  if(!eq(Object.keys(keys).sort(),d.scope.fresh_module_names.slice().sort()))return false;
  return eq(Object.entries(current).sort(),Object.entries({...base,...keys}).sort());
 };
 const base={FixtureExistingModule:"1".repeat(64)},keys=Object.fromEntries(d.scope.fresh_module_names.map((n,i)=>[n,String(i+2).repeat(64)]));
 const current={...base,...keys};
 check("synthetic ledger fixture exact additions accepted",pass(base,current,keys));
 check("synthetic Foundation key insertion rejected",!pass(base,{...current,[F]:f.module_key},keys));
 check("synthetic baseline Foundation presence rejected",!pass({...base,[F]:f.module_key},current,keys));
 check("synthetic unrelated insertion rejected",!pass(base,{...current,Unrelated:"4".repeat(64)},keys));
 check("synthetic original key removal rejected",!pass(base,keys,keys));
 check("synthetic original key replacement rejected",!pass(base,{...current,FixtureExistingModule:"5".repeat(64)},keys));
 check("synthetic one FIRST key omitted rejected",!pass(base,{...base,[d.scope.fresh_module_names[0]]:keys[d.scope.fresh_module_names[0]]},keys));
 return {schema:"p196-native2-foundation-input-design-checks-v1",status:"PASS_SOURCE_DESIGN_ONLY_NOT_RUNTIME_ADMISSION",checks_passed:checks.length,checks,raw_product_bytes_acquired:0,original239_ledger_raw_read:false,raw92af_read:false,actual_future_carrier_bound:false,synthetic_ledger_fixture_only:true,operations:{provider:0,archive:0,native:0,ref:0}};
}
