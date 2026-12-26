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


function reviewNative2(input) {
  const checks=[];
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const sorted=(xs)=>[...xs].sort();
  function check(id,condition,evidence) {
    if(!condition) throw Error("FAIL "+id);
    checks.push({id,status:"PASS",evidence:evidence===undefined?null:evidence});
  }
  function includes(id,body,needles) {
    check(id,needles.every(n=>body.includes(n)),needles);
  }
  const files=Object.fromEntries(input.files.map(f=>[f.name,f]));
  check("input.schema",input.schema==="p196-native2-selected-foundation-independent-input-v1");
  check("input.unique_names",Object.keys(files).length===input.files.length,input.files.length);
  for(const f of input.files)
    check("blob."+f.name,utf8(f.body).length===f.bytes && gitBlob(f.body)===f.git_blob,
          {git_blob:f.git_blob,bytes:f.bytes});
  const get=n=>{if(!files[n])throw Error("Missing input "+n);return files[n].body;};
  const parse=n=>JSON.parse(get(n));
  const constantsBody=get("target_constants.py");
  const cm=/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/.exec(constantsBody);
  check("constants.literal_json",!!cm);
  const t=JSON.parse(cm[1]), spec=parse("foundation-parent-spec.json");
  const design=parse("FoundationAdmissionDesign.json"), registry=parse("Registry.json");
  const a=get("foundation_authority.py"), oldA=get("foundation_authority.previous.py");
  const c=get("native2_inputs.py"), f=get("fetch_foundation_parent.py");
  const core=get("restore_inputs.py"), collector=get("collect_evidence.py"), checker=get("check.py");
  const fn=(s,n)=>pyfn(s,n);
  const correction=parse("CounterCorrection.json");
  check("correction.two_files",equal(correction.pairs.map(p=>p.file),
         ["foundation_authority.py","fetch_foundation_parent.py"]));
  let stages=0,positions=0;
  const inverseRows=[];
  for(const pair of correction.pairs) {
    let forward=pair.before;
    for(const stage of pair.stages) {
      const found=[];
      for(let p=forward.indexOf(stage.before);p>=0;p=forward.indexOf(stage.before,p+stage.before.length))found.push(p);
      check("inverse.positions."+pair.file+"."+stages,equal(found,stage.positions),found);
      for(const p of [...stage.positions].reverse())
        forward=forward.slice(0,p)+stage.after+forward.slice(p+stage.before.length);
      stages++;positions+=found.length;
    }
    check("inverse.forward."+pair.file,forward===pair.after);
    let reverse=pair.after;
    for(const stage of [...pair.stages].reverse()) {
      const delta=stage.after.length-stage.before.length;
      const afterPositions=stage.positions.map((p,i)=>p+i*delta);
      for(const p of [...afterPositions].reverse()) {
        if(reverse.slice(p,p+stage.after.length)!==stage.after)throw Error("Inverse span "+pair.file);
        reverse=reverse.slice(0,p)+stage.before+reverse.slice(p+stage.after.length);
      }
    }
    check("inverse.reverse."+pair.file,reverse===pair.before);
    check("inverse.selected."+pair.file,pair.after===get(pair.file));
    inverseRows.push({file:pair.file,before:gitBlob(pair.before),after:gitBlob(pair.after),stages:pair.stages.length});
  }
  check("inverse.scope",stages===4&&positions===4,{stages,positions});
  check("inverse.authority_baseline",correction.pairs[0].before===oldA);
  check("inverse.fetch_only_pin",correction.pairs[1].before.replace(
    "062df01762d15d53fde70be676a3c7f68db58cec","488fbe8c5ed4a1831020ec8e09a28f41da65ce63")===f);
  const afns=[...a.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]);
  check("authority.eight_functions",afns.length===8,afns);
  for(const n of afns.filter(n=>!["_binding_file_records","validate_bindings"].includes(n)))
    check("authority.unchanged."+n,fn(a,n)===fn(oldA,n));
  const oldCollector=get("Original239Collector.py");
  const bm=/\nbinding = \{([\s\S]*?)\n\}\n/.exec(oldCollector);
  check("historical239.binding_definition_found",!!bm);
  check("historical239.no_copied_files_in_binding",!bm[1].includes('"copied_files"'));
  check("historical239.counter_only_stdout",oldCollector.includes('"copied_files": len(copied)'));
  check("historical239.old_bug_is_visible",fn(oldA,"_binding_file_records").includes('binding["copied_files"]'));
  check("historical239.repaired_inventory_has_explicit_count",
        fn(a,"_binding_file_records").includes("len(files) == expected_count")&&
        !fn(a,"_binding_file_records").includes("copied_files"));
  includes("bindings.counts_separate",fn(a,"validate_bindings"),[
    '_binding_file_records(outer, "Original251", p["expected_payloads"])',
    '_binding_file_records(original, "Original239", old["payload_files"])',
    'len(outer_files) == outer["copied_files"] == p["expected_payloads"]',
    'len(old_files) == old["payload_files"] == 22642'
  ]);
  check("bindings.no_synthetic_historical_counter",!a.includes('original["copied_files"]'));
  const counterCases=[
    {label:"original239_without_counter",oldSize:22642,newSize:22993,counter:22993,expected:true},
    {label:"old_missing_member",oldSize:22641,newSize:22993,counter:22993,expected:false},
    {label:"old_extra_member",oldSize:22643,newSize:22993,counter:22993,expected:false},
    {label:"new_missing_member",oldSize:22642,newSize:22992,counter:22993,expected:false},
    {label:"new_extra_member",oldSize:22642,newSize:22994,counter:22993,expected:false},
    {label:"new_wrong_counter",oldSize:22642,newSize:22993,counter:22642,expected:false},
    {label:"new_absent_counter",oldSize:22642,newSize:22993,counter:null,expected:false}
  ];
  for(const row of counterCases)
    check("modeled_count_predicate."+row.label,
          (row.oldSize===22642&&row.newSize===22993&&row.counter===22993)===row.expected,row);
  const p=spec.parent, old=spec.original239;
  const provider=parse("original251-provider.json"), summary=parse("original251-collector-summary.json");
  check("spec.design_pin",spec.input_design_git_blob===files["FoundationAdmissionDesign.json"].git_blob);
  check("spec.original239_pin",old.spec_git_blob===files["Original239Spec.json"].git_blob);
  check("spec.actual_saved_metadata_pins",
        p.provider_metadata_git_blob===files["original251-provider.json"].git_blob&&
        p.collector_summary_git_blob===files["original251-collector-summary.json"].git_blob&&
        p.failure_index_git_blob===files["Original251FailureIndex.json"].git_blob);
  const pr=provider.artifacts[0];
  check("spec.provider_identity",provider.total_count===1&&provider.artifacts.length===1&&
    pr.id===p.artifact.id&&pr.name===p.artifact.name&&pr.size_in_bytes===p.artifact.bytes&&
    pr.digest==="sha256:"+p.artifact.sha256&&pr.workflow_run.id===p.run_id&&
    pr.workflow_run.head_sha===p.source_commit);
  check("spec.actual_original251",p.artifact.id===17913087817&&p.artifact.bytes===1796851896&&
    p.artifact.sha256==="1516763ccb6a735ec27f83df431eb05d6fa88487bc603104e80f5d07f3caf3f1");
  check("spec.collector_identity",equal(summary.binding,p.binding)&&
    summary.copied_files===p.expected_payloads&&equal(summary.missing,p.expected_missing)&&
    equal(summary.custody_errors,[])&&summary.original247_complete===true&&summary.original239_complete===true);
  check("spec.exact_inventory",p.expected_payloads===22993&&p.expected_total_files===22994&&
    p.expected_missing.length===518&&new Set(p.expected_missing).size===518&&
    old.payload_files===22642&&old.total_files===22643);
  check("spec.parent_failure_neutral",p.status==="completed"&&p.conclusion==="failure"&&
    old.whole_63_module_reauthentication_claimed===false&&spec.current_native2.ready===false);
  check("spec.original239_nested_route",
    spec.original239_prefix==="original/original247/original/original239/"&&
    spec.original239_prefix===design.route.future_original239_root&&
    spec.original239_to_foundation_authority===design.route.original239_to_foundation_authority);
  const rows=spec.minimum_raw_members, designRows=design.minimum_raw_members;
  check("members.fifteen_unique",rows.length===15&&new Set(rows.map(r=>r.capsule_path)).size===15&&
    new Set(rows.map(r=>r.carrier_member)).size===15);
  check("members.exact_design_order",equal(rows.map(r=>r.capsule_path),designRows.map(r=>r.capsule_path)));
  for(let i=0;i<rows.length;i++) {
    const row=rows[i],d=designRows[i];
    const reference={...d,expected:row.capsule_path==="authority/carrier-binding.json"?p.binding:d.expected};
    check("members.design_literal."+i,equal(row,reference),{path:row.capsule_path});
  }
  check("members.nested_only",rows.filter(r=>r.capsule_path!=="authority/carrier-binding.json").every(
    r=>r.source_kind==="original239_retained_member"&&r.carrier_member===spec.original239_prefix+r.original239_member));
  check("members.install_exact8",equal(sorted(rows.filter(r=>r.install).map(r=>r.capsule_path)),
    sorted([...t.APPLICATION_RETAINED_PRODUCT_PATHS,t.LEDGER])));
  const reportRow=rows.find(r=>r.capsule_path==="authority/foundation-original-verification.json");
  check("members.92af_static_null_is_explicit",equal(reportRow.expected,{bytes:null,sha256:null,computed_git_blob:null})&&
    reportRow.original239_member===spec.original239_to_foundation_authority);
  includes("members.92af_dynamic_authentication",fn(a,"selected_expected_records"),[
    'old_pin = original["files"][row["original239_member"]]',
    'carrier_pin = outer["files"][row["carrier_member"]]',
    'require(old_pin == carrier_pin,','bound = old_pin','pair = _identity_pin(bound, name)'
  ]);
  includes("members.double_raw_binding_pin_before_parse",fn(a,"validate_bindings"),[
    '_check_known(outer_raw, p["binding"],','_check_known(original_raw, old["binding"],'
  ]);
  check("members.binding_pins_exact",
    p.binding.computed_git_blob==="700fd23dbb66b79c3c94d284cfc1149a6e591a7c"&&
    old.binding.computed_git_blob==="a517dc5fa3430eaad81ed8c5aec94ab7471e8de3");
  check("bounds.raw_limits",spec.bounds.single_raw_member_bytes===32*1024*1024&&
    spec.bounds.total_raw_member_bytes===64*1024*1024);
  includes("bounds.enforced",fn(a,"selected_expected_records"),[
    'pair["bytes"] <= MAX_RAW','sum(pin["bytes"] for pin in resolved.values()) <= MAX_TOTAL'
  ]);
  check("scope.exact_contract",equal(spec.scope,{
    retained_modules:1,retained_products:7,installed_files_including_ledger:8,fresh_modules:2,
    new_builds:2,first_replays:2,full_endpoints:6,explicit_arguments:51,final_products:21
  }));
  check("scope.constants2_6_51",t.APPLICATION_MODULES.length===2&&t.APPLICATION_AUDITS.length===6&&
    Object.values(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((s,x)=>s+x,0)===51&&
    equal(Object.values(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),[8,8,8,8,10,9]));
  check("scope.only_foundation",equal(t.APPLICATION_ACCEPTED_MODULES,[t.FOUNDATION])&&
    equal(t.APPLICATION_IMPORTED_MODULES,[t.FOUNDATION])&&t.APPLICATION_SOURCE_GRAPH.length===3&&
    equal(t.APPLICATION_ACCEPTED_KEYS,{[t.FOUNDATION]:t.FOUNDATION_KEY}));
  check("scope.registry",equal(Object.keys(registry),[t.APPLICATION_PROJECT])&&
    equal(registry[t.APPLICATION_PROJECT].modules,t.APPLICATION_MODULES)&&
    equal(registry[t.APPLICATION_PROJECT].roots,t.APPLICATION_MODULES)&&
    equal(registry[t.APPLICATION_PROJECT].endpoints,t.APPLICATION_AUDITS));
  check("scope.product_cardinalities",t.FOUNDATION_PRODUCTS.length===7&&
    t.APPLICATION_RETAINED_PRODUCT_PATHS.length===7&&t.APPLICATION_FRESH_PRODUCT_PATHS.length===14&&
    new Set([...t.APPLICATION_RETAINED_PRODUCT_PATHS,...t.APPLICATION_FRESH_PRODUCT_PATHS]).size===21);
  check("scope.retained_product_byte_total",t.FOUNDATION_PRODUCTS.reduce((s,x)=>s+x.bytes,0)===14676363);
  check("scope.foundation_source",t.FOUNDATION_SOURCE.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&
    t.FOUNDATION_KEY==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
  check("scope.genuine_ledger",t.FOUNDATION_KNOWN_ABSENT_FROM_PARENT_LEDGER===true&&
    t.ORIGINAL239_LEDGER.bytes===10148&&
    t.ORIGINAL239_LEDGER.computed_git_blob==="f96ff5093e88ba8a05c919b83bb1702bd4e8c43c");
  includes("primitive.regular_bytes",fn(c,"regular_bytes"),[
    'not stat.S_ISLNK(st.st_mode)','stat.S_ISDIR(st.st_mode)','os.O_RDONLY | os.O_NOFOLLOW',
    '_stable(opened) == _stable(before)','_stable(after) == _stable(before)',
    '_stable(path.lstat()) == _stable(before)','len(raw) == before.st_size'
  ]);
  includes("primitive.strict_json",fn(c,"parse_json"),[
    'key not in result','errors="strict"','object_pairs_hook=pairs, parse_constant=bad_constant'
  ]);
  includes("primitive.full_headers",fn(c,"validate_packet_sources"),[
    'raw_text.count(header + " := by") == 1','source.count(header + " := by") == 1'
  ]);
  includes("primitive.source_closure",fn(c,"validate_checkout_sources"),[
    'imports == row["imports"]','text_by_module[row["module"]].encode("utf-8") == regular_bytes',
    'Canonical registry differs from exact staged draft'
  ]);
  includes("authority.fresh_view_read",fn(a,"authenticate_foundation"),[
    'Path(view).absolute() == expected_view','not expected_view.is_symlink()','actual == wanted',
    'raw = c.regular_bytes(expected_view, name, resolved[name]["bytes"])'
  ]);
  includes("authority.source_toolchain_existing_equal",fn(a,"authenticate_foundation"),[
    'data[source_name] == c.regular_bytes(root, source_name)',
    'data["lean/lean-toolchain"] == c.regular_bytes(root, "lean/lean-toolchain")',
    'c.git_blob(data[source_name]) == t.FOUNDATION_SOURCE["git_blob"]'
  ]);
  includes("authority.same_object_formula",fn(a,"authenticate_foundation"),[
    'hashlib.sha256(t.TOOLCHAIN.encode("utf-8") + products[stem + ".olean"]',
    '+ products[stem + ".trace"]).hexdigest()','key == t.FOUNDATION_KEY'
  ]);
  includes("authority.original92af_complete",fn(a,"authenticate_foundation"),[
    '_complete_report(foundation_report, "Original92af")',
    'accepted["accepted_module_keys"].get(t.FOUNDATION) == key',
    'foundation_report["source_modules_sha256"].get(t.FOUNDATION)'
  ]);
  includes("authority.complete_report_contract",fn(a,"_complete_report"),[
    'report["schema"] == 1 and report["status"] == "passed" and report["errors"] == []',
    'report["compiler_version"] == t.COMPILER_VERSION',
    '("rules", "build", "kernel_replay", "axioms")',
    'replay["module_count"] == len(replay["accepted_module_keys"])',
    'replay["requested_replay_count"] + replay["accepted_unchanged_count"]'
  ]);
  includes("authority.ledger_absence_source",fn(a,"authenticate_foundation"),[
    't.FOUNDATION not in ledger','not set(t.APPLICATION_MODULES) & set(ledger)',
    'full["ledger_before"] == full["ledger_after"]',
    '"original239_whole63_readmission_claimed": False',
    '"current251_native_success_required": False','"synthetic_ledger_entries": 0'
  ]);
  check("authority.read_only",!/\b(?:subprocess|urllib|shutil)\b/.test(a)&&
    !/\.write_(?:bytes|text)\(/.test(a)&&!/\bos\.(?:link|rename|replace|remove)\(/.test(a));
  const report=parse("Original239Report.json");
  check("saved239.canonical_status",report.status==="passed"&&report.errors.length===0&&
    report.source_commit===old.source_commit&&report.base===old.base_commit&&
    report.toolchain===t.TOOLCHAIN&&report.compiler_version===t.COMPILER_VERSION);
  check("saved239.all_phases_passed",["rules","build","kernel_replay","axioms"].every(
    x=>report.phases[x].status==="passed"));
  const kr=report.phases.kernel_replay;
  check("saved239.eighteen_first_not_foundation",kr.module_count===18&&kr.requested_replay_count===18&&
    kr.accepted_unchanged_count===0&&Object.keys(kr.accepted_module_keys).length===18&&
    !(t.FOUNDATION in kr.accepted_module_keys));
  check("saved239.foundation_source_binding",report.source_modules_sha256[t.FOUNDATION]===t.FOUNDATION_SOURCE.sha256);
  let unsafeTokens=0;
  const full=JSON.parse(get("Original239FullImportedAudits.json"),(key,value,context)=>{
    if(typeof value==="number"&&context&&/^-?\d+$/.test(context.source)&&!Number.isSafeInteger(value)){
      unsafeTokens++;return {$exact_integer:context.source};
    } return value;
  });
  check("saved239.lossless_integer_tokens_used",unsafeTokens>0,unsafeTokens);
  check("saved239.full29_receipt",full.status==="ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"&&
    full.source_commit===old.source_commit&&full.full_example_count===29&&
    full.accepted_input_compilations===0&&full.kernel_replay_invocations===0);
  check("saved239.full441_inventory",Object.keys(full.all441_product_fingerprints_before).length===441&&
    Object.keys(full.all441_product_fingerprints_after).length===441);
  for(const pin of t.FOUNDATION_PRODUCTS) {
    const before=full.all441_product_fingerprints_before[pin.path],after=full.all441_product_fingerprints_after[pin.path];
    check("saved239.seven_exact_stat_pairs."+pin.path,equal(before,after)&&
      before.bytes===pin.bytes&&before.size===pin.bytes&&before.sha256===pin.sha256);
  }
  check("saved239.genuine_ledger_preserved",equal(full.ledger_before,full.ledger_after)&&
    full.ledger_before.bytes===t.ORIGINAL239_LEDGER.bytes&&
    full.ledger_before.sha256===t.ORIGINAL239_LEDGER.sha256);
  includes("fetch.fixed_single_endpoint",fn(f,"main"),[
    'len(sys.argv) == 1','receipt["archive_endpoint_request_count"] = 1',
    'receipt["current_parent_acquisitions"] = 1','response = _archive_response(token)'
  ]);
  includes("fetch.saved_provider_only",fn(f,"main"),[
    '"original251-provider.json"','"original251-collector-summary.json"',
    '"fresh_provider_metadata_request_count": 0'
  ]);
  includes("fetch.no_credential_redirect",fn(f,"_archive_response"),[
    'error.code != 302','parsed.scheme == "https"','parsed.username is None and parsed.password is None',
    'urllib.request.Request(location, headers={"User-Agent": "p196-native2-data-intake"})'
  ]);
  includes("fetch.full_archive_auth_before_selection",fn(f,"main"),[
    'total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"]',
    'partial.replace(archive)','selected = select_raw_members(archive, view, remaining)'
  ]);
  includes("fetch.archive_stable_full_read",fn(f,"archive_identity"),[
    'os.O_RDONLY | os.O_NOFOLLOW','total == expected["bytes"]',
    'c._stable(os.fstat(fd)) == c._stable(before)',
    'c._stable(path.lstat()) == c._stable(before)',
    'sha.hexdigest() == expected["sha256"]'
  ]);
  includes("fetch.zip_name_and_type_guards",fn(f,"select_raw_members"),[
    'info.orig_filename == info.filename','not info.flag_bits & 1','name not in seen',
    'stat.S_IFDIR if info.is_dir() else stat.S_IFREG','len(members) == parent["expected_total_files"]',
    'ZIP file/ancestor collision'
  ]);
  includes("fetch.complete_inventory_and_selected_bytes",fn(f,"select_raw_members"),[
    'set(members) == set(outer["files"]) | {"artifact-bindings.json"}',
    'members[name].file_size == pin["bytes"]',
    'resolved = a.selected_expected_records(outer, old)',
    'a._identity_pin(c.record(raw), name)','a._identity_pin(resolved[name], name)'
  ]);
  includes("fetch.no_whole_payload_claim",fn(f,"select_raw_members"),[
    '"all_unselected_payloads_inflated_or_rehashed": False','"complete_archive_retained": True',
    '"acceptance_claimed": False','"separate_capsule_acquisitions": 0'
  ]);
  includes("fetch.failure_retains_archive",fn(f,"main"),[
    '"FAILED_CLOSED_NO_ADMISSION"','receipt["failed_at"] = receipt["status"]'
  ]);
  check("fetch.never_deletes_original",!/\b(?:unlink|remove|rmtree)\(/.test(f));
  includes("core.exact_install_scope",fn(core,"install_exact"),[
    'name in set(APPLICATION_RETAINED_PRODUCT_PATHS) | {LEDGER}',
    'os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW',
    'regular_bytes(root, name) == raw'
  ]);
  const prep=fn(core,"prepare_restore_admit");
  check("core.live_authority_before_install",prep.indexOf("authority = a.authenticate_foundation(root, view)")<
    prep.indexOf('destinations = {name:')&&prep.indexOf('validate_acquisition(tmp, archive, authority)')<
    prep.indexOf('destinations = {name:'));
  includes("core.raw_ledger_installed_only",prep,[
    'install = {**authority["products"], LEDGER: authority["ledger_raw"]}',
    'regular_bytes(root, LEDGER) == authority["ledger_raw"]','len(install) == 8'
  ]);
  includes("core.fresh14_absent_before_and_after_restore",prep,['c.require_fresh_products_absent(root)']);
  check("core.two_fresh_absence_checks",(prep.match(/c\.require_fresh_products_absent\(root\)/g)||[]).length===2);
  includes("core.real_current_seven_epoch",prep,[
    'before = fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)',
    '"installed_dependency_fingerprints": before','"foundation_key_present_in_genuine_ledger": False'
  ]);
  includes("core.after_authentication_is_fresh",fn(core,"finish_after_and_check"),[
    'authority = a.authenticate_foundation(root, view)',
    'validate_intake(root, tmp, manifest_raw, manifest, authority)',
    'validate_current_canonical(root, tmp, manifest, authority)'
  ]);
  includes("core.after_old_stat_preservation",fn(core,"validate_intake"),[
    'fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)',
    'module_key(root, FOUNDATION) == FOUNDATION_KEY',
    'regular_bytes(root, name) == data','compare_protected(root, intake["protected_sources"])'
  ]);
  includes("core.genuine_ledger_plus_exact_two_keys",fn(core,"validate_current_canonical"),[
    'replay["module_count"] == replay["requested_replay_count"] == 2',
    'replay["accepted_module_keys"] == keys','ledger == {**parent["ledger"], **keys}',
    'FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger'
  ]);
  includes("core.complete_native2_acceptance",fn(core,"validate_current_canonical"),[
    'report["requested_build_modules"] == sorted(APPLICATION_MODULES)',
    'report["phases"]["axioms"]["endpoint_entries_checked"] == 6',
    'set(report["endpoint_audits"]) == {APPLICATION_PROJECT}',
    'audit["requested"] == APPLICATION_AUDITS','len(final) == 21'
  ]);
  includes("core.full_imported_preservation",fn(core,"validate_full_imported"),[
    '"ALL_SIX_FULL_IMPORTED_EXAMPLES_PASSED"','receipt["full_example_count"] == 6',
    'before == after == canonical["final_fingerprints"]',
    'receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"])',
    'cleanup["parent_reaped"] is True and cleanup["group_absent"] is True',
    'cleanup["output_pipe_complete"] is True'
  ]);
  includes("core.raw_authority_qualified_output",fn(core,"finish_after_and_check"),[
    '"foundation_key_present_in_current_ledger": False',
    '"synthetic_ledger_entries": 0','"complete_parent_archive_retention_required_in_artifact": True',
    'not a new63-module historical','does not require a successful251 fresh-native result'
  ]);
  includes("collector.whole_zip_first",fn(collector,"main"),[
    '("whole_original_archive", preserve_archive)',
    '("selected_raw_authorities", preserve_selected)',
    '("current_source_and_receipts", preserve_current)'
  ]);
  includes("collector.complete_partial_can_be_preserved",fn(collector,"preserve_archive"),[
    'complete = size == SPEC["parent"]["artifact"]["bytes"]',
    'sha.hexdigest() == SPEC["parent"]["artifact"]["sha256"]',
    'promote(target, name, identity, complete)',
    'ARCHIVE_COMPLETE = complete'
  ]);
  includes("collector.partial_is_not_acceptance",fn(collector,"main"),[
    '"native_acceptance_claimed_by_collector": False','"raw_json_reserialized": False',
    '"original251_complete_zip_retained": ARCHIVE_COMPLETE'
  ]);
  includes("collector.failure_receipts_retained",fn(collector,"preserve_current"),[
    '"-preparation.json"','"-check-failure.json"','"-verification.json"','"-full-imported-audits.json"'
  ]);
  check("checker.calls_exact_current_finish",checker.includes('manifest["restorer_source_git_blob"]')&&
    checker.includes("t.finish_after_and_check()"));
  return {schema:"p196-native2-foundation-independent-source-checks-v1",status:"PASS",
    check_count:checks.length,checks,inverse:inverseRows,modeled_negative_cases:counterCases.length-1,
    qualifications:[
      "Only pure-JavaScript saved-source and saved-record checks executed.",
      "Python, Lean, subprocesses, provider metadata endpoints, artifacts, binary products and live ledgers were not executed or acquired.",
      "Raw92af acceptance, both complete binding documents and genuine10148 ledger remain runtime predicates until the single authorized original251 acquisition.",
      "The scoped evidence does not yet review the pending current preflight/imported/workflow/manifest/author package."
    ]};
}


function reviewNative2Envelope(input) {
 const base=reviewNative2(input), checks=[];
 const files=Object.fromEntries(input.files.map(f=>[f.name,f]));
 const get=n=>{if(!files[n])throw Error("Missing envelope "+n);return files[n].body;};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?
   Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ck=(id,yes,evidence=null)=>{if(!yes)throw Error("FAIL envelope."+id);checks.push({id:"envelope."+id,status:"PASS",evidence});};
 const has=(id,s,xs)=>ck(id,xs.every(x=>s.includes(x)),xs);
 const core=get("restore_inputs.py"),pf=get("preflight.py"),runner=get("run_imported_audits.py");
 const workflow=get("workflow.yml"),m=JSON.parse(get("candidate-inputs.json"));
 const t=JSON.parse(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/.exec(get("target_constants.py"))[1]);
 const spec=JSON.parse(get("foundation-parent-spec.json"));
 const helpers=JSON.parse(/^HELPER_BLOBS = (\{[\s\S]*?^\})/m.exec(core)[1]);
 const owner=JSON.parse(/^CURRENT_OWNER = (\{[\s\S]*?^\s*"git_blob":[^\n]*\})/m.exec(core)[1]);
 const expected={
  schema:"p196-ten-thirteen-fourteen-eighteen-native2-application-v1",
  base_commit:null,restorer_source_git_blob:files["restore_inputs.py"].git_blob,
  packet:t.APPLICATION_PACKET,runtime:t.APPLICATION_RUNTIME,registry_key:t.APPLICATION_PROJECT,
  registry_path:"lean/registry.d/"+t.APPLICATION_PROJECT+".json",workflow_path:t.APPLICATION_WORKFLOW,
  targets:t.APPLICATION_SOURCE_INPUTS,endpoints:t.APPLICATION_AUDITS,
  imported_audit_inputs:t.APPLICATION_IMPORTED_AUDIT_INPUTS,
  audit_explicit_argument_counts:t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
  audit_public_types:t.APPLICATION_PUBLIC_TYPES,audit_result_types:t.APPLICATION_RESULT_TYPES,
  source_audit_declarations:t.APPLICATION_SOURCE_AUDITS,
  allowed_standard_imports:t.APPLICATION_STANDARD_IMPORTS,
  fresh_module_dependencies:t.APPLICATION_FRESH_DEPENDENCIES,source_graph:t.APPLICATION_SOURCE_GRAPH,
  full_support_literals:t.APPLICATION_SUPPORT_LITERALS,
  expected_new_modules:2,expected_new_builds:2,expected_first_replays:2,
  expected_full_endpoints:6,expected_explicit_arguments:51,
  expected_retained_modules:1,expected_retained_products:7,
  expected_installed_files_including_genuine_ledger:8,expected_fresh_products:14,expected_final_products:21,
  expected_imported_modules:1,retained_modules:t.APPLICATION_ACCEPTED_MODULES,
  retained_accepted_keys:t.APPLICATION_ACCEPTED_KEYS,
  required_foundation_source:t.FOUNDATION_SOURCE,required_foundation_products:t.FOUNDATION_PRODUCTS,
  current_foundation_owner:owner,original239_genuine_ledger:t.ORIGINAL239_LEDGER,
  original_parent_selection:spec,old_original_provider_acquisitions:0,current_parent_acquisitions:1,
  separate_capsule_acquisitions:0,complete_parent_archive_retention_required:true,
  helper_blobs:helpers,protected_control_sha256:t.CONTROL_PINS,protected_control_paths:t.CONTROLS,
  source_assembly_index:t.SOURCE_ASSEMBLY_INDEX,source_peer_index:t.SOURCE_PEER_INDEX,
  canonical_verifier:t.CANONICAL_VERIFIER,source_validator:t.SOURCE_VALIDATOR,
  resource_limits:t.RESOURCE_LIMITS,
  ledger_policy:"COPY_ORIGINAL239_RAW_BYTES;ADD_ONLY_TWO_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT",
  original_proof_reexecution_allowed:false,
  current_runtime_authority:{source_commit:null,run_id:null,job_id:null,receipt:null,keys:null,ready:false}
 };
 ck("manifest52_reconstructed",Object.keys(expected).length===52&&eq(m,expected),Object.keys(expected));
 for(const [name,pin]of Object.entries(helpers))ck("helper_pin."+name,files[name]?.git_blob===pin,pin);
 ck("helper_count11",Object.keys(helpers).length===11);
 ck("base_and_current_authority_null",m.base_commit===null&&eq(m.current_runtime_authority,{
  source_commit:null,run_id:null,job_id:null,receipt:null,keys:null,ready:false}));
 const wp=JSON.parse(/\n          pins = (\{[\s\S]*?\n          \})/.exec(workflow)[1]);
 ck("workflow_full13_pins",eq(wp,{...helpers,"restore_inputs.py":files["restore_inputs.py"].git_blob,
  "Registry.json":files["Registry.json"].git_blob})&&Object.keys(wp).length===13);
 has("workflow_helper_projection",workflow,[
  'manifest["helper_blobs"] == {name: pin for name, pin in pins.items()',
  'if name not in ("restore_inputs.py", "Registry.json")'
 ]);
 has("workflow_one_bound_parent",workflow,[
  'parent["artifact"]["id"] == 17913087817','parent["artifact"]["bytes"] == 1796851896',
  'parent["source_commit"] == "d31639c3a7551226a2eb13350a657cd2f7e7b230"',
  'parent["run_id"] == 51951266794 and parent["job_id"] == 160623489267',
  'manifest["old_original_provider_acquisitions"] == manifest["separate_capsule_acquisitions"] == 0',
  'manifest["current_parent_acquisitions"] == 1'
 ]);
 has("workflow_activation_only_and_attempt1",workflow,[
  "branches: [research/serotine90-zero-gap-predecessor-20261224]",
  "- .github/workflows/research-serotine90-ten-thirteen-fourteen-eighteen-native2.yml",
  'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"',
  "cancel-in-progress: false","runs-on: ubuntu-latest","timeout-minutes: 60"
 ]);
 has("workflow_exact_resources",workflow,[
  'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"',
  "ulimit -v 8388608","ulimit -t 1800","timeout 1800 python3 -B tools/verify.py",
  "ulimit -t 900","timeout 900 python3 -B",
  '"restore_wall_seconds": 300, "native_wall_seconds": 1800',
  '"audit_file_wall_seconds": 60'
 ]);
 const canonicalCmd=workflow.split("\n").filter(x=>x.includes("python3 -B tools/verify.py"));
 ck("workflow_canonical_once",canonicalCmd.length===1&&canonicalCmd[0].includes('--changed "$BASE_COMMIT"')&&
  !canonicalCmd[0].includes("--skip")&&!canonicalCmd[0].includes("--accepted"),canonicalCmd);
 ck("workflow_parent_fetch_once",workflow.split("\n").filter(x=>x.includes("timeout 300 python3 -B")&&
  x.endsWith("/fetch_foundation_parent.py")).length===1);
 ck("workflow_prepare_once",workflow.split("\n").filter(x=>
  x.endsWith("/restore_inputs.py prepare_restore_admit")).length===1);
 has("workflow_collector_always_and_retains_hidden",workflow,[
  "if: always()","include-hidden-files: true","compression-level: 0","if-no-files-found: error"
 ]);
 has("preflight_attempt_and_active_copy",pf,[
  'os.environ["GITHUB_RUN_ATTEMPT"] == "1"',
  't.regular_bytes(root, manifest["workflow_path"]) == t.regular_bytes(packet, "workflow.yml")'
 ]);
 has("preflight_exact_five_path_delta",pf,[
  'len(fresh_paths) == 3','len(exact_paths) == 5','changed == exact_paths',
  '[head, base]','old_manifest == comparison and old_manifest["base_commit"] is None',
  'base + ":" + path','== "A", path'
 ]);
 has("preflight_protected_sources",pf,[
  '"tools/verify.py", "tools/lean_source.py"',
  '"lean/lake-manifest.json", "lean/lean-toolchain", "lean/registry.json"',
  '".github/workflows/verify.yml", "AGENTS.md"',
  'subprocess.run(["git", "diff", "--exit-code", base, "HEAD", "--", *protected]'
 ]);
 has("preflight_all_headers_and_fresh_products",pf,[
  't.APPLICATION_PUBLIC_TYPES[endpoint] + " := by"',
  'source.count(header + " := by") == 1',
  'not (root / path).exists() and not (root / path).is_symlink()',
  'ast.parse(core_raw.decode("utf-8"), filename="restore_inputs.py")'
 ]);
 has("imported_exact2_6_51_and_limits",runner,[
  'len(inputs) == 2','len(t.APPLICATION_AUDITS) == 6 and sum(arguments) == 51',
  'limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60',
  'process.communicate(timeout=min(60, remaining))','audit_deadline = time.monotonic() + 900'
 ]);
 has("imported_no_product_object_command",runner,[
  'command = ["lake", "env", "lean", str(local)]',
  'start_new_session=True','stderr=subprocess.STDOUT','stdout=subprocess.PIPE'
 ]);
 ck("imported_no_build_replay_subcommand",!runner.includes('"build"')&&!runner.includes('"lean4checker"'));
 has("imported_group_cleanup",runner,[
  'os.killpg(pid, 0)','os.killpg(process.pid, signal.SIGTERM)',
  'os.killpg(process.pid, signal.SIGKILL)','process.communicate(timeout=5)',
  'cleanup["unexpected_residual_group"] = True',
  'assert not cleanup.get("unexpected_residual_group", False)'
 ]);
 has("imported_exact21_real_stat_and_ledger",runner,[
  'len(products) == len(set(products)) == 21',
  'before = {p: t.installed_file_fingerprint(root, p) for p in products}',
  'after = {p: t.installed_file_fingerprint(root, p) for p in products}',
  'after == before and ledger_after == ledger_before',
  'receipt["status"] = "ALL_SIX_FULL_IMPORTED_EXAMPLES_PASSED"'
 ]);
 has("imported_partial_failure_receipt",runner,[
  'save_receipt()','receipt["results"].append(result)',
  'receipt["status"] = "FAILED_CLOSED"','receipt["failure_snapshot_error"]'
 ]);
 const used=[...new Set([...pf.matchAll(/\bt\.([A-Za-z_]\w*)/g),...runner.matchAll(/\bt\.([A-Za-z_]\w*)/g)].map(x=>x[1]))].sort();
 const available=new Set([...Object.keys(t),...core.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>typeof x==="string"?x:x[1]));
 for(const name of ["require","git_blob","record","parse_json","source_path","build_paths"])available.add(name);
 ck("frontends_all_core_names_resolve",used.every(x=>available.has(x)),used);
 const sparse=/sparse-checkout: \|\n([\s\S]*?)\n      - name:/.exec(workflow)[1].split("\n").map(s=>s.trim()).filter(Boolean);
 ck("seven_sparse_patterns_exact",eq(sparse,[
  "/AGENTS.md","**/AGENTS.md","/lean/","/tools/", "/.github/workflows/verify.yml",
  "/.github/workflows/research-serotine90-ten-thirteen-fourteen-eighteen-native2.yml",
  "/research/checkpoints/serotine90-zero-gap-predecessor/ten-thirteen-fourteen-eighteen-native2/"
 ]),sparse);
 const required=new Set([
  ...Object.keys(helpers).map(x=>t.APPLICATION_PACKET+"/"+x),
  t.APPLICATION_PACKET+"/restore_inputs.py",t.APPLICATION_PACKET+"/Registry.json",
  t.APPLICATION_PACKET+"/workflow.yml",t.APPLICATION_PACKET+"/candidate-inputs.json",
  ...t.APPLICATION_SOURCE_INPUTS.flatMap(r=>[r.path,r.canonical_path]),
  ...t.APPLICATION_IMPORTED_AUDIT_INPUTS.map(r=>r.path),
  ...t.APPLICATION_SOURCE_GRAPH.map(r=>r.path),
  ...t.CONTROLS,...Object.keys(t.CONTROL_PINS),
  "lean/registry.json","lean/registry.d/"+t.APPLICATION_PROJECT+".json",
  ".github/workflows/verify.yml",t.APPLICATION_WORKFLOW,"AGENTS.md"
 ]);
 const covered=p=>sparse.some(x=>x==="**/AGENTS.md"?p==="AGENTS.md"||p.endsWith("/AGENTS.md"):
  x.endsWith("/")?p.startsWith(x.slice(1)):p===x.slice(1));
 ck("every_explicit_current_read_covered",Array.from(required).every(covered),Array.from(required).sort());
 const ancestors=new Set(["AGENTS.md"]);
 for(const path of required){let parts=path.split("/").slice(0,-1);while(parts.length){ancestors.add(parts.join("/")+"/AGENTS.md");parts.pop();}}
 ck("optional_ancestor_instructions_covered",Array.from(ancestors).every(covered),Array.from(ancestors).sort());
 const activation=[
  ...t.APPLICATION_SOURCE_INPUTS.map(r=>({path:r.canonical_path,git_blob:r.git_blob})),
  {path:m.registry_path,git_blob:files["Registry.json"].git_blob},
  {path:t.APPLICATION_PACKET+"/candidate-inputs.json",git_blob:null,source_null_manifest:files["candidate-inputs.json"].git_blob},
  {path:t.APPLICATION_WORKFLOW,git_blob:files["workflow.yml"].git_blob}
 ];
 ck("activation_five_exact_entries",activation.length===5&&new Set(activation.map(r=>r.path)).size===5,activation);
 return {...base,schema:"p196-native2-complete-source-independent-checks-v1",
  check_count:base.check_count+checks.length,checks:[...base.checks,...checks],
  activation,required_current_paths:Array.from(required).sort(),optional_instruction_paths:Array.from(ancestors).sort(),
  qualifications:[
    "Pure-JavaScript source, literal inverse and saved raw-record verification only.",
    "No Python, Lean, subprocess, artifact/provider acquisition or native acceptance.",
    "Both complete raw bindings, the genuine10148 raw ledger and dynamic92af report remain mandatory runtime predicates.",
    "Current base and runtime result fields are unbound. Original251 is an authenticated failed carrier candidate; no current251 proof success is assumed.",
    "The original source proofs are unchanged; this review does not reprove their mathematics."
  ]};
}

function reviewNative2HistoricalRecordSchemas(input) {
 const files=Object.fromEntries(input.files.map(f=>[f.name,f]));
 const old=files["Original239Collector.py"].body, current=files["Original251Collector.py"].body;
 const spec=JSON.parse(files["foundation-parent-spec.json"].body);
 const checks=[];
 const ck=(id,p,evidence)=>{if(!p)throw Error("FAIL "+id);checks.push({id,status:"PASS",evidence});};
 ck("schema239.selected_member_records_are_pairs",
    old.includes('copied[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}'),
    "Original239 source assigns only bytes/SHA256 to each binding member.");
 ck("schema251.selected_member_records_are_pairs",
    current.includes('FILES[name] = {"bytes": full["bytes"], "sha256": full["sha256"]}'),
    "Original251 retains bytes/SHA256 binding records, with full identities separately.");
 ck("schema251.source_blob",gitBlob(current)===spec.parent.collector_source_git_blob,spec.parent.collector_source_git_blob);
 ck("schema251.binding_schema_literal",current.includes('"schema": "p196-native9-complete-evidence-binding-v1"')&&
    spec.parent.binding_schema==="p196-native9-complete-evidence-binding-v1",spec.parent.binding_schema);
 ck("known_hash_vectors",gitBlob("")==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"&&
    sha256Text("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
    "Ordinary known-byte integrity vectors only.");
 return checks;
}

function reviewNative2FullInverse(input) {
 const F=Object.fromEntries(input.files.map(f=>[f.name,f])), get=n=>F[n].body, checks=[];
 const ck=(id,p,evidence=null)=>{if(!p)throw Error("FAIL inverse."+id);checks.push({id:"inverse."+id,status:"PASS",evidence});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const identity=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
 const hit=(s,t)=>{if(t==="")return s===""?[0]:[];const a=[];for(let p=s.indexOf(t);p>=0;p=s.indexOf(t,p+t.length))a.push(p);return a;};
 const inv=JSON.parse(get("WholeSourceInverse.json"));
 ck("whole_pin",F["WholeSourceInverse.json"].git_blob==="90e9e5f226baba753b90178190a3b733c0b7ba31");
 ck("nineteen_files",inv.files.length===19&&new Set(inv.files.map(f=>f.file)).size===19);
 let n=0,pn=0;const pairs=[];
 for(const f of inv.files) {
  ck("before."+f.file,eq(identity(f.before_source),f.before_identity));
  ck("after."+f.file,eq(identity(f.after_source),f.after_identity));
  ck("selected."+f.file,f.after_source===get(f.file));
  let s=f.before_source;
  for(const st of f.stages) {
   if(gitBlob(s)!==st.before_git_blob||!eq(hit(s,st.old),st.positions))throw Error("Stage before "+f.file+" "+st.label);
   for(const p of [...st.positions].reverse())s=s.slice(0,p)+st.new+s.slice(p+st.old.length);
   if(gitBlob(s)!==st.after_git_blob)throw Error("Stage after "+f.file);
   if(!eq(st.inverse_positions,st.positions.map((p,i)=>p+i*(st.new.length-st.old.length))))throw Error("Inverse offsets");
   n++;pn+=st.positions.length;
  }
  ck("forward."+f.file,s===f.after_source);
  for(const st of [...f.stages].reverse()) {
   if(gitBlob(s)!==st.after_git_blob)throw Error("Reverse before");
   for(const p of [...st.inverse_positions].reverse()){
    if(s.slice(p,p+st.new.length)!==st.new)throw Error("Reverse span");s=s.slice(0,p)+st.old+s.slice(p+st.new.length);
   }
   if(gitBlob(s)!==st.before_git_blob)throw Error("Reverse after");
  }
  ck("reverse."+f.file,s===f.before_source);
  pairs.push({file:f.file,mode:f.mode,before:f.before_identity.computed_git_blob,after:f.after_identity.computed_git_blob,stages:f.stages.length,positions:f.stages.reduce((n,x)=>n+x.positions.length,0)});
 }
 ck("81_stages91_positions",n===81&&pn===91,{files:19,stages:n,positions:pn});
 let cn=0,cp=0;
 for(const f of inv.retained_function_derivations){
  ck("component_baseline."+f.function,F["BaselineCanonicalCore.py"].git_blob===f.baseline_git_blob&&get("BaselineCanonicalCore.py").includes(f.before));
  ck("component_selected."+f.function,get("restore_inputs.py").includes(f.after));
  let s=f.before;
  for(const st of f.stages){
   if(!eq(hit(s,st.before),st.positions))throw Error("Component offsets");
   for(const p of [...st.positions].reverse())s=s.slice(0,p)+st.after+s.slice(p+st.before.length);
   cn++;cp+=st.positions.length;
  }
  ck("component_forward."+f.function,s===f.after);
  for(const st of [...f.stages].reverse()){
   const ps=st.positions.map((p,i)=>p+i*(st.after.length-st.before.length));
   for(const p of [...ps].reverse()){if(s.slice(p,p+st.after.length)!==st.after)throw Error("Component reverse");s=s.slice(0,p)+st.before+s.slice(p+st.after.length);}
  }
  ck("component_reverse."+f.function,s===f.before);
 }
 ck("two_components25_stages26_positions",cn===25&&cp===26&&inv.retained_function_derivations.length===2,{functions:2,stages:cn,positions:cp});
 const cf=inv.files.find(x=>x.file==="collect_evidence.py");
 const historical=new Set([cf.before_identity.computed_git_blob,...cf.stages.map(x=>x.after_git_blob)]);
 ck("interim_collectors_preserved",["c13202cfa098f086a057c1416fdf5f48b7ca0472","262097ea13354fae62ea38363b7f9fe52b078424","19b3f52a61598f03a16b37aa53bf62bac2f73356"].every(x=>historical.has(x)));
 return {checks,pairs,totals:{files:19,stages:n,positions:pn},components:{functions:2,stages:cn,positions:cp}};
}

function reviewNative2LiteralInterfaces(input) {
 const F=Object.fromEntries(input.files.map(f=>[f.name,f])),get=n=>F[n].body,checks=[];
 const ck=(id,p,evidence=null)=>{if(!p)throw Error("FAIL literal."+id);checks.push({id:"literal."+id,status:"PASS",evidence});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const count=(s,t)=>{let n=0;for(let p=s.indexOf(t);p>=0;p=s.indexOf(t,p+t.length))n++;return n;};
 const t=JSON.parse(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/.exec(get("target_constants.py"))[1]),sources={};
 for(const r of t.APPLICATION_SOURCE_INPUTS){
  const text=get(r.path.slice(t.APPLICATION_PACKET.length+1));sources[r.module]=text;
  ck("target."+r.module,gitBlob(text)===r.git_blob&&utf8(text).length===r.bytes&&eq([...text.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),t.APPLICATION_IMPORTS[r.module]));
 }
 let total=0,args=0;const headers=[];
 for(const row of t.APPLICATION_IMPORTED_AUDIT_INPUTS) {
  const text=get(row.path.slice(t.APPLICATION_PACKET.length+1));
  ck("audit."+row.module,gitBlob(text)===row.git_blob&&utf8(text).length===row.bytes);
  ck("example_count."+row.module,[...text.matchAll(/^example\b/gm)].length===row.endpoints.length);
  for(let i=0;i<row.endpoints.length;i++){
   const e=row.endpoints[i],h=t.APPLICATION_PUBLIC_TYPES[e],p=splitHeader(h),ex=h.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
   ck("header."+e,count(sources[row.module],h+" := by")===1&&row.full_example_headers[i]===ex&&
     count(text,ex+" := by")===1&&p.args.length===row.explicit_arguments[i]&&
     p.args.length===t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]&&p.result===t.APPLICATION_RESULT_TYPES[e]);
   total++;args+=p.args.length;headers.push({endpoint:e,arguments:p.args.length,full_result:p.result});
  }
 }
 ck("six_headers51_arguments",total===6&&args===51,{endpoints:total,arguments:args});
 for(const r of t.APPLICATION_SUPPORT_LITERALS)ck("support."+r.name,r.full_literal.length>0&&r.matching_source_modules.some(m=>sources[m]?.includes(r.full_literal)));
 ck("foundation_source_pin",gitBlob(get("Foundation.lean"))===t.FOUNDATION_SOURCE.git_blob&&sha256Text(get("Foundation.lean"))===t.FOUNDATION_SOURCE.sha256);
 ck("owner_source_pin",F["CurrentRegistry.json"].git_blob==="47438c0ba613448b9180b9e8dd20017d7324a369");
 ck("owner_contains_foundation",Object.values(JSON.parse(get("CurrentRegistry.json")).projects).some(x=>x.modules.includes(t.FOUNDATION)));
 ck("canonical_verifier_unchanged",F["CanonicalVerifier.py"].git_blob==="10fbd2b28ebef21370adac7f9a18f0a91632b5d3");
 const p=JSON.parse(get("PublicationInventory.json"));
 ck("publication_exact19",p.selected_file_count===19);
 ck("publication_not_acceptance",p.publication_is_not_acceptance===true);
 return {checks,headers};
}

function reviewNative2FailureCustody(input) {
 const F=Object.fromEntries(input.files.map(f=>[f.name,f])),s=F["collect_evidence.py"].body;
 const a=pyfn(s,"preserve_archive"),m=pyfn(s,"main"),c=pyfn(s,"preserve_acquisition_accounting"),checks=[];
 const ck=(id,p,evidence=null)=>{if(!p)throw Error("FAIL custody."+id);checks.push({id:"custody."+id,status:"PASS",evidence});};
 ck("selected_collector_pin",F["collect_evidence.py"].git_blob==="19b3f52a61598f03a16b37aa53bf62bac2f73356");
 ck("unknown_initially",s.includes("CURRENT_ACQUISITIONS = None")&&!s.includes("CURRENT_ACQUISITIONS = 0"));
 ck("counter_first",m.indexOf('("acquisition_accounting", preserve_acquisition_accounting)')<m.indexOf('("whole_original_archive", preserve_archive)'));
 ck("raw_counter_preserved_before_parse",c.indexOf("target.write_bytes(raw)")<c.indexOf("receipt = c.parse_json("));
 ck("counter_validated",['type(count) is int and count in (0, 1)','receipt["archive_endpoint_request_count"] == count','receipt["source_commit"] == os.environ["GITHUB_SHA"]','receipt["parent"] == SPEC["parent"]','CURRENT_ACQUISITIONS = count'].every(x=>c.includes(x)));
 ck("no_late_counter_reset",!pyfn(s,"preserve_current").includes("CURRENT_ACQUISITIONS"));
 ck("unknown_exposed",m.includes('"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None')&&m.includes('"current_parent_acquisition_upper_bound": 1'));
 ck("raw_counter_not_duplicated",!pyfn(s,"preserve_current").includes('"-original251-download.json"'));
 ck("whole_archive_link_before_hash",a.indexOf("target = link_before_hash(archive, name)")<a.indexOf("identity = f.archive_identity(target, remaining)"));
 ck("partial_link_before_hash",a.indexOf("target = link_before_hash(partial, name)")<a.indexOf("fd = os.open(target, os.O_RDONLY | os.O_NOFOLLOW)"));
 ck("link_same_inode",a.includes("(linked.st_dev, linked.st_ino) != (before.st_dev, before.st_ino)")&&a.includes("follow_symlinks=False"));
 ck("unverified_not_identity_claim",a.includes('"measured_sha256": None')&&a.includes('"UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY"'));
 ck("promotion_after_measured_identity",a.includes("promote(target, name, identity, True)")&&a.includes("promote(target, name, identity, complete)")&&a.includes("UNVERIFIED.pop(diagnostic_name)"));
 ck("unverified_retained_in_inventory",m.includes('not set(FILES) & set(UNVERIFIED)')&&m.includes('actual == set(FILES) | set(UNVERIFIED) | {"artifact-bindings.json"}'));
 ck("collector_no_native_acceptance",m.includes('"native_acceptance_claimed_by_collector": False'));
 ck("archive_and_counter_errors_caught",m.includes('ERRORS.append({"stage": label, "type": type(error).__name__, "message": str(error)})'));
 return checks;
}
function reviewNative2Final(input) {
 const base=reviewNative2Envelope(input),schemas=reviewNative2HistoricalRecordSchemas(input);
 const inv=reviewNative2FullInverse(input),literal=reviewNative2LiteralInterfaces(input),custody=reviewNative2FailureCustody(input);
 const checks=[...base.checks,...schemas,...inv.checks,...literal.checks,...custody];
 return {...base,schema:"p196-native2-complete-independent-source-review-v1",status:"PASS",
   check_count:checks.length,checks,whole_inverse:inv.pairs,whole_inverse_totals:inv.totals,
   retained_function_derivations:inv.components,literal_headers:literal.headers,
   resolved_source_findings:[
    {finding:"Original239 binding omits copied_files; use its authentic22642 count",historical:"062df01762d15d53fde70be676a3c7f68db58cec",selected:"488fbe8c5ed4a1831020ec8e09a28f41da65ce63"},
    {finding:"Retain the owned archive link before a bounded hash can fail",historical:"c13202cfa098f086a057c1416fdf5f48b7ca0472",selected:"19b3f52a61598f03a16b37aa53bf62bac2f73356"},
    {finding:"Read small raw accounting first; unread acquisition count is unknown",historical:"262097ea13354fae62ea38363b7f9fe52b078424",selected:"19b3f52a61598f03a16b37aa53bf62bac2f73356"}
   ]};
}
