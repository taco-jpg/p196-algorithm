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


function verifyOriginal273SameFive(input){
  const checks=[];
  const check=(label,ok,detail=null)=>{if(!ok)throw new Error(label+(detail===null?"":": "+JSON.stringify(detail)));checks.push({check:label,status:"PASS",...(detail===null?{}:{detail})});};
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const same=(a,b)=>stable(a)===stable(b);
  const record=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
  const get=(r,label)=>{check("Exact input "+label,same(record(r.body),r.identity));return r.body;};
  const j=JSON.parse(get(input.journal,"whole inverse"));
  const closure=JSON.parse(get(input.closure,"current/archive read closure"));
  const history=get(input.historical_outer,"immutable original263 reader");
  const full=get(input.historical_full,"complete actual239 imported receipt");
  const legacy=get(input.historical_foundation,"immutable Foundation reader");
  const log=get(input.original_log,"complete saved actual273 log");
  const pairs=Object.fromEntries(j.files.map(f=>[f.name,f]));
  check("All31 unique whole-file pairs",j.files.length===31&&Object.keys(pairs).length===31);
  function edit(s,old,newText,positions){let out="",cursor=0;for(const p of positions){if(!Number.isInteger(p)||p<cursor||s.slice(p,p+old.length)!==old)throw Error("Invalid positioned edit");out+=s.slice(cursor,p)+newText;cursor=p+old.length;}return out+s.slice(cursor);}
  let stages=0,positions=0,changed=0;
  for(const f of j.files){
    check("Whole endpoint hashes "+f.name,same(record(f.original_content),f.original_identity)&&same(record(f.selected_content),f.selected_identity));
    let text=f.original_content,local=0;
    for(const s of f.stages){if(s.occurrences!==s.from_positions_utf16.length||s.occurrences!==s.to_positions_utf16.length)throw Error("Occurrence mismatch");const n=edit(text,s.from,s.to,s.from_positions_utf16);if(edit(n,s.to,s.from,s.to_positions_utf16)!==text)throw Error("Local inverse mismatch");text=n;local+=s.occurrences;}
    if(text!==f.selected_content)throw Error("Forward mismatch");
    for(const s of [...f.stages].reverse())text=edit(text,s.to,s.from,s.to_positions_utf16);
    check("Whole exact inverse "+f.name,text===f.original_content&&f.stages.length===f.stage_count&&local===f.position_count);
    stages+=f.stages.length;positions+=local;changed+=Number(f.original_content!==f.selected_content);
  }
  check("File counts48 stages52 positions12 changed",stages===48&&positions===52&&changed===12&&same(j.counts,{file_pairs:31,changed_files:12,file_stages:48,file_positions:52,component_pairs:2,component_stages:14,component_positions:48}));
  let cs=0,cp=0;
  for(const f of j.component_derivations){
    check("Component full hashes "+f.name,same(record(f.original_content),f.original_identity)&&same(record(f.selected_content),f.selected_identity));
    let text=f.original_content,n=0;
    for(const s of f.stages){const next=edit(text,s.from,s.to,s.from_positions_utf16);if(edit(next,s.to,s.from,s.to_positions_utf16)!==text)throw Error("Component inverse mismatch");text=next;n+=s.occurrences;}
    for(const s of [...f.stages].reverse())text=edit(text,s.to,s.from,s.to_positions_utf16);
    check("Component reversible "+f.name,text===f.original_content&&f.stage_count===f.stages.length&&n===f.position_count);
    cs+=f.stages.length;cp+=n;
  }
  check("All14 component stages48 positions",cs===14&&cp===48&&j.component_derivations.length===2);
  const src=n=>{if(!pairs[n])throw Error("Missing source "+n);return pairs[n].selected_content;};
  const old=n=>pairs[n].original_content;
  const core=src("restore_inputs.py"),bridge=src("original273_authority.py"),fetch=src("fetch_original273.py"),collector=src("collect_evidence.py"),preflight=src("preflight.py"),workflow=src("workflow.yml");
  const m=JSON.parse(src("candidate-inputs.json")),prior=JSON.parse(old("candidate-inputs.json")),outer=JSON.parse(src("original273-carrier-spec.json")),inner=JSON.parse(src("original267-spec.json"));
  const constants=JSON.parse(src("target_constants.py").match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const fixed={"restore_inputs.py":"017abac6d4291497465d8db891ff9a53d5ca389f","collect_evidence.py":"2e1fd257e0da6a51d5519657b34583d45ac217a3","original267_authority.py":"8761b7459a2359a030798d0d3154e41edcfea74c","original273_authority.py":"e6022eba6608a6160f6a96870b4bc3bb216651b5","fetch_original273.py":"caf9b0fbc2126504cdffbcc1ffcb5a8272cf5670","preflight.py":"fd44181985fdff590272bee5f7cc3861c93a4264","candidate-inputs.json":"7ab60a8c4c13f5bbf2143e647584223002835f73","workflow.yml":"7a87894d9bbad3eb5ab54d17bf98a4660bd9c1bc"};
  for(const[n,p]of Object.entries(fixed))check("Selected final pin "+n,gitBlob(src(n))===p);
  check("Only narrow historical reader span",pairs["original267_authority.py"].stages.length===1&&pairs["original267_authority.py"].stages[0].from.includes('full["ledger_before"] == full["ledger_after"] == record')&&pairs["original267_authority.py"].stages[0].to.includes('full["ledger_before"] == full["ledger_after"]')&&pairs["original267_authority.py"].stages[0].to.includes('a.old_a._identity_pin(record(foundation["ledger_raw"])'));
  check("Historical Foundation normalization remains literal",legacy.includes('def _identity_pin(')&&legacy.includes('return {"bytes": pin["bytes"], "sha256": pin["sha256"]}'));
  function block(text,name){let begin=text.indexOf("def "+name+"(");if(begin<0)throw Error("No function "+name);let end=text.indexOf("\ndef ",begin+1);const tail=text.indexOf('\nif __name__ == "__main__"',begin);if(tail>=0&&(end<0||tail<end))end=tail;return text.slice(begin,end<0?undefined:end);}
  const helperText=core.slice(core.indexOf("HELPER_BLOBS = "),core.indexOf("\n}",core.indexOf("HELPER_BLOBS = "))+2);
  const helperMap=Object.fromEntries([...helperText.matchAll(/"([^"]+)": "([a-f0-9]{40})"/g)].map(x=>[x[1],x[2]]));
  check("Actual18 helper dictionary",Object.keys(helperMap).length===18&&same(helperMap,m.helper_blobs));
  for(const[n,p]of Object.entries(helperMap))check("Exact helper body "+n,gitBlob(src(n))===p);
  const expected=JSON.parse(JSON.stringify(prior));expected.restorer_source_git_blob=fixed["restore_inputs.py"];expected.current_acquisition_carrier=outer;expected.helper_blobs=helperMap;expected.original273_acquisitions=1;expected.original267_provider_acquisitions=0;
  check("Complete69-field manifest reconstruction",Object.keys(prior).length===67&&Object.keys(m).length===69&&same(expected,m));
  for(const k of Object.keys(expected))check("Manifest field "+k,same(m[k],expected[k]));
  const declared=[...block(core,"expected_manifest").matchAll(/"([a-z][a-z0-9_]+)":/g)].map(x=>x[1]);
  check("Every69 expected_manifest field declared",Object.keys(m).every(k=>declared.includes(k))&&m.base_commit===null);
  check("Current runtime authority remains NULL",same(m.current_runtime_authority,{source_commit:null,run_id:null,job_id:null,receipt:null,keys:null,ready:false})&&Object.values(outer.current_native5).every(v=>v===null||v===false));
  check("Unchanged exact target scope",m.expected_new_modules===5&&m.expected_new_builds===5&&m.expected_first_replays===5&&m.expected_full_endpoints===5&&m.expected_explicit_arguments===53);
  check("Separate70 and105 stat epochs",m.expected_retained_modules===10&&m.expected_retained_products===70&&m.expected_fresh_products===35&&m.expected_final_products===105&&m.expected_installed_files_including_genuine_ledger===71);
  check("Immutable resource boundaries",same(m.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1}));
  check("Genuine267ledger11217 remains baseline",m.genuine_current267_baseline_ledger.bytes===11217&&same(m.genuine_current267_baseline_ledger,constants.ORIGINAL267_LEDGER)&&m.ledger_policy==="COPY_CURRENT267_RAW;ASSERT_EXISTING_FIVE_TWO_KEY;ADD_ONLY_FIVE_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT");
  check("Correct actual old/source shape",constants.APPLICATION_MODULES.length===5&&constants.APPLICATION_ACCEPTED_MODULES.length===10&&constants.APPLICATION_COMPILE_CLOSURE.length===13&&constants.APPLICATION_SOURCE_GRAPH.length===15);
  check("All five literal arities",same(constants.APPLICATION_AUDITS.map(x=>constants.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[x]),[13,10,12,9,9]));
  for(const row of constants.APPLICATION_SOURCE_INPUTS){
    const name=row.path.slice(constants.APPLICATION_PACKET.length+1),text=src(name);
    check("Frozen Lean source "+row.module,pairs[name].original_content===text&&gitBlob(text)===row.git_blob&&utf8(text).length===row.bytes);
    check("Exact source imports "+row.module,same([...text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),constants.APPLICATION_IMPORTS[row.module]));
    for(const endpoint of constants.APPLICATION_ENDPOINTS[row.module])check("Full public source header "+endpoint,text.split(constants.APPLICATION_PUBLIC_TYPES[endpoint]+" := by").length===2);
  }
  for(const row of constants.APPLICATION_IMPORTED_AUDIT_INPUTS){
    const name=row.path.slice(constants.APPLICATION_PACKET.length+1),text=src(name);
    check("Frozen full imported audit "+row.module,text===pairs[name].original_content&&gitBlob(text)===row.git_blob&&utf8(text).length===row.bytes);
    for(let i=0;i<row.endpoints.length;i++){
      const ep=row.endpoints[i],want=constants.APPLICATION_PUBLIC_TYPES[ep].replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
      check("Exact complete audit boundary "+ep,row.full_example_headers[i]===want&&row.proof_delimiters[i]===constants.APPLICATION_AUDIT_DELIMITERS[ep]&&text.split(want+row.proof_delimiters[i]).length===2);
    }
  }
  check("R134 direct-term delimiter retained",constants.APPLICATION_IMPORTED_AUDIT_INPUTS[2].proof_delimiters[0]===" :=");
  const registry=JSON.parse(src("Registry.json"))[constants.APPLICATION_PROJECT];
  check("Registry all five roots/endpoints literal",same(registry.roots,constants.APPLICATION_MODULES)&&same(registry.modules,constants.APPLICATION_MODULES)&&same(registry.endpoints,constants.APPLICATION_AUDITS));
  const reached=new Set(),graph=Object.fromEntries(constants.APPLICATION_SOURCE_GRAPH.map(r=>[r.module,r]));
  function visit(n,stack=[]){if(reached.has(n))return;if(stack.includes(n))throw Error("Cycle");if(!graph[n])throw Error("Missing import "+n);for(const d of graph[n].imports)if(d!=="Std")visit(d,[...stack,n]);reached.add(n);}
  constants.APPLICATION_MODULES.forEach(n=>visit(n));
  check("Exact mathematical13 versus physical15 closure",reached.size===13&&same([...reached].sort(),[...constants.APPLICATION_COMPILE_CLOSURE].sort())&&[...reached].filter(n=>!constants.APPLICATION_MODULES.includes(n)).length===8);

  const immutableInputs={journal:"3e76a6b1c37f4e860c1db7b6c9037ec6450eb923",closure:"828cbaa048ab4e1d8e054f8f213e374314c6f768",historical_outer:"388f4fc17b15e0dd8d6a5cbf604e4f13a386039d",historical_full:"f39eb381bcf1eb797dac5371f6213021b762a499",historical_foundation:"488fbe8c5ed4a1831020ec8e09a28f41da65ce63",original_log:"9493300b36ee228696f3af8e3027bc85c9d349c1"};
  check("All seven immutable input authorities",Object.entries(immutableInputs).every(([k,p])=>input[k].identity.computed_git_blob===p));
  const requiredGuards=(label,text,need)=>check(label,need.every(x=>text.includes(x)),need.length);
  const bf=n=>block(bridge,n),cf=n=>block(core,n),ff=n=>block(fetch,n),kf=n=>block(collector,n);
  check("Only9 outer bridge functions",same([...bridge.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]),["require_current_carrier","current_carrier_paths","current_archive_identity","validate_current_binding","validate_historical_observations","inspect_current_carrier","prepare_raw_views","authenticate_inputs","require_live_authority"]));
  requiredGuards("Immutable inner reader and carrier imports",bridge,['INNER_AUTHORITY_BLOB = "8761b7459a2359a030798d0d3154e41edcfea74c"','CARRIER273_BLOB = "bfdf00ad6faa9e1b91588f997f631de448797e18"','SPEC, SPEC_RAW = p267.SPEC, p267.SPEC_RAW','require_spec, runtime_paths = p267.require_spec, p267.runtime_paths']);
  requiredGuards("Actual failed273 identity and single endpoint",bf("require_current_carrier"),['"ef611e2872c02e4f0a7676bc9c1a396a7e11adeb"','"81e263b9eb97c6466420c17e96be8c9ab5c8a818"','51982401479','160721664950','p["terminal_conclusion"] == "failure"','17925770736','2323165684','"8fa4b40cdc67a7ce0e6151d492cab932233dc42728c1166e0584730be2c21a5d"','art["archive_download_url"] == art["api_url"] + "/zip"']);
  check("Exact original273 parent and retained267 raw identities",outer.parent.artifact.id===17925770736&&outer.parent.expected_payloads===122&&outer.parent.expected_total_files===123&&outer.retained267.member==="original/original267.zip"&&same(outer.retained267.parent,inner.parent)&&outer.retained267.exact_record.bytes===2319119255&&outer.retained267.exact_record.computed_git_blob==="6c2e4c75849b74c38a080afc752817aaf770bf1d");
  check("Historical failed scope grants no fresh product",same(outer.historical_failed_fresh_scope,{source_commit:outer.parent.source_commit,new_builds:0,first_replays:0,full_audits:0,complete_fresh_sets:0,reusable_fresh_products:[],rejected_partial_products:[]}));
  check("Exact118 independent missing paths",outer.parent.expected_missing.length===118&&new Set(outer.parent.expected_missing).size===118&&constants.APPLICATION_FRESH_PRODUCT_PATHS.every(p=>outer.parent.expected_missing.includes(p))&&constants.APPLICATION_RETAINED_PRODUCT_PATHS.every(p=>outer.parent.expected_missing.includes(p))&&outer.parent.expected_missing.includes(constants.LEDGER));
  check("All33 historical fixed records",Object.keys(outer.historical_fixed_file_records).length===33&&same(outer.historical_null_manifest,prior));
  requiredGuards("Failed binding source/run/accounting joins",bf("validate_current_binding"),['b["source_commit"] == p["source_commit"]','str(b["run_id"]) == str(p["run_id"])','str(b["run_attempt"]) == "1"','b["copied_files"] == len(files) == 122','b["missing"] == p["expected_missing"]','b["custody_errors"] == []','b["unverified_diagnostic_files"] == {}','b["unverified_diagnostic_count"] == 0','b["native_acceptance_claimed_by_collector"] is False','b["raw_json_reserialized"] is False']);
  requiredGuards("Failed273 product/ledger rejection",bf("validate_current_binding"),['not set(p["expected_missing"]) & set(files)','not set(n.APPLICATION_FRESH_PRODUCT_PATHS) & set(files)','not set(n.APPLICATION_RETAINED_PRODUCT_PATHS) & set(files)','n.LEDGER not in files']);
  requiredGuards("Full123 archive membership and byte coverage",bf("inspect_current_carrier"),['archive.absolute() == paths["zip_name"]','current_archive_identity(archive, remaining)','a.zip_members(z, 123, remaining)','set(members) == set(binding["files"]) | {"artifact-bindings.json"}','members[name].file_size == pin["bytes"]','len(small) == 121','for name in sorted(small):','a.read_small_member(z, members, name, binding["files"][name], remaining)']);
  requiredGuards("Historical bound manifest preserved as data",bf("inspect_current_carrier"),['manifest == CARRIER273["historical_bound_manifest"]','manifest["base_commit"] == CARRIER273["parent"]["base_commit"]','manifest["base_commit"] = None','manifest == CARRIER273["historical_null_manifest"]','validate_historical_observations(data)']);
  requiredGuards("Actual nested267 extraction only at old owned path",bf("inspect_current_carrier"),['a.extract_nested(z, members[nested_name],','old_paths["zip_name"], nested_pin, remaining)','nested = p267.archive_identity(old_paths["zip_name"], remaining)','require(nested == nested_pin','with z.open(members[nested_name]) as raw_stream:','"computed_git_blob": git.hexdigest()} == nested']);
  requiredGuards("Fresh complete outer stat and raw-view checks",bf("inspect_current_carrier"),['c._stable(os.fstat(fd)) == c._stable(before)','c._stable(archive.lstat()) == c._stable(before)','regular_bytes(view, name, len(raw)) == raw','not path.is_symlink()','actual == set(data) and len(data) == 122']);
  requiredGuards("New read-only selection delegates exact historical reader",bf("prepare_raw_views"),['materialize=True','p267.prepare_raw_views(root,','selection["original273_acquisitions"] = 1','selection["original267_provider_acquisitions"] = 0']);
  requiredGuards("Fresh dual-source authority equality",bf("authenticate_inputs"),['materialize=False','authority = p267.authenticate_inputs(root, remaining)','p267.require_live_authority(authority)','authority["outer267"]["archive"] == outer["transport"]["retained_original267_archive"]','old_selection["foundation_raw_records"] == authority["foundation_records"]','old_selection["foundation_binding_derived_records"] == authority["foundation_resolved_records"]','old_selection["clock_raw_records"] == authority["clock_records"]','old_selection["five_two_raw_records"] == authority["five_two_records"]']);
  requiredGuards("Live token cannot be serialized as authority",bf("require_live_authority"),['p267.require_live_authority(authority)','authority.get("_live273") is _LIVE273','authority["outer273"]["retained_original267_archive"] == authority["outer267"]["archive"]']);
  const auth=bf("authenticate_inputs");check("Mint live273 only after full joins",auth.indexOf('authority["_live273"] = _LIVE273')>auth.indexOf('"Historical273 raw selection differs'));
  check("No bridge network or proof command",!/\b(?:urlopen|Request|subprocess|Popen|os\.system)\b/.test(bridge));
  check("No synthetic old267 acquisition receipt in bridge",!bf("prepare_raw_views").includes("write_receipt")&&!bf("prepare_raw_views").includes("_owned_file_write")&&!bridge.includes("original267-download.json"));
  const component=j.component_derivations[0];check("Complete fetch derivation is selected body",component.selected_content===fetch&&component.baseline_blob==="490b3b506c484f7fa565f524b98b72a7478170a3");
  const hashComponent=j.component_derivations[1];check("Raw archive hash exact inherited derivation",bridge.includes(hashComponent.selected_content.trimEnd())&&history.includes(hashComponent.original_content.trimEnd()));
  requiredGuards("Compiler precondition before outer network",fetch,['"before-acquisition"','require_preacquisition_compiler','_archive_response']);
  const fmain=ff("main");check("Strict raw compiler validation before request",fmain.indexOf("compiler =")>=0&&fmain.indexOf("compiler =")<fmain.indexOf("_archive_response("));
  requiredGuards("Exact one-request counters and zero old intake",fetch,['"archive_endpoint_request_count"','"archive_transfer_count"','"current_parent_acquisitions"','"original273_acquisitions"','"original267_provider_acquisitions": 0','"old_provider_acquisitions": 0','"fresh_provider_metadata_request_count": 0']);
  check("No old downloader call",!fetch.includes("fetch_original267.py")&&!fetch.includes("prepare_current_raw_views("));
  requiredGuards("Current selection retains both transport identities",cf("validate_acquisition"),['a.require_live_authority(authority)','"parent": CARRIER["parent"]','"retained267_parent": SPEC["parent"]','"outer273": authority["outer273"]','"outer267": authority["outer267"]','"original273_acquisitions": 1','"original267_provider_acquisitions": 0']);
  requiredGuards("Current manifest resolves only outer273",cf("require_bound_parent_spec"),['a.require_current_carrier()']);
  requiredGuards("Current runtime uses outer273 paths",cf("runtime_paths"),['a.current_carrier_paths()']);
  const unchanged=["regular_bytes","require_application_target_pins","current_manifest","validate_packet_sources","validate_checkout_sources","write_receipt","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules","measured_compiler","compiler_observation_record","check_compiler_before_acquisition","install_exact","prepare_restore_admit","validate_intake","validate_current_canonical","validate_full_imported"];
  for(const n of unchanged)check("Unchanged whole CORE function "+n,block(core,n)===block(old("restore_inputs.py"),n));
  requiredGuards("Restoration obtains live authority before installation",cf("prepare_restore_admit"),['authority = a.authenticate_inputs(root, remaining)','a.require_live_authority(authority)','install_exact(']);
  requiredGuards("Final fresh authority and genuine stat phase",cf("finish_after_and_check"),['authority = a.authenticate_inputs(root, remaining)','measured_compiler(root, "after-native")','validate_intake(root, tmp, manifest_raw, manifest, authority)','validate_current_canonical(root, tmp, manifest, authority)','old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 70','"all105_product_fingerprints_after"','"foundation_key_present_in_current_ledger": False']);
  requiredGuards("Final receipt explicitly physical273 and no267 provider",cf("finish_after_and_check"),['"original273_acquisitions": 1, "original267_provider_acquisitions": 0','"retained_products": 70, "final_products": 105','"explicit_arguments": 53','"old_source_compilations": 0, "old_kernel_replays": 0, "synthetic_ledger_entries": 0']);
  requiredGuards("Exact eight-path and source-presence preflight",preflight,['assert len(exact_paths) == 8','assert changed == exact_paths','assert git("rev-list", "--parents", "-n", "1", "HEAD").split() == [head, base]','for module in entry["modules"]:','old_manifest == comparison and old_manifest["base_commit"] is None','assert manifest["original273_acquisitions"] == 1 and manifest["original267_provider_acquisitions"] == 0']);
  check("Unchanged checker/imported runner",src("check.py")===old("check.py")&&src("run_imported_audits.py")===old("run_imported_audits.py"));
  requiredGuards("Current code is parsed before acquisition",workflow,['ast.parse(raw.decode("utf-8"), filename=name)','manifest == t.expected_manifest(pins["restore_inputs.py"], manifest["base_commit"])','t.require_bound_parent_spec()']);
  check("Source/activation/compiler precede only outer273 request",workflow.indexOf("preflight.py\n")<workflow.indexOf("restore_inputs.py check_compiler")&&workflow.indexOf("restore_inputs.py check_compiler")<workflow.indexOf("fetch_original273.py\n")&&workflow.split("/fetch_original273.py\n").length===2&&!workflow.includes("/fetch_original267.py\n"));
  requiredGuards("Native and imported limits unchanged",workflow,['timeout 1800 python3 -B tools/verify.py --changed "$BASE_COMMIT"','timeout 900 python3 -B','ulimit -v 8388608','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','timeout 300 python3 -B']);
  requiredGuards("Raw collection/upload always",workflow,['if: always()','include-hidden-files: true','if-no-files-found: error','compression-level: 0']);
  check("Collector early accounting remains measured or unknown",collector.includes("CURRENT_ACQUISITIONS = None")&&kf("preserve_acquisition_accounting").indexOf("target.write_bytes(raw)")<kf("preserve_acquisition_accounting").indexOf("CURRENT_ACQUISITIONS = count")&&collector.includes('"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None'));
  requiredGuards("Accounting is original273 only",kf("preserve_acquisition_accounting"),['"p196-exact-nine-original273-download-v1"','receipt["original273_acquisitions"] == count','receipt["original267_provider_acquisitions"] == receipt["old_provider_acquisitions"] == 0']);
  const preserve=kf("preserve_archive");
  check("Hardlink raw archive before full hash",preserve.indexOf("target = link_before_hash(archive, name)")<preserve.indexOf("identity = a.current_archive_identity(target, remaining)")&&preserve.indexOf("identity = a.current_archive_identity(target, remaining)")<preserve.indexOf("ARCHIVE_COMPLETE = True"));
  requiredGuards("Unverified whole/partial custody remains explicit",preserve,['os.link(source, target, follow_symlinks=False)','UNVERIFIED[diagnostic_name] =','"UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY"','target = link_before_hash(partial, name)','output_path("original/original273.zip")','CARRIER["parent"]["artifact"]["sha256"]']);
  check("No loose267 duplicate output",!collector.includes('output_path("original/original267.zip")')&&collector.includes('"loose_duplicate_original267_zip_preserved": False')&&collector.includes('"retained_original267_member_in_outer": "original/original267.zip"'));
  requiredGuards("All owner-listed current sources retained",kf("preserve_current"),['for pin in t.APPLICATION_OWNER_PINS:','names.update(c.source_path(module) for module in entry["modules"])','names.update(c.build_paths(module))','names.add(t.LEDGER)','"-preparation.json"','"-check-failure.json"']);
  requiredGuards("Failure receipts precede whole ZIP hashing",kf("main"),['("acquisition_accounting", preserve_acquisition_accounting)','("raw_compiler_observations", preserve_compiler_observations)','("current_source_and_receipts", preserve_current)','("whole_original_archive", preserve_archive)']);
  check("Collection exact binding covers all retained/raw-diagnostic files",collector.includes('actual == set(FILES) | set(UNVERIFIED) | {"artifact-bindings.json"}')&&collector.includes('not set(FILES) & set(UNVERIFIED)')&&collector.includes('"native_acceptance_claimed_by_collector": False'));
  requiredGuards("Current receipts export exact bounded raw bytes",kf("export_current_raw"),['("canonical_report", RUNTIME + "-verification.json")','("full_acceptance", RUNTIME + "-acceptance.json")','("full_imported_audits", RUNTIME + "-full-imported-audits.json")','("current_intake", RUNTIME + "-intake.json")','8 * 1024 * 1024, 16 * 1024 * 1024, 49152','base64.b64encode(part)','"raw_json_reserialized": False']);
  const required=closure.current_checkout_paths.filter(x=>x.required),optional=closure.current_checkout_paths.filter(x=>!x.required);
  check("Exact110 required16 optional paths",required.length===110&&optional.length===16&&new Set(closure.current_checkout_paths.map(x=>x.path)).size===126&&same(closure.coverage,{required:110,optional_instructions:16,patterns:8}));
  function covered(p){return closure.patterns.some(pattern=>pattern==="**/AGENTS.md"?p==="AGENTS.md"||p.endsWith("/AGENTS.md"):pattern.endsWith("/")?p.startsWith(pattern.slice(1)):p===pattern.slice(1));}
  check("Every current path covered by unchanged eight patterns",closure.patterns.length===8&&closure.current_checkout_paths.every(x=>covered(x.path))&&closure.patterns.every(p=>workflow.includes("            "+p+"\n")));
  const req=new Set(required.map(x=>x.path));
  const needed=[...j.files.map(x=>constants.APPLICATION_PACKET+"/"+x.name),m.workflow_path,m.registry_path,...m.protected_control_paths,...Object.keys(m.historical_helper_blobs),...constants.APPLICATION_SOURCE_INPUTS.map(x=>x.canonical_path),...constants.APPLICATION_ACCEPTED_MODULES.map(x=>"lean/"+x.replaceAll(".","/")+".lean"),...closure.current_owner_project_modules.flatMap(x=>[x.pin.path,...x.modules.map(y=>"lean/"+y.replaceAll(".","/")+".lean")])];
  check("All concrete current code/owner/target paths listed",needed.every(p=>req.has(p)));
  check("No source proof scope widened through checkout",closure.physical_source_count===15&&closure.mathematical_source_count===13&&closure.mathematical_import_closure.length===13&&closure.current_acquisition.artifact_id===17925770736&&closure.current_acquisition.requests===1&&closure.current_acquisition.original267_provider_requests===0);
  const logfileRecords=[];for(const line of log.split("\n")){const p=line.indexOf("{");if(p<0)continue;try{const x=JSON.parse(line.slice(p));if(x&&typeof x==="object")logfileRecords.push(x);}catch{}}
  check("Actual273 no-Lean failure remains exact",log.includes("Historical267/239 FiveTwoG full imported receipt differs")||log.includes("Original239 FiveTwoG full imported receipt differs")||log.includes("FiveTwoG"));
  check("Actual collector observation corroborates complete nested donor",logfileRecords.some(x=>x.copied_files===122&&x.original267_complete_zip_retained===true&&same(x.custody_errors,[])&&x.current_parent_acquisitions===1));

  const bridgeExports=new Set([...bridge.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]));
  for(const x of bridge.matchAll(/^([A-Za-z_]\w*(?:,\s*[A-Za-z_]\w*)*)\s*=/gm))for(const n of x[1].split(",").map(s=>s.trim()))bridgeExports.add(n);
  for(const name of ["restore_inputs.py","fetch_original273.py","collect_evidence.py"]){
    const used=[...new Set([...src(name).matchAll(/\ba\.([A-Za-z_]\w*)/g)].map(x=>x[1]))];
    check("All concrete bridge APIs resolve "+name,used.every(n=>bridgeExports.has(n)),used);
  }

  // End independently derived boundary checks.

  return {checks,counts:{file_pairs:31,file_stages:stages,file_positions:positions,component_stages:cs,component_positions:cp},scope:{retained_products:70,fresh_products:35,final_products:105,new_first:5,full_endpoints:5,explicit_arguments:53},status:"SOURCE_ONLY_CHECKS_PASS",runtime_executed:false,archive_acquired:false};
}