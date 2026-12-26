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

function reviewOriginal255Native2(input) {
  const checks=[];
  function check(id, yes, evidence=null) {
    if (!yes) throw new Error("Independent source check failed: "+id);
    checks.push({id,status:"PASS",evidence});
  }
  function norm(v) {
    if(Array.isArray(v)) return v.map(norm);
    if(v && typeof v==="object") return Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]));
    return v;
  }
  const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const selected=Object.fromEntries(input.selected.map(r=>[r.name,r]));
  const baseline=Object.fromEntries(input.baseline.map(r=>[r.name,r]));
  const evidence=Object.fromEntries(input.evidence.map(r=>[r.name,r]));
  const textOf=n=>selected[n].body;
  const oldOf=n=>baseline[n].body;
  const fn=(s,n)=>pyfn(s,n);
  const all=(s,terms)=>terms.every(t=>s.includes(t));
  const ordered=(s,terms)=>{let p=-1;return terms.every(t=>{p=s.indexOf(t,p+1);return p>=0;});};
  check("selected_23_unique_files",input.selected.length===23&&Object.keys(selected).length===23);
  check("baseline_19_unique_files",input.baseline.length===19&&Object.keys(baseline).length===19);
  for(const [label,rows] of [["selected",input.selected],["baseline",input.baseline],["evidence",input.evidence]]) {
    for(const row of rows) check(label+"_exact_"+row.name,gitBlob(row.body)===row.git_blob&&utf8(row.body).length===row.bytes,{git_blob:row.git_blob,bytes:row.bytes});
  }
  const changed=["restore_inputs.py","collect_evidence.py","candidate-inputs.json","workflow.yml"];
  for(const name of Object.keys(baseline)) if(!changed.includes(name)) check("unchanged_original_"+name,textOf(name)===oldOf(name));
  const core=textOf("restore_inputs.py"),oldCore=oldOf("restore_inputs.py");
  const collect=textOf("collect_evidence.py"),oldCollect=oldOf("collect_evidence.py");
  const fetch=textOf("fetch_original255.py"),workflow=textOf("workflow.yml");
  const spec=JSON.parse(textOf("original255-carrier-spec.json"));
  const oldSpec=JSON.parse(textOf("foundation-parent-spec.json"));
  const manifest=JSON.parse(textOf("candidate-inputs.json"));
  const oldManifest=JSON.parse(oldOf("candidate-inputs.json"));
  const constants=JSON.parse(textOf("target_constants.py").match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const functions=s=>[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>m[1]);
  const unchangedCore=["regular_bytes","require_application_target_pins","current_manifest","validate_packet_sources","validate_checkout_sources","write_receipt","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules","install_exact","validate_current_canonical","validate_full_imported"];
  check("core_function_inventory",functions(core).length===25&&functions(oldCore).length===23);
  for(const name of unchangedCore)check("core_body_exact_"+name,fn(core,name)===fn(oldCore,name));
  for(const name of ["remaining","output_path","copy_small","preserve_selected"])
    check("collector_body_exact_"+name,fn(collect,name)===fn(oldCollect,name));
  check("outer_reader_eight_functions",eq(functions(fetch),["require_carrier_spec","require_preacquisition_compiler","carrier_archive_identity","validate_outer_binding","retained_transport","select_foundation","_archive_response","main"]));
  const helper=JSON.parse(core.match(/HELPER_BLOBS = (\{[\s\S]*?\n\})\nINPUTS_BLOB/)[1]);
  for(const [name,pin] of Object.entries(helper))check("core_helper_pin_"+name,selected[name]&&selected[name].git_blob===pin);
  check("helper_scope_15",Object.keys(helper).length===15);
  const expected=JSON.parse(JSON.stringify(oldManifest));
  expected.restorer_source_git_blob=selected["restore_inputs.py"].git_blob;
  expected.helper_blobs=helper;
  expected.current_acquisition_carrier=spec;
  expected.compiler_observation_contract=spec.compiler_observation;
  check("manifest_54_fields_exact",Object.keys(manifest).length===54&&eq(expected,manifest));
  check("manifest_null_base_and_runtime",manifest.base_commit===null&&manifest.current_runtime_authority.ready===false&&Object.values(manifest.current_runtime_authority).every(v=>v===null||v===false));
  check("manifest_scope_unchanged",eq(manifest.targets,oldManifest.targets)&&eq(manifest.endpoints,oldManifest.endpoints)&&eq(manifest.audit_public_types,oldManifest.audit_public_types)&&eq(manifest.audit_result_types,oldManifest.audit_result_types)&&eq(manifest.resource_limits,oldManifest.resource_limits));
  check("scope_two_six_fiftyone",manifest.expected_new_modules===2&&manifest.expected_new_builds===2&&manifest.expected_first_replays===2&&manifest.expected_full_endpoints===6&&manifest.expected_explicit_arguments===51);
  check("scope_seven_to_twentyone",manifest.expected_retained_modules===1&&manifest.expected_retained_products===7&&manifest.expected_installed_files_including_genuine_ledger===8&&manifest.expected_fresh_products===14&&manifest.expected_final_products===21);
  check("unchanged_ledger_policy",manifest.ledger_policy==="COPY_ORIGINAL239_RAW_BYTES;ADD_ONLY_TWO_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT");
  const failure=JSON.parse(evidence["Original255Failure.json"].body);
  check("actual255_only_strict_compiler_failure",failure.failed_function==="measured_compiler"&&failure.installed_original_products===0&&failure.new_builds===0&&failure.new_FIRST_replays===0&&failure.actual_compiler_stdout===null&&failure.actual_compiler_stderr===null);
  check("actual255_log_exact_failure",all(evidence["Original255WholeJob.log"].body,["Live compiler differs from the accepted4.19.0 authority","measured_compiler"]));
  const compilerOnly=evidence["CompilerOnly703.py"].body;
  let cc=oldCore;
  for(let i=0;i<input.compiler_stages.length;i++){
    const s=input.compiler_stages[i];
    check("compiler_stage_"+i+"_before",gitBlob(cc)===s.before_git_blob&&cc.slice(s.position,s.position+s.old.length)===s.old);
    cc=cc.slice(0,s.position)+s.new+cc.slice(s.position+s.old.length);
    check("compiler_stage_"+i+"_after",gitBlob(cc)===s.after_git_blob);
  }
  check("compiler_four_stage_exact",input.compiler_stages.length===4&&cc===compilerOnly);
  const measured=fn(core,"measured_compiler");
  check("compiler_observer_same_reviewed_703",measured===fn(compilerOnly,"measured_compiler"));
  check("compiler_exact_command_deadline",all(measured,['command = ["lake", "env", "lean", "--version"]','timeout=30, check=False','text == COMPILER_VERSION']));
  check("compiler_binary_streams_separate",all(measured,["stdout=subprocess.PIPE, stderr=subprocess.PIPE","stdout_raw, stderr_raw = result.stdout, result.stderr"]));
  check("compiler_phase_routes_only_three",all(measured,['("before-acquisition", "before-installation", "after-native")','stem = APPLICATION_RUNTIME + "-compiler-" + phase']));
  check("compiler_owned_new_streams",all(measured,["not path.exists() and not path.is_symlink()","f._owned_file_write(tmp, stdout_name, stdout_raw)","f._owned_file_write(tmp, stderr_name, stderr_raw)"]));
  check("compiler_started_before_subprocess",ordered(measured,["write_receipt(tmp / receipt_name, observation)","result = subprocess.run"]));
  check("compiler_streams_before_returncode",ordered(measured,["f._owned_file_write(tmp, stdout_name, stdout_raw)","f._owned_file_write(tmp, stderr_name, stderr_raw)",'"status": "RAW_STREAMS_RETAINED"','require(observation["returncode"] == 0']));
  check("compiler_streams_before_utf8_and_version",ordered(measured,['"status": "RAW_STREAMS_RETAINED"','stdout_raw.decode("utf-8", errors="strict").strip()',"text == COMPILER_VERSION"]));
  check("compiler_partial_timeout_preserved",all(measured,["except subprocess.TimeoutExpired as error:","stdout_raw, stderr_raw = error.stdout or b\"\", error.stderr or b\"\"",'observation["timed_out"] = True',"failure = error"]));
  check("compiler_nonzero_and_errors_fail_closed",all(measured,["if failure is not None:","raise failure",'"status": "FAILED_CLOSED"','observation["status"] = "EXACT_COMPILER_VERSION_PASSED"']));
  check("compiler_stderr_not_version_authority",measured.includes('"stderr_used_for_version": False')&&!measured.includes("stderr=subprocess.STDOUT"));
  const compilerRecord=fn(core,"compiler_observation_record");
  check("all_compiler_saved_raw_records_rechecked",all(compilerRecord,['observation["status"] == "EXACT_COMPILER_VERSION_PASSED"','observation["source_commit"] == os.environ["GITHUB_SHA"]','observation["phase"] == phase','observation["returncode"] == 0','observation["timed_out"] is False','observation["stdout"] == {"path": stem + ".stdout", "record": record(stdout_raw)}','observation["stderr"] == {"path": stem + ".stderr", "record": record(stderr_raw)}']));
  const pre=fn(core,"check_compiler_before_acquisition"),prepare=fn(core,"prepare_restore_admit"),after=fn(core,"finish_after_and_check");
  check("precompiler_requires_fresh_archive_inner_and_view",all(pre,["current_manifest(root)","protect_sources(root)","c.require_fresh_products_absent(root)","not archive.exists()","not retained.exists()","not view.exists()",'measured_compiler(root, "before-acquisition")',"compare_protected(root, protected)"]));
  check("preinstall_fresh_authority_then_transport_then_compiler",ordered(prepare,["a.authenticate_foundation(root, view)","validate_acquisition(tmp, archive, authority)",'measured_compiler(root, "before-installation")',"install_exact(root, name, raw)"]));
  check("preinstall_only_original_seven_plus_genuine_ledger",all(prepare,['install = {**authority["products"], LEDGER: authority["ledger_raw"]}',"len(install) == 8","len(authority[\"products\"]) == 7",'regular_bytes(root, LEDGER) == authority["ledger_raw"]']));
  check("preinstall_observation_bound_in_intake",all(prepare,['compiler_observation_record(root, tmp, "before-installation")','"compiler_observation_record": compiler_capture']));
  check("postnative_fresh_all_three_observations",all(after,['measured_compiler(root, "after-native")','for phase in ("before-acquisition", "before-installation", "after-native")','"compiler_observations": compiler_captures']));
  check("postnative_new_authentication_before_acceptance",ordered(after,["a.authenticate_foundation(root, view)","validate_intake(root, tmp","validate_current_canonical(root, tmp","validate_full_imported(root, tmp","write_receipt(acceptance_path, result)"]));
  check("intake_rechecks_preinstall_raw_observation",fn(core,"validate_intake").includes('intake["compiler_observation_record"] == compiler_observation_record(root, tmp, "before-installation")'));
  check("preinstall_and_after_limits_unchanged",prepare.includes('elapsed <= 300')&&after.includes("time.monotonic() - started <= 300"));

  const provider=JSON.parse(textOf("original255-provider.json")),summary=JSON.parse(textOf("original255-collector-summary.json"));
  check("actual255_provider_identity",provider.total_count===1&&provider.artifacts.length===1&&provider.artifacts[0].id===17915427425&&provider.artifacts[0].size_in_bytes===1844315770&&provider.artifacts[0].digest==="sha256:c754aa0af821d5c1295fbba74c82dd461fee88f052a2b90b51b59909f80ff52e");
  check("actual255_source_run_identity",spec.parent.source_commit==="4e3cffb6b62d92540a233c72f9448bc95f1d2385"&&spec.parent.run_id===51957155062&&spec.parent.job_id===160641962551&&spec.parent.run_attempt===1);
  check("actual255_binding_identity",eq(spec.parent.binding,{bytes:18304,computed_git_blob:"aa900f367cb69c2121ebe58eecbfaf5e5f6375c1",sha256:"43dcab4316e3f95a7e8589420ecc9d9b24f1f1c11ecf3bd5cd7b80c596488227"}));
  check("actual255_collector_inventory",summary.copied_files===51&&summary.missing.length===28&&new Set(summary.missing).size===28&&eq(summary.binding,spec.parent.binding)&&eq(summary.missing,spec.parent.expected_missing)&&eq(summary.custody_errors,[])&&summary.original251_complete_zip_retained===true&&summary.current_parent_acquisition_count_known===true&&summary.current_parent_acquisitions===1);
  check("actual255_no_success_claim",summary.acceptance_claimed===false&&eq(summary.unverified_diagnostic_files,{}));
  check("retained251_historical_identity_separate",eq(spec.original251.artifact,oldSpec.parent.artifact)&&eq(spec.original251.binding,oldSpec.parent.binding)&&spec.original251.member==="original/original251.zip"&&spec.original251.provider_request_count===0&&spec.original251.exact_original239_prefix===oldSpec.original239_prefix);
  check("retained251_helpers_unchanged",spec.original251.selection_spec_git_blob===selected["foundation-parent-spec.json"].git_blob&&spec.original251.selector_git_blob===selected["fetch_foundation_parent.py"].git_blob&&spec.original251.authority_git_blob===selected["foundation_authority.py"].git_blob);
  check("old_and_new_spec_scopes_identical",eq(spec.scope,oldSpec.scope));
  check("outer_known_limits",eq(spec.limits,{download_wall_seconds:300,restore_wall_seconds:300,after_wall_seconds:300,collector_wall_seconds:300,single_selected_raw_bytes:33554432,total_selected_raw_bytes:67108864,chunk_bytes:1048576,compiler_timeout_seconds:30}));
  check("historical_scope_not_rebound",all(core,['SPEC = a.SPEC','CARRIER = g.CARRIER','a.SPEC_RAW == f.a.SPEC_RAW == g.a.SPEC_RAW'])&&all(fetch,['a, c, t, SPEC = original251.a, original251.c, original251.t, original251.SPEC','original251.select_raw_members']));
  const guard=fn(fetch,"require_carrier_spec"),bind=fn(fetch,"validate_outer_binding"),transport=fn(fetch,"retained_transport"),select=fn(fetch,"select_foundation"),network=fn(fetch,"_archive_response"),intake=fn(fetch,"main");
  check("outer_spec_current_guard",all(guard,["17915427425","1844315770","51957155062","160641962551",'retained["artifact"] == old["artifact"]','retained["binding"] == old["binding"]','retained["member"] == "original/original251.zip"']));
  check("outer_raw_binding_identity_before_parse",ordered(bind,["a._check_known(raw, p[\"binding\"]","c.parse_json(raw","a._binding_file_records(binding"]));
  check("outer_binding_exact_observed_inventory",all(bind,['binding["copied_files"] == len(files) == 51','binding["missing"] == p["expected_missing"]','binding["custody_errors"] == []','binding["unverified_diagnostic_files"] == {}','binding["unverified_diagnostic_count"] == 0']));
  check("outer_binding_preserved_original251_and_accounting",all(bind,['binding["original251_complete_zip_retained"] is True','binding["original251_artifact"] == SPEC["parent"]["artifact"]','binding["preserved_original_zip"] == CARRIER["original251"]["member"]','binding["current_parent_acquisitions"] == 1','binding["current_parent_acquisition_count_known"] is True','binding["native_acceptance_claimed_by_collector"] is False','binding["raw_json_reserialized"] is False']));
  check("outer_binding_missing_and_nested_pin_checks",all(bind,['all(name not in files for name in p["expected_missing"])','nested["bytes"] == SPEC["parent"]["artifact"]["bytes"]','nested["sha256"] == SPEC["parent"]["artifact"]["sha256"]']));
  const archiveIdentity=fn(fetch,"carrier_archive_identity");
  check("whole_outer_exact_stable_identity",all(archiveIdentity,["not stat.S_ISLNK(before.st_mode) and stat.S_ISREG(before.st_mode)",'before.st_size == expected["bytes"]',"os.O_RDONLY | os.O_NOFOLLOW","c._stable(os.fstat(fd)) == c._stable(before)","c._stable(path.lstat()) == c._stable(before)",'sha.hexdigest() == expected["sha256"]']));
  check("outer_all_names_sizes_bound",all(transport,['len(members) == parent["expected_total_files"] == 52','set(members) == set(binding["files"]) | {"artifact-bindings.json"}','members[name].file_size == pin["bytes"]']));
  check("outer_ambiguous_paths_rejected",all(transport,['info.orig_filename == info.filename','"\\0" not in info.filename','"\\\\" not in info.filename',"not info.flag_bits & 1","c._relative(name)","name not in seen","mode in (0, stat.S_IFDIR if info.is_dir() else stat.S_IFREG)",'"/".join(parts[:i]) not in members']));
  check("outer_binding_read_is_bounded",all(transport,['parent["binding"]["bytes"] <= 4 * 1024 * 1024','member.read(parent["binding"]["bytes"] + 1)']));
  check("inner_one_fixed_member_only",all(transport,['nested_name = CARRIER["original251"]["member"]',"with z.open(members[nested_name], \"r\") as member"])&&!transport.includes("extractall"));
  check("inner_fresh_exclusive_partial",all(transport,["for path in (retained251, partial):","not path.exists() and not path.is_symlink()","os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW"]));
  check("inner_stream_bound_fsync_before_rename",ordered(transport,["block = member.read(CHUNK)",'total <= nested_pin["bytes"]',"os.fsync(target.fileno())",'a._identity_pin(nested_identity, "Extracted251")',"partial.replace(retained251)"]));
  check("inner_after_revalidation_from_actual_bytes",all(transport,["nested_identity = original251.archive_identity(retained251, check_time)",'a._identity_pin(nested_identity, "Live retained251")','c.regular_bytes(tmp, binding_name) == binding_raw']));
  check("inner_outer_stats_remain_stable",all(transport,["c._stable(os.fstat(fd)) == c._stable(before)","c._stable(archive.lstat()) == c._stable(before)"]));
  check("outer_honest_member_rehash_qualification",all(transport,['"unselected_outer_members_individually_inflated_or_rehashed": False','"complete_outer_archive_retained": True']));
  check("only_immutable_old_data_selector_called",select.includes("original251.select_raw_members(retained251, view, remaining)")&&!fetch.includes("original251.main(")&&!fetch.includes("original251._archive_response("));
  const oldFields=select.match(/original_fields = \(([\s\S]*?)\)\n/)[1];
  check("historical_network_counters_not_copied",!oldFields.includes("acquisition")&&!oldFields.includes("request_count")&&all(select,['"original251_provider_acquisitions": 0','"old_original_provider_acquisitions": 0','"current_parent_acquisitions": 1','"acceptance_claimed": False']));
  check("only255_network_endpoint",network.includes('CARRIER["parent"]["artifact"]["archive_download_url"]')&&!network.includes('SPEC["parent"]["artifact"]["archive_download_url"]'));
  check("no_authorization_on_object_store_redirect",all(network,['headers={"Authorization": "Bearer " + token','urllib.request.Request(location, headers={"User-Agent": "p196-native2-data-intake"})','parsed.scheme == "https"',"parsed.username is None and parsed.password is None",'parsed.fragment == ""','parsed.port in (None, 443)']));
  check("one_archive_call_no_retry",((intake.match(/response = _archive_response\(token\)/g)||[]).length===1)&&!fetch.includes("urlretrieve("));
  check("strict_precompiler_precedes_network",ordered(intake,["require_preacquisition_compiler(root, tmp)","write_receipt(receipt_path, receipt)","response = _archive_response(token)"]));
  check("precompiler_gate_rechecks_actual_raw_streams",all(fn(fetch,"require_preacquisition_compiler"),['observation["status"] == "EXACT_COMPILER_VERSION_PASSED"','observation["stdout"] == {"path": stem + ".stdout", "record": c.record(stdout_raw)}','observation["stderr"] == {"path": stem + ".stderr", "record": c.record(stderr_raw)}','observation["returncode"] == 0','stdout_raw.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION']));
  check("all_own_intake_destinations_absent",all(intake,["archive, partial, retained251, retained251.with_name(retained251.name + \".partial\")","view, receipt_path, selection_path, tmp / runtime[\"binding_name\"]","not path.exists() and not path.is_symlink()"]));
  check("actual_provider_and_collector_metadata_checked_before_request",ordered(intake,["provider_raw =","summary_raw =","response = _archive_response(token)"]));
  check("attempt_accounting_saved_before_request",ordered(intake,['receipt["archive_endpoint_request_count"] = 1','receipt["current_parent_acquisitions"] = 1',"write_receipt(receipt_path, receipt)","response = _archive_response(token)"]));
  check("outer_identity_before_selection",ordered(intake,['total == parent["artifact"]["bytes"]','partial.replace(archive)','"status": "COMPLETE_ORIGINAL255_ZIP_AUTHENTICATED"',"selected = select_foundation("]));
  check("outer_failure_retains_custody_observations",all(intake,['"status": "FAILED_CLOSED"','"complete_outer_archive_present": archive.is_file() and not archive.is_symlink()','"partial_outer_archive_present": partial.is_file() and not partial.is_symlink()','"acceptance_claimed": False']));
  const acq=fn(core,"validate_acquisition");
  check("core_revalidates_outer_and_inner_fresh",all(acq,['g.retained_transport(archive, retained, remaining, materialize=False)','g.require_preacquisition_compiler(Path.cwd().resolve(strict=True), tmp)','download["transport"] == transport','selection["transport"] == transport']));
  check("core_never_retags_prior_counter_literals",all(acq,['selection["original251_selection"] == prior','selection["original251_provider_acquisitions"] == selection["old_original_provider_acquisitions"]','== selection["separate_capsule_acquisitions"] == 0','selection["current_parent_acquisitions"] == 1']));
  check("core_selected15_authority_matches_raw_references",all(acq,['selection["files"] == authority["records"]','selection["source_member_map"] == authority["compact_authority"]["source_member_map"]','raw251binding = authority["selected_data"]["authority/carrier-binding.json"]']));
  const accounting=fn(collect,"preserve_acquisition_accounting"),custody=fn(collect,"preserve_archive"),collection=fn(collect,"main"),streams=fn(collect,"preserve_compiler_observations");
  check("collector_unknown_until_real_receipt",all(collect,["CURRENT_ACQUISITIONS = None","CURRENT_ACQUISITIONS is not None"])&&all(accounting,['count = receipt["current_parent_acquisitions"]',"type(count) is int and count in (0, 1)","CURRENT_ACQUISITIONS = count"]));
  check("collector_raw_accounting_before_parsing",ordered(accounting,["target.write_bytes(raw)","FILES[name] = c.record(raw)","c.parse_json(raw"]));
  check("collector_current_counter255_old251zero",all(accounting,['receipt["schema"] == "p196-native2-original255-download-v1"','receipt["parent"] == CARRIER["parent"]','receipt["original251_provider_acquisitions"] == 0']));
  check("collector_raw_compiler_before_slow_archive",ordered(collection,["preserve_acquisition_accounting","preserve_compiler_observations","preserve_archive","preserve_selected","preserve_current"]));
  check("collector_all_three_binary_phases",all(streams,['("before-acquisition", "before-installation", "after-native")','(".stdout", ".stderr", ".json")','copy_small(TMP, RUNTIME + "-compiler-" + phase + extension)']));
  check("collector_failure_safe_link_precedes_hash",ordered(custody,["target = link_before_hash(archive, name)","g.carrier_archive_identity(target, remaining)","promote(target, name, identity, True)"]));
  check("collector_unverified_fallback_explicit",all(custody,["os.link(source, target, follow_symlinks=False)",'"status": "UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY"','"measured_sha256": None','"acceptance_claimed": False']));
  check("collector_partial_fallback_before_hash",ordered(custody,["target = link_before_hash(partial, name)","sha = hashlib.sha256()","block = stream.read(1024 * 1024)"]));
  check("collector_whole255_once_not_separate251_tree",all(custody,['output_path("original/original255.zip")','FILES["original/original255.zip"] = identity'])&&!custody.includes('output_path("original/original251.zip")'));
  check("collector_promote_only_verified_bytes",all(custody,['size == CARRIER["parent"]["artifact"]["bytes"]','sha.hexdigest() == CARRIER["parent"]["artifact"]["sha256"]',"UNVERIFIED.pop(diagnostic_name)"]));
  check("collector_all_receipts_selected_view_and_outer_binding",all(fn(collect,"preserve_current"),['copy_small(TMP, CARRIER["runtime"]["binding_name"])','"-selected-inputs.json", "-preparation.json", "-intake.json"','"-verification.json", "-verification.log", "-full-imported-audits.json"','"-after.json", "-acceptance.json", "-check-failure.json"']));
  check("collector_honest_nested_chain",all(collection,['"original255_complete_zip_retained": ARCHIVE_COMPLETE','"retained_original251_member_in_outer": CARRIER["original251"]["member"]','"selected_evidence_archive_chain": ["original/original255.zip", "original/original251.zip"]','"native_acceptance_claimed_by_collector": False']));
  check("collector_no_unbound_output",all(collection,['not set(FILES) & set(UNVERIFIED)','actual == set(FILES) | set(UNVERIFIED) | {"artifact-bindings.json"}']));

  const workflowPins=JSON.parse(workflow.match(/pins = (\{[\s\S]*?\n\s*\})\n\s*for name/)[1]);
  const expectedWorkflowPins={...helper,"restore_inputs.py":selected["restore_inputs.py"].git_blob,"Registry.json":selected["Registry.json"].git_blob};
  check("workflow_all17_source_pins",Object.keys(workflowPins).length===17&&eq(workflowPins,expectedWorkflowPins));
  check("workflow_source_gate_full_manifest_equality",all(workflow,['manifest == t.expected_manifest(pins["restore_inputs.py"], manifest["base_commit"])','manifest["helper_blobs"] == {name: pin for name, pin in pins.items()','t.require_application_target_pins()','t.require_bound_parent_spec()']));
  check("workflow_attempt1_before_intake",workflow.includes('assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'));
  check("workflow_strict_version_before_only_download",ordered(workflow,["preflight.py","Install the pinned Lean toolchain manager","restore_inputs.py check_compiler","fetch_original255.py\n","restore_inputs.py prepare_restore_admit","tools/verify.py --changed"]));
  check("workflow_single255_fetch_no_old_fetch_execution",(workflow.match(/timeout 300 python3 -B [^\n]*\/fetch_original255\.py/g)||[]).length===1&&!/python3 -B [^\n]*\/fetch_foundation_parent\.py/.test(workflow));
  check("workflow_real255_provider_pin",all(workflow,["17915427425","1844315770","c754aa0af821d5c1295fbba74c82dd461fee88f052a2b90b51b59909f80ff52e","4e3cffb6b62d92540a233c72f9448bc95f1d2385","51957155062","160641962551"]));
  check("workflow_native_limits_exact",all(workflow,["timeout-minutes: 60",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"',"ulimit -v 8388608","ulimit -t 1800","timeout 1800 python3 -B tools/verify.py"]));
  check("workflow_imported_and_restore_limits_exact",all(workflow,["ulimit -t 900","timeout 900 python3 -B","ulimit -t 300","timeout 300 python3 -B"]));
  const sparse=w=>w.match(/          sparse-checkout: \|\n([\s\S]*?)(?=      - name:)/)[1];
  check("workflow_sparse_seven_paths_unchanged",sparse(workflow)===sparse(oldOf("workflow.yml"))&&sparse(workflow).trim().split("\n").length===7);
  check("workflow_same_serial_non_cancelling_route",all(workflow,["cancel-in-progress: false","fetch-depth: 2","sparse-checkout-cone-mode: false","runs-on: ubuntu-latest"]));
  check("workflow_collect_and_upload_always",all(workflow,["Retain the complete original255 ZIP and all raw compiler and current evidence\n        if: always()","Upload complete original custody and native2 evidence\n        if: always()","compression-level: 0","include-hidden-files: true","if-no-files-found: error"]));
  check("workflow_no_semantic_scope_growth",all(workflow,['manifest["expected_new_builds"] == manifest["expected_first_replays"] == 2','manifest["expected_full_endpoints"] == 6 and manifest["expected_explicit_arguments"] == 51','manifest["expected_retained_products"] == 7 and manifest["expected_final_products"] == 21']));
  const preflight=textOf("preflight.py");
  check("preflight_same_five_path_and_null_base_protocol",all(preflight,["assert len(fresh_paths) == 3","assert len(exact_paths) == 5","assert changed == exact_paths",'comparison["base_commit"] = None','old_manifest == comparison and old_manifest["base_commit"] is None','t.regular_bytes(root, manifest["workflow_path"]) == t.regular_bytes(packet, "workflow.yml")']));
  check("preflight_dynamic_manifest_accepts_only_current54",preflight.includes("manifest == t.expected_manifest(core_blob, base)")&&!preflight.includes("len(manifest) == 52"));
  const APIs=[...new Set(["preflight.py","run_imported_audits.py","check.py"].flatMap(n=>[...textOf(n).matchAll(/\bt\.([A-Za-z_]\w*)/g)].map(m=>m[1])))].sort();
  const exports=new Set([...Object.keys(constants),...functions(core),"git_blob","record","parse_json","source_path","build_paths","require","c","a","f","g","SPEC","CARRIER","FOUNDATION","CURRENT_OWNER","HELPER_BLOBS"]);
  check("all29_companion_apis_unique",APIs.length===29);
  for(const name of APIs)check("current_companion_api_"+name,exports.has(name));
  check("two_full_source_pins_unchanged",eq(constants.APPLICATION_BLOBS,oldManifest.targets.reduce((o,r)=>(o[r.module]=r.git_blob,o),{})));
  check("six_arguments_exact",eq(constants.APPLICATION_AUDITS.map(e=>constants.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),[8,8,8,8,10,9]));
  const localName=p=>p.slice(constants.APPLICATION_PACKET.length+1);
  for(const row of constants.APPLICATION_SOURCE_INPUTS) {
    const body=textOf(localName(row.path));
    check("source_literal_pin_"+row.module,gitBlob(body)===row.git_blob&&utf8(body).length===row.bytes);
    check("source_import_closure_"+row.module,eq(body.split("\n").filter(l=>l.startsWith("import ")),constants.APPLICATION_IMPORTS[row.module].map(m=>"import "+m)));
    for(const endpoint of constants.APPLICATION_ENDPOINTS[row.module]) {
      const boundary=constants.APPLICATION_PUBLIC_TYPES[endpoint]+" := by";
      check("complete_source_boundary_"+endpoint,body.split(boundary).length===2);
    }
  }
  for(const row of constants.APPLICATION_IMPORTED_AUDIT_INPUTS) {
    const body=textOf(localName(row.path));
    check("imported_literal_pin_"+row.module,gitBlob(body)===row.git_blob&&utf8(body).length===row.bytes);
    check("full_imported_count_"+row.module,(body.match(/^example\b/gm)||[]).length===row.endpoints.length);
    row.endpoints.forEach((e,i)=>{
      const header=constants.APPLICATION_PUBLIC_TYPES[e].replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
      check("complete_imported_boundary_"+e,header===row.full_example_headers[i]&&body.split(header+" := by").length===2&&row.explicit_arguments[i]===constants.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]);
    });
  }
  check("only_foundation_old_import",eq(constants.APPLICATION_ACCEPTED_MODULES,["P196.Foundations.LychrelDigitSums"])&&manifest.expected_imported_modules===1);
  check("same_original239_raw_ledger_identity",manifest.original239_genuine_ledger.bytes===10148&&manifest.original239_genuine_ledger.computed_git_blob==="f96ff5093e88ba8a05c919b83bb1702bd4e8c43c");
  check("new_compiler_records_do_not_add_old_keys",fn(core,"validate_current_canonical")===fn(oldCore,"validate_current_canonical")&&manifest.original_proof_reexecution_allowed===false);
  check("core_cli_exact_three_modes",all(core,['sys.argv[1] in ("check_compiler", "prepare_restore_admit", "after")','if sys.argv[1] == "check_compiler":','elif sys.argv[1] == "prepare_restore_admit":']));

  const journal=JSON.parse(input.journal.body);
  check("journal_exact_saved_raw_identity",gitBlob(input.journal.body)===input.journal.git_blob&&input.journal.git_blob==="19cb0819d10a8195a7ad5ce573e98887f6095399");
  check("journal_full23_scope",journal.files.length===23&&new Set(journal.files.map(f=>f.path)).size===23&&eq(journal.files.map(f=>f.path).sort(),Object.keys(selected).sort()));
  const identity=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
  let stages=0,positions=0,unchanged=0,newFiles=0,changedFiles=0;
  for(const file of journal.files){
    check("inverse_file_before_identity_"+file.path,eq(identity(file.before),file.before_identity));
    check("inverse_file_after_identity_"+file.path,eq(identity(file.after),file.after_identity));
    check("inverse_file_independent_target_"+file.path,file.after===textOf(file.path));
    if(baseline[file.path])check("inverse_file_independent_baseline_"+file.path,file.before===oldOf(file.path));
    else check("inverse_new_file_empty_origin_"+file.path,file.before==="");
    let live=file.before;
    const statePins=[];
    for(const stage of file.stages){
      const p=stage.position_utf16;
      if(!Number.isSafeInteger(p)||p<0||p>live.length||
         live.slice(p,p+stage.remove.length)!==stage.remove||
         !eq(identity(live),stage.before_identity))throw new Error("Forward stage before differs: "+file.path+" #"+stage.ordinal);
      live=live.slice(0,p)+stage.insert+live.slice(p+stage.remove.length);
      if(!eq(identity(live),stage.after_identity))throw new Error("Forward stage after differs: "+file.path+" #"+stage.ordinal);
      statePins.push(stage.after_identity.computed_git_blob);
      stages++;positions++;
    }
    check("inverse_all_forward_stages_"+file.path,live===file.after,{stages:file.stages.length,intermediate_git_blobs:statePins});
    for(const stage of [...file.stages].reverse()){
      const p=stage.position_utf16;
      if(live.slice(p,p+stage.insert.length)!==stage.insert||
         !eq(identity(live),stage.after_identity))throw new Error("Reverse stage after differs: "+file.path+" #"+stage.ordinal);
      live=live.slice(0,p)+stage.remove+live.slice(p+stage.insert.length);
      if(!eq(identity(live),stage.before_identity))throw new Error("Reverse stage before differs: "+file.path+" #"+stage.ordinal);
    }
    check("inverse_all_reverse_stages_"+file.path,live===file.before);
    if(file.before===file.after){unchanged++;check("inverse_retained_no_stages_"+file.path,file.stages.length===0&&file.status==="BYTE_EXACT_RETAINED");}
    else if(file.before===""){newFiles++;check("inverse_new_creation_one_stage_"+file.path,file.stages.length===1&&file.status==="NEW_SOURCE_ONLY");}
    else changedFiles++;
  }
  check("whole_inverse_23_files_50_positions",stages===50&&positions===50&&unchanged===15&&changedFiles===4&&newFiles===4&&eq(journal.counts,{files:23,byte_exact:15,changed:4,new:4,stages:50,positions:50}));



  return {schema:"independent-original255-native2-source-review-v1",status:"SOURCE_CHECKS_PASSED",source_only:true,controller_or_native_execution:false,provider_or_archive_acquisition:false,ref_mutation:false,files:23,whole_inverse_stages:50,whole_inverse_positions:50,manifest_fields:54,companion_apis:29,new_modules:2,first_replays:2,full_endpoints:6,explicit_arguments:51,retained_products:7,final_products:21,count:checks.length,checks};
}
