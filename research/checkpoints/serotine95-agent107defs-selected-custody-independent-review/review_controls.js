function reviewDefsCustody(input, utilities) {
  const checks=[],check=(name,value)=>{checks.push({check:name,pass:!!value});if(!value)throw Error(name);};
  const hash=s=>utilities.sha256(utilities.utf8encode(s));
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const pin=(file,p,name)=>{check(name+" byte length",utilities.utf8encode(file.content).length===p.bytes);check(name+" SHA256",hash(file.content)===p.sha256);check(name+" Git identity",file.sha===p.git_blob_sha1);};
  const rebuild=(old,now,patches,label)=>{let s=old;patches.forEach((p,k)=>{check(label+" forward "+(k+1),s.slice(p.offset_in_current,p.offset_in_current+p.before.length)===p.before);s=s.slice(0,p.offset_in_current)+p.after+s.slice(p.offset_in_current+p.before.length);});check(label+" complete forward",s===now);[...patches].reverse().forEach((p,k)=>{check(label+" inverse "+(patches.length-k),s.slice(p.offset_in_current,p.offset_in_current+p.after.length)===p.after);s=s.slice(0,p.offset_in_current)+p.before+s.slice(p.offset_in_current+p.after.length);});check(label+" complete inverse",s===old);};
  const constant=(source,name)=>{
    const start=source.indexOf(name+" = {");
    check("Constant found "+name,start>=0);
    let begin=source.indexOf("{",start),depth=0,q=null,escape=false,end=-1;
    for(let j=begin;j<source.length;j++){const ch=source[j];if(q){if(escape)escape=false;else if(ch==="\\")escape=true;else if(ch===q)q=null;continue;}if(ch==='"'||ch==="'"){q=ch;continue;}if(ch==="{")depth++;else if(ch==="}"&&--depth===0){end=j+1;break;}}
    check("Constant balanced "+name,end>begin);
    return JSON.parse(source.slice(begin,end).replace(/\bFalse\b/g,"false").replace(/\bTrue\b/g,"true").replace(/\bNone\b/g,"null"));
  };
  const functionBody=(source,name)=>{
    const lines=source.split("\n"),rx=new RegExp("^( *)def "+name+"\\(");const starts=lines.map((s,j)=>({s,j,m:s.match(rx)})).filter(x=>x.m);
    check("Unique function "+name,starts.length===1);const hit=starts[0],indent=hit.m[1].length;let end=lines.length;
    for(let j=hit.j+1;j<lines.length;j++){if(lines[j].trim()&&!lines[j].trimStart().startsWith("#")&&lines[j].match(/^ */)[0].length<=indent){end=j;break;}}
    return lines.slice(hit.j,end).join("\n");
  };
  const d=input.delta,b=input.bindings,s=input.controller.content,w=input.workflow.content,h=input.hook.content;
  pin(input.controller,d.proposed_controls.controller,"Current controller");pin(input.hook,d.proposed_controls.hook,"Current hook");pin(input.workflow,d.proposed_controls.workflow,"Current workflow");
  pin(input.baseline_controller,d.baseline.controller,"Original controller");pin(input.baseline_hook,d.baseline.hook,"Original hook");pin(input.baseline_workflow,d.baseline.workflow,"Original workflow");
  check("Exact fourteen controller edits",d.controller_patches.length===14);check("Exact one hook edit",d.hook_patches.length===1);check("Exact eleven workflow edits",d.workflow_patches.length===11);
  rebuild(input.baseline_controller.content,s,d.controller_patches,"Controller");rebuild(input.baseline_hook.content,h,d.hook_patches,"Hook");rebuild(input.baseline_workflow.content,w,d.workflow_patches,"Workflow");
  const protectedFunctions=[];
  for(const p of d.protected_function_spans){const before=functionBody(input.baseline_controller.content,p.name),after=functionBody(s,p.name);check("Unchanged protected function "+p.name,before===after);protectedFunctions.push({name:p.name,bytes:utilities.utf8encode(after).length,sha256:hash(after),unchanged:true});}
  check("Twenty-four protected functions",protectedFunctions.length===24);
  const original=constant(s,"ORIGINAL"),selected=constant(s,"SELECTED_MEMBERS"),defs=constant(s,"EXPECTED_DEFS"),prior=constant(s,"PRIOR_FULL92_ACCEPTANCE");
  check("Exact original identity",equal(original,b.original)&&equal(original,input.request.original));
  check("Exactly six selected member constants",Object.keys(selected).length===6&&equal(selected,b.selected_members)&&equal(selected,d.executable_layout_change.selected_members));
  check("Selected member total",Object.values(selected).reduce((t,x)=>t+x.bytes,0)===1371993&&b.selected_bytes===1371993);
  check("Exact Defs record",equal(defs,b.global2_original_record));
  check("Separate prior acceptance exact",equal(prior,b.separate_prior_full92));
  check("Original prior binding copied verbatim",input.prior_copy.content===input.prior_original.content);
  const pb=JSON.parse(input.prior_copy.content),pm=pb.selected_missing_modules.find(x=>x.module===defs.module);
  check("Prior full92 module source matches",pm.source.sha256===defs.source_sha256&&pm.report_source_sha256===defs.source_sha256&&pm.source_hash_matches===true);
  check("Prior full92 accepted key matches",pm.accepted_key===defs.computed_kernel_key&&prior.accepted_module_key===pm.accepted_key);
  check("Prior full92 object metadata matches",pm.retained_original_object_sha256===defs.olean_sha256);
  check("Prior report reused exactly",equal(prior.original_full_report,pb.original_full_report));
  check("Original full92 overall failure retained",prior.original_full_report.overall_run_conclusion==="failure"&&prior.original_full_report.original_verify_job_conclusion==="success");
  check("Original freshness not invented",prior.per_module_original_fresh_or_reused==="not individually recorded");
  pin(input.manifest_file,b.metadata_files["manifest.json"],"Original manifest");
  pin(input.report_file,b.metadata_files["verification.json"],"Original verification report");
  pin(input.ledger_binding_file,b.metadata_files["native_replay_ledger_binding.json"],"Original ledger binding");
  const m=input.manifest,r=input.report,lb=input.ledger_binding;
  check("Original manifest module count",m.module_count===167&&m.modules.length===167);
  const uniqueModules=new Set(m.modules.map(x=>x.module));check("Unique original module rows",uniqueModules.size===167);
  const found=m.modules.find(x=>x.module===defs.module);check("Manifest exact Defs row",equal(found,defs));
  check("Current Global2 unselected status retained",defs.selected_by_report===false&&defs.current_gate_kernel_acceptance===false&&defs.reported_kernel_key===null&&defs.fresh_replay_status==="not_claimed"&&defs.verification_status==="present_unselected_cache_object");
  const files=m.modules.flatMap(x=>x.files);check("Exactly501 manifest files",files.length===501);check("Unique manifest paths",new Set(files.map(x=>x.path)).size===501);
  check("All manifest sizes bounded",files.every(x=>Number.isSafeInteger(x.bytes)&&x.bytes>=0&&x.bytes<=64*1024**2));
  check("All manifest SHA256 pins valid",files.every(x=>/^[a-f0-9]{64}$/.test(x.sha256)));
  const total=files.reduce((t,x)=>t+x.bytes,0);check("Exact manifest aggregate",total===85964045);check("Manifest aggregate below retained expanded cap",total<256*1024**2);
  check("Known metadata added remains below cap",total+selected["manifest.json"].bytes+selected["verification.json"].bytes+selected["native_replay_ledger_binding.json"].bytes<256*1024**2);
  check("Actual whole directory still unobserved",d.executable_layout_change.runner_directory_total_bytes===null&&input.operations.payload_downloads===0);
  check("Original manifest run/head",m.source_commit===original.head_sha&&m.github_sha===original.head_sha&&m.report_source_commit===original.head_sha&&String(m.run_id)===String(original.run_id)&&String(m.run_attempt)==="1");
  check("Original complete closure flags",m.gate_status==="passed"&&m.source_closure_complete===true&&m.object_closure_complete===true&&m.missing_sources.length===0&&m.missing_objects.length===0);
  check("Manifest/report source/toolchain",r.source_commit===original.head_sha&&r.status==="passed"&&r.toolchain===m.toolchain&&m.toolchain===prior.toolchain);
  check("Manifest/report whole hash",hash(input.report_file.content)===m.report_sha256);
  check("Defs absent from new Global2 roots",!r.requested_build_modules.includes(defs.module));
  check("Defs absent from current Global2 accepted module keys",!(defs.module in r.phases.kernel_replay.accepted_module_keys));
  check("Defs source report exact",r.source_modules_sha256[defs.module]===defs.source_sha256);
  check("Exactly seven Global2 selected keys",Object.keys(r.phases.kernel_replay.accepted_module_keys).length===7);
  check("Original ledger binding exact",lb.status==="EXACT_OFFICIAL_LEDGER_COPY"&&lb.source_commit===original.head_sha&&String(lb.run_id)===String(original.run_id)&&lb.report_sha256===m.report_sha256&&lb.accepted_selected_modules===7&&lb.entries_created_or_modified===false);
  check("Manifest verifier identity matches prior",m.verification_script_sha256===prior.original_full_report.script_sha256&&m.source_parser_sha256===prior.original_full_report.support_sha256["lean_source.py"]);
  check("Manifest compiler identity matches prior",m.compiler_version_from_report===prior.original_full_report.compiler_version);
  check("Unbound request stays unbound",input.request.status==="UNFROZEN"&&input.request.root_control_review===null&&input.request.expected_activation_parent_sha===null);
  check("Request control pins",input.request.controller_sha256===hash(s)&&input.request.hook_sha256===hash(h)&&input.request.workflow_sha256===hash(w));
  check("Request execution scope",input.request.proof_native_commands===0&&input.request.artifact_download_attempts===1&&input.request.publish_mode==="expected-head-nonforce-single-ref");
  for(const [label,needle] of [
    ["Expanded directory cap retained","MAX_TOTAL=256*1024**2"],
    ["Directory count cap2048","MAX_MEMBERS=2048"],
    ["Archive cap64MiB","MAX_ARCHIVE=64*1024**2"],
    ["Member cap64MiB","MAX_MEMBER=64*1024**2"],
    ["Carrier cap280","MAX_FILES=280"],
    ["API response cap16MiB","MAX_API=16*1024**2"],
    ["Original chunk size2MiB","CHUNK=2*1024**2"],
    ["Archival budget1200","BUDGET=1200"],
    ["Single download guard",'need(self.receipt["artifact_download_attempts"]==0,"DUPLICATE_ARTIFACT_DOWNLOAD")'],
    ["Actual archive size/hash guard",'total==ORIGINAL["artifact_bytes"] and digest.hexdigest()==ORIGINAL["artifact_sha256"]'],
    ["Complete safe-directory validation","validate_infos(infos)"],
    ["Six pinned paths required",'need(set(SELECTED_MEMBERS).issubset(by_path),"SELECTED_ORIGINAL_MEMBER_MISSING")'],
    ["Only selected loop opens members",'for path,info in sorted(selected.items()):'],
    ["Selected CRC",'need((binascii.crc32(data)&0xffffffff)==info.CRC,"ZIP_MEMBER_CRC_MISMATCH")'],
    ["Selected SHA check",'and sha(data)==SELECTED_MEMBERS[path]["sha256"],"SELECTED_ORIGINAL_MEMBER_PIN_MISMATCH")'],
    ["All501 manifest directory checks",'need(len(module_pins)==501,"ORIGINAL_MODULE_PIN_COUNT")'],
    ["Actual original-key calculation",'key.update(data_by_path[object_path])\n        key.update(data_by_path[trace_path])'],
    ["Honest whole-member CRC status",'"all_original_member_crc_and_sha256_verified":False'],
    ["Honest selected verification status",'"selected_member_crc_and_sha256_verified":True'],
    ["Honest unread other members",'"unselected_member_data_read":False'],
    ["Whole ZIP preserved",'"all_original_zip_bytes_preserved":True'],
    ["Ledger not separately exported",'"original_global2_ledger_bytes_individually_exported":False'],
    ["No fresh Global2 proof claim",'"global2_fresh_acceptance":False,"fresh_native_execution":0'],
    ["No mathematical acceptance claim",'"mathematical_acceptance":None'],
    ["Exact two-path activation",'need({p["filename"] for p in files}=={REQUEST_PATH,WORKFLOW} and len(files)==2,"ACTIVATION_DIFF_NOT_FROZEN")'],
    ["One real activation parent",'[self.request["expected_activation_parent_sha"]]'],
    ["Attempt1 only",'need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","ARCHIVAL_RETRY_NOT_AUTHORIZED")'],
    ["Known controls pinned",'need(sha(path.read_bytes())==self.request[key],"CONTROL_IDENTITY_MISMATCH_"+key)'],
    ["Unauthenticated storage request",'need(not request.has_header("Authorization"),"STORAGE_AUTHORIZATION_FORBIDDEN")'],
    ["Nonforce command guard",'"FORCED_OR_UNGUARDED_PUSH_FORBIDDEN"'],
    ["Expected head re-read",'"REF_MOVED_OR_RETIRED_BEFORE_PUSH"'],
    ["Actual hook receipt required",'"EXPECTED_HEAD_HOOK_NOT_EXECUTED"'],
    ["Published ref readback",'"PUBLISHED_REF_READBACK_MISMATCH"'],
    ["No alternate push route",'"FAILED_NO_ALTERNATIVE_ROUTE"']
  ])check(label,s.includes(needle));
  check("ZIP reader invoked exactly once for selected member data",(s.match(/archive\.open\(info,"r"\)/g)||[]).length===1);
  check("No extractall/native/cache command",!/\bextractall\b|\[\s*["'](?:lean|lake|lean4checker)["']/.test(s));
  check("Subprocess remains exact git wrapper",(s.match(/subprocess\.run/g)||[]).length===1&&s.includes('subprocess.run(["git","-C",str(ROOT),*args]'));
  check("Original packaging exports exact key formula",input.original_package.content.includes("key = hashlib.sha256(toolchain.encode())")&&input.original_package.content.includes("key.update(exported_trace.read_bytes())"));
  check("Original workflow copies real ledger",input.original_workflow.content.includes('target=output/"kernel-replay-ok.json"')&&input.original_workflow.content.includes("shutil.copyfile(source,target)"));
  check("Original ancillary exporter binds real ledger",input.original_ancillary.content.includes('output / "kernel-replay-ok.json"')&&input.original_ancillary.content.includes('binding["ledger_sha256"]'));
  const obs=input.observations;check("Saved original run identity",obs.original_run.id===original.run_id&&obs.original_run.head_sha===original.head_sha&&obs.original_run.conclusion==="success");
  check("Saved original job identity",obs.original_jobs.jobs.some(j=>j.id===original.job_id&&j.run_id===original.run_id&&j.conclusion==="success"));
  check("Saved original artifact identity",obs.selected_original_artifact.id===original.artifact_id&&obs.selected_original_artifact.size_in_bytes===original.artifact_bytes&&obs.selected_original_artifact.digest==="sha256:"+original.artifact_sha256);
  check("Actual ZIP payload not represented as observed",input.operations.payload_downloads===0&&b.original_zip_git_blob===null&&b.raw_object_carrier===null&&b.new_proof_acceptance===null);
  check("Workflow permission scope",w.includes("  contents: write\n  actions: read")&&!w.includes("actions: write"));
  check("Workflow exact dedicated branch",w.includes("- "+input.request.branch));
  check("Workflow request-only trigger",w.includes("- "+input.prefix+"/REQUEST.json"));
  check("No stored checkout credential",w.includes("persist-credentials: false"));
  check("Self-test then archival run",w.indexOf(" --self-test")<w.indexOf(" --run"));
  check("Both incomplete/complete transport exports retained",w.includes("serotine95-original-carrier-failure-")&&w.includes("steps.export.outputs.carrier_commit_sha")&&w.includes("PARTIAL_BLOBS.json"));
  check("Current74 workflow identities reuse genuine review",input.workflow_scope.status==="PASS"&&input.workflow_scope.current_workflow_count===74&&input.workflow_scope.exact_original_blob_matches===74);
  check("No other push branch matches",input.workflow_scope.other_matching_workflows.length===0&&input.workflow_scope.rows.every(x=>!x.push||(x.branch_patterns.every(p=>!/[*!?[\]]/.test(p))&&!x.branch_patterns.includes(input.request.branch))));
  check("Only inactive metadata Serotine95 workflow at base",input.workflow_scope.gate_preflight_series95_inventory.length===1&&input.workflow_scope.gate_preflight_series95_inventory[0].path===".github/workflows/research-serotine95-metadata.yml");
  check("Inactive metadata workflow pinned",hash(input.inactive_metadata.content)==="f27d485f791daf432b5fbc65e3069a34bd0287feef3be8b8fcd27c9e679a9ff1");
  check("No native or original validator in review",Object.values(input.operations).every(x=>x===0));
  return {status:"INDEPENDENT_CONTROL_PASS_TRANSPORT_PENDING",checks_passed:checks.length,checks_failed:0,blockers:[],checks,protected_function_checks:protectedFunctions,aggregate:{manifest_modules:167,manifest_files:501,manifest_bytes:total,selected_members:6,selected_bytes:1371993,expanded_cap:268435456,actual_directory_bytes:null,actual_zip_bytes_observed:null,declared_original_zip_bytes:29647480},scope:{native_commands:0,artifact_downloads_authorized_for_future_runner:1,original_byte_custody_performed:false},workflow_scope:input.workflow_scope};
}
