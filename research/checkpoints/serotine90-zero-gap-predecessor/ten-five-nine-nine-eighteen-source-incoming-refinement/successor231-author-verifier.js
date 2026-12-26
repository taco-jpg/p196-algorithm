
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function imports(s){return [...s.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
function splitHeader(header){
 const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);if(!lead)throw Error("not theorem");
 const names=[];let i=lead[0].length;
 while(i<header.length){
  while(/\s/.test(header[i]||""))i++;
  if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim(),binder_prefix:header.slice(0,i)};
  if(header[i]!=="(")throw Error("unexpected binder at "+i+" "+header.slice(i,i+40));
  let start=++i,depth=1;
  for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
  if(depth)throw Error("unbalanced binder");
  const body=header.slice(start,i-1),colon=body.indexOf(":");if(colon<1)throw Error("binder type");
  names.push(...body.slice(0,colon).trim().split(/\s+/));
 }
 throw Error("no result");
}
function epModule(e,a){return e.module||((e.name||"").includes(".")?e.name.slice(0,e.name.lastIndexOf(".")):a.module);}
function endpointsFor(a,module){
 return (a.endpoints||a.public_endpoints||[]).filter(e=>epModule(e,a)===module).map(e=>{
  const header=e.full_public_type||e.header;
  const p=splitHeader(header),count=e.explicit_argument_count??e.arity??(typeof e.explicit_arguments==="number"?e.explicit_arguments:undefined);
  const suppliedArgs=e.argument_order||e.args||(Array.isArray(e.explicit_arguments)?e.explicit_arguments:undefined);
  if(count!==undefined&&count!==p.args.length)throw Error("API count "+p.name);
  if(suppliedArgs&&JSON.stringify(suppliedArgs)!==JSON.stringify(p.args))throw Error("API args "+p.name);
  return {name:p.name,qualified:module+"."+p.name,header,args:p.args,arity:p.args.length,result:p.result};
 });
}
function statement(s,name){
 const mark="theorem "+name;const start=s.indexOf(mark),end=s.indexOf(" := by",start);if(start<0||end<0)throw Error(name);
 return s.slice(start,end);
}
function containsLiteral(v,s){if(typeof v==="string")return v===s; if(Array.isArray(v))return v.some(x=>containsLiteral(x,s));if(v&&typeof v==="object")return Object.values(v).some(x=>containsLiteral(x,s));return false;}
function topDecl(s,n){
 const m=new RegExp("^(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive) "+n+"\\b","m").exec(s);
 if(!m)throw Error("missing declaration "+n);
 const r=s.slice(m.index),e=/\n(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive|#print|#check|end)\b/.exec(r);
 return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();
}

function pyConstants(src){
  const out={},matches=[...src.matchAll(/^(APPLICATION_[A-Z_]+) = /gm)];
  for(let i=0;i<matches.length;i++){const m=matches[i],end=i+1<matches.length?matches[i+1].index:src.length;out[m[1]]=JSON.parse(src.slice(m.index+m[0].length,end).trim());}
  return out;
}
function coreExports(core,constants){
  const names=new Set(Object.keys(constants));
  for(const m of core.matchAll(/^(?:def ([A-Za-z_]\w*)\(|([A-Za-z_]\w*) =)/gm))names.add(m[1]||m[2]);
  for(const m of core.matchAll(/for _name in \(([\s\S]*?)\):\n[ ]+globals\(\)\[_name\]/g))
    for(const n of m[1].matchAll(/"([^"]+)"/g))names.add(n[1]);
  return names;
}
function reviewOriginal231Successor(input) {
  const checks = [];
  const ok = (name, condition, evidence = null) => {
    if (!condition) throw new Error(name);
    checks.push({name, passed:true, evidence});
  };
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const structural = value => Array.isArray(value) ? value.map(structural) :
    value && typeof value === "object" ? Object.fromEntries(Object.keys(value).sort().map(k=>[k,structural(value[k])])) : value;
  const deep = (a,b) => eq(structural(a),structural(b));
  const fn = (s,n) => {
    const re = new RegExp("^def "+n+"\\(", "m"), m = re.exec(s);
    if(!m) throw Error("Missing function "+n);
    const rest=s.slice(m.index), next=/\n(?:def |class |if __name__)/.exec(rest);
    return next ? rest.slice(0,next.index+1) : rest;
  };
  const definitions = s => [...s.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]);
  const inv=input.inverse, files=Object.fromEntries(inv.files.map(f=>[f.name,f]));
  const body = n => files[n].selected, before = n => files[n].baseline;
  const pin = n => gitBlob(body(n));
  ok("exact_twelve_files", Object.keys(files).length===12 && inv.summary.files===12);
  let stages=0, positions=0;
  for(const f of inv.files) {
    ok("baseline_identity:"+f.name, gitBlob(f.baseline)===f.before_git_blob && utf8(f.baseline).length===f.before_utf8_bytes);
    let s=f.baseline;
    for(const st of f.stages) {
      ok("stage_before:"+f.name+":"+st.label,gitBlob(s)===st.before_git_blob);
      const found=[];let off=0;while((off=s.indexOf(st.before,off))!==-1){found.push(off);off+=st.before.length;}
      ok("stage_positions:"+f.name+":"+st.label,eq(found,st.positions)&&found.length===st.occurrences);
      for(const p of [...found].reverse())s=s.slice(0,p)+st.after+s.slice(p+st.before.length);
      ok("stage_after:"+f.name+":"+st.label,gitBlob(s)===st.after_git_blob);
      stages++;positions+=found.length;
    }
    ok("complete_forward:"+f.name,s===f.selected&&gitBlob(s)===f.after_git_blob&&utf8(s).length===f.after_utf8_bytes);
    for(const st of [...f.stages].reverse()){
      const delta=st.after.length-st.before.length;
      const ps=st.positions.map((p,i)=>p+i*delta);
      for(const p of [...ps].reverse()){
        if(s.slice(p,p+st.after.length)!==st.after)throw Error("Inverse literal "+f.name+":"+st.label);
        s=s.slice(0,p)+st.before+s.slice(p+st.after.length);
      }
      if(gitBlob(s)!==st.before_git_blob)throw Error("Inverse hash "+f.name+":"+st.label);
    }
    ok("complete_inverse:"+f.name,s===f.baseline);
  }
  ok("all_stage_counts",stages===51&&positions===56&&stages===inv.summary.stages&&positions===inv.summary.positions,{stages,positions});
  for(const n of ["target_constants.py","registry.json","run_imported_audits.py"])
    ok("unchanged_mathematical_target_layer:"+n,body(n)===before(n)&&files[n].stages.length===0);
  const m=JSON.parse(body("candidate-inputs.json")), om=JSON.parse(before("candidate-inputs.json"));
  ok("manifest_only_current_self_pin",deep(m,{...om,restorer_source_git_blob:pin("restore_inputs.py")})&&Object.keys(m).length===39&&m.base_commit===null);
  ok("all_targets_and_complete_types_retained",m.targets.length===18&&m.endpoints.length===29&&Object.values(m.audit_explicit_argument_counts).reduce((a,b)=>a+b,0)===321&&m.imported_audit_inputs.length===18);
  ok("all_current_custody_counts_retained",m.expected_restored_project_modules===45&&m.expected_imported_project_modules===3&&m.expected_original_product_count===315&&m.expected_installed_file_count===316&&m.ownership_files.length===24);
  const current=body("restore_inputs.py"), previous=before("restore_inputs.py");
  const oldCoreNames=definitions(previous);
  for(const n of oldCoreNames.filter(n=>n!=="main"))ok("exact_current_CORE_function:"+n,fn(current,n)===fn(previous,n));
  ok("CORE_main_only_three_literal_stages",files["restore_inputs.py"].stages.length===3&&files["restore_inputs.py"].stages.every(s=>s.occurrences===1));
  ok("exact_deeper_CLI_directory",current.includes('APPLICATION_RUNTIME + "-compiled231-carrier-donor"')&&current.includes('"original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211"'));
  ok("single_live_context_remains",current.includes('verified_context["current"].main is main')&&current.includes('validated = verified_context["validated"]')&&current.includes('No serialized validation cache')===previous.includes('No serialized validation cache'));
  const a=body("admit_compiled223.py"), oa=before("admit_compiled223.py");
  const start=a.indexOf("SPEC = json.loads(r'''")+"SPEC = json.loads(r'''".length;
  const spec=JSON.parse(a.slice(start,a.indexOf("''')",start))), oldSpec=JSON.parse(before("compiled223-admission-spec.json"));
  ok("full_embedded_and_external_spec_equal",deep(spec,JSON.parse(body("compiled223-admission-spec.json"))));
  for(const k of ["original223","original218","original215","original211","original208","historical_core","historical215_admission","reader_authority","original_fixed_files","modules","original_modules","original_source_blobs","current_source_blobs","imports","current_imports","source_repairs","selected_modules","selected_product_paths","rejected_partial_product_paths","missing_original_products","missing_original_receipts","accepted_scope","historical223_scope","continuation_scope","resources"])
    ok("unchanged_historical_or_target_spec:"+k,deep(spec[k],oldSpec[k]));
  ok("current_core_exact_dependency_binding",spec.current_core.git_blob===pin("restore_inputs.py")&&spec.current_core.target_git_blob===pin("target_constants.py")&&spec.current_core.registry_git_blob===pin("registry.json"));
  const p=spec.future_carrier, original=spec.original231, artifact=input.provider.artifacts.artifacts[0];
  ok("exact_outer231_source_tree_base",p.source_commit==="4b0f59162f32f1c4a60604573d4a81b6cb100675"&&p.source_tree==="49ba990b161b9419ab7326eefadfed5870069104"&&p.base_commit==="a7e0321635c1bd8fb0244f1de06334f34c2e72e5");
  ok("exact_outer231_provider",deep(p.artifact,{id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,sha256:artifact.digest.slice(7)})&&p.run_id===51926415481&&p.job_id===160545310905&&p.run_attempt===1);
  ok("exact_future_descriptor_only_directory_added",deep(p,{...original,directory_name:spec.runtime+"-compiled231-carrier-donor"}));
  ok("outer_binding_and_450_missing",deep(p.raw_receipt_pins,input.receipts.pins)&&deep(p.binding_pin,input.receipts.pins["artifact-bindings.json"])&&p.expected_bound_payloads===input.collector.copied_files&&p.expected_bound_payloads===21211&&deep(p.expected_missing,input.collector.missing)&&p.expected_missing.length===450&&deep(p.expected_custody_errors,[]));
  ok("outer_missing441_products_and9_receipts",p.expected_missing.filter(n=>n.startsWith("lean/.lake/build/")).length===441&&p.expected_missing.filter(n=>!n.startsWith("lean/.lake/build/")).length===9);
  ok("exact_failure403_known_identity",gitBlob(input.failure_text)==="62a389adb6e80ba7e332927202419bec124bf32d"&&utf8(input.failure_text).length===403&&deep(JSON.parse(input.failure_text),p.expected_failure));
  ok("failed231_has_no_native_authority",p.native_acceptance===false&&p.native_outcomes_required===false&&p.expected_failure.mode==="prepare_restore_admit"&&a.includes("No failed231 product, ledger, replay key or acceptance is admitted."));
  for(const key of ["original218_view","original215_view","original211_view","original208_view"])
    ok("deeper_exact_view:"+key,p[key]===p.original223_view+spec.original223[key]);
  const preserved=fn(oa,"read_future_carrier").replace("def read_future_carrier(","def read_original223_carrier(").replace('t, p = reader, SPEC["future_carrier"]','t, p = reader, SPEC["original223"]');
  ok("original223_reader_exact_two_literal_changes",fn(a,"read_original223_carrier")===preserved);
  const changed=new Set(["require_bound_admission","read_future_carrier","validate_original223_report","validate_original223"]);
  for(const n of definitions(oa).filter(n=>!changed.has(n)))ok("exact_admission_function:"+n,fn(a,n)===fn(oa,n));
  const outer=fn(a,"read_future_carrier");
  ok("outer_complete_binding_and_failure_before_nested_read",outer.indexOf("_read_bound_directory(")<outer.indexOf("nested = read_original223_carrier(")&&outer.indexOf('failure == p["expected_failure"]')<outer.indexOf("nested = read_original223_carrier("));
  ok("outer_subtree_exact_inventory",outer.includes('== {prefix + name for name in nested["binding"]["files"]}')&&outer.includes('binding["files"][prefix + name] == pin')&&outer.includes('"directory"')&&outer.includes('"carrier_raw_binding": raw'));
  ok("outer_reader_performs_no_install_build_replay",!/\b(?:install_exact|subprocess|Popen|requests|urlopen)\b/.test(outer));
  ok("historical231_fixed_source_pins",Object.keys(spec.original231_fixed_files).length===31&&Object.entries(files).filter(([n])=>n!=="candidate-inputs.json").every(([n,f])=>spec.original231_fixed_files[spec.packet+"/"+n]===f.before_git_blob));
  ok("none_of_three_prior_pending_keys_fabricated",Object.keys(spec.report_review.original_pending_module_keys).length===3&&Object.values(spec.report_review.original_pending_module_keys).every(x=>x===null)&&Object.keys(spec.report_review.selected_product_records).length===21&&Object.values(spec.report_review.selected_product_records).every(x=>x===null));
  ok("recovered_raw223_identity",gitBlob(input.report223_text)==="ed218cf939dc601c3ec840ef2ee68fa2f8555072"&&utf8(input.report223_text).length===831884);
  const report=JSON.parse(input.report223_text),projection={};for(const k of ["schema","status","source_commit","mode","base","toolchain","verification_script_sha256","verification_support_sha256","allowed_axioms","requested_build_modules","requested_audit_projects","phases","errors"])projection[k]=report[k];projection.endpoint_audits=report.endpoint_audits||{};
  ok("full_recovered_report_projection",deep(projection,spec.report_review.observed_projection)&&deep(report.phases.build,oldSpec.report_review.known_build_phase));
  ok("honest_root_recovery_chronology",spec.report_review.full_raw_body_reviewed===true&&spec.report_review.review_git_blob==="fadb5f2ea23cecdc306d901019893a77a2aeee5d"&&a.includes('"full_raw_body_first_read_during_required_carrier_intake": False')&&a.includes('report_projection(report) == reviewed["observed_projection"]'));
  const resume=body("resume_compiled223.py"),oldResume=before("resume_compiled223.py");
  for(const n of definitions(oldResume).filter(n=>n!=="expected_preparation"))ok("exact_resume_function:"+n,fn(resume,n)===fn(oldResume,n));
  ok("resume_three_exact_changes",files["resume_compiled223.py"].stages.length===3&&resume.includes('"restore_inputs.py": "'+pin("restore_inputs.py")+'"')&&resume.includes('"admit_compiled223.py": "'+pin("admit_compiled223.py")+'"'));
  ok("correct_current_receipt_view",fn(resume,"expected_preparation").includes('"logical208_view": a.SPEC["future_carrier"]["original208_view"]'));
  ok("both_after_phase_entry_points_unchanged",resume.includes("after_native=mode == \"after\"")&&resume.includes("after_native=after")&&fn(a,"check_current_restore")===fn(oa,"check_current_restore"));
  ok("checker_predicates_unmodified",files["check.py"].stages.length===3&&files["check.py"].stages.slice(1).every(s=>s.label.includes("carrier")||s.label.includes("chronology")));
  const pre=body("preflight.py");
  ok("preflight_all_four_current_pin_comparisons",pre.includes('for name, blob in t.CONTINUATION_PRODUCER["fixed_source_files"].items():\n    assert git("hash-object", name) == blob, name'));
  ok("preflight_correct_admission_resume",pre.includes('"admit_compiled223.py": "'+pin("admit_compiled223.py")+'"')&&pre.includes('"resume_compiled223.py": "'+pin("resume_compiled223.py")+'"'));
  const wf=body("workflow.yml"),patterns=wf.split("\n").filter(l=>l.startsWith("            /")||l==="            **/AGENTS.md").map(l=>l.trim());
  ok("exact23_sparse_patterns",deep(patterns,input.closure.patterns)&&patterns.length===23);
  const covers=(path,list)=>list.some(p=>p==="**/AGENTS.md"?(path==="AGENTS.md"||path.endsWith("/AGENTS.md")):p.endsWith("/")?path.startsWith(p.slice(1)):path===p.slice(1));
  const paths=input.closure.required_concrete_paths,missingOld=paths.filter(p=>!covers(p,input.closure.regression.old_patterns));
  ok("all163_expanded_paths_covered",paths.length===163&&new Set(paths).size===163&&paths.every(p=>covers(p,patterns)));
  ok("exact_three_regression_omissions",missingOld.length===3&&deep(missingOld,input.closure.regression.old_omitted_paths)&&deep(missingOld,[...Object.keys(p.historical_sparse_checkout_omissions)].sort()));
  ok("no_extra_sparse_widening",patterns.filter(s=>!input.closure.regression.old_patterns.includes(s)).length===3&&input.closure.regression.old_patterns.every(s=>patterns.includes(s)));
  ok("four_current_files_preflight_before_download",wf.indexOf("Check exact source additions")<wf.indexOf("Download one exact original231")&&wf.indexOf("Pin exact eighteen-target")<wf.indexOf("Download one exact original231"));
  ok("single_new231_download",wf.split("uses: actions/download-artifact@v4").length===2&&wf.includes("(17904017415,51926415481,160545310905,1)")&&!wf.includes("(17901211101,51917189506,160515730305,1)")&&wf.includes("-compiled231-carrier-donor"));
  ok("workflow_exact_selected_body_pins",["preflight.py","check.py","collect_evidence.py","run_imported_audits.py","admit_compiled223.py","resume_compiled223.py"].every(n=>wf.includes('"'+n+'":"'+pin(n)+'"'))&&wf.includes("'"+pin("compiled223-admission-spec.json")+"'"));
  ok("unchanged_checkout_parent_depth_and_branch",wf.includes("fetch-depth: 2")&&wf.includes("sparse-checkout-cone-mode: false")&&wf.includes("branches: [research/serotine90-zero-gap-predecessor-20261224]")&&pre.includes('git("rev-parse", "HEAD^")'));
  ok("unchanged_resource_commands",["timeout-minutes: 60",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"',"ulimit -v 8388608","ulimit -t 300","timeout 300 python3 -B","ulimit -t 1800","timeout 1800 python3 -B tools/verify.py","ulimit -t 900","timeout 900 python3 -B"].every(x=>wf.split(x).length===before("workflow.yml").split(x).length));
  const collector=body("collect_evidence.py");
  ok("one_whole_outer231_copy",collector.includes('carrier_prefix = "original/compiled231-carrier/"')&&collector.includes('for name in sorted(set(original_files) | {"artifact-bindings.json"}):')&&collector.includes('copy(t.safe_path(carrier_directory, name), carrier_prefix + name, link_original=True)'));
  ok("all_nested_views_retained",collector.includes('"original223": carrier_prefix + carrier_spec["original223_view"]')&&["original218","original215","original211"].every(k=>collector.includes('"'+k+'": carrier_prefix + carrier_spec["'+k+'_view"]')));
  ok("all_four_current_fixed_files_retained",collector.includes('paths += list(t.CONTINUATION_PRODUCER["fixed_source_files"])'));
  ok("failure_receipt_retained",collector.includes('failure_name = t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json"')&&collector.includes("copy(failure_path, failure_name)"));
  ok("no_repeat_historical223_base64_export",!collector.includes("p196-original223-selected-raw-base64-chunk-v1")&&collector.includes('"repeated_raw_export_chunks": 0'));
  ok("current_raw_three_exact_members",collector.includes('current_raw_names = [\n    t.APPLICATION_RUNTIME + "-verification.json",\n    t.APPLICATION_RUNTIME + "-acceptance.json",\n    t.APPLICATION_RUNTIME + "-full-imported-audits.json",\n]'));
  ok("current_raw_source_and_retained_file_binding",collector.includes('current_identity == pins[current_name]')&&collector.includes('t.record(current_raw) == copied[current_name]')&&collector.includes('"source_commit": os.environ["GITHUB_SHA"]'));
  ok("current_raw_no_json_reserialization",collector.includes('"json_reserialization": False')&&!/json\.loads?\(\s*current_raw/.test(collector)&&collector.includes('encoded = base64.b64encode(chunk)'));
  ok("current_raw_fixed_bounds_and_visibility",collector.includes('"chunk_raw_bytes": 49152')&&collector.includes('"file_raw_bytes": 32 * 1024 * 1024')&&collector.includes('"total_raw_bytes": 64 * 1024 * 1024')&&["FILE_RAW_BYTE_LIMIT","TOTAL_RAW_BYTE_LIMIT","NO_PRESERVED_REGULAR_FILE","PARTIAL_CURRENT_RAW_VISIBILITY_FILES_RETAINED"].every(s=>collector.includes(s)));
  ok("current_raw_raw_and_ascii_transport_pins",collector.includes('chunk_identity = {**t.record(chunk), "computed_git_blob": t.git_blob(chunk)}')&&collector.includes('transport_identity = {**t.record(encoded), "computed_git_blob": t.git_blob(encoded)}')&&collector.includes('"complete_artifact_files_authoritative": True'));
  ok("all_source_files_published_match_index",Object.entries(input.selected_pins).every(([n,p])=>pin(n)===p));
  for(const [p,s]of Object.entries(input.held_sources))ok("immutable_reader_source:"+p,gitBlob(s)===p);
  const six=input.held_sources["e36cd329194fd37247323802c77e99751f751b97"];
  const parent=input.held_sources["a98c4482e1e198ae16debbeccdb4aefd1d226fc7"];
  ok("actual_four_current_file_loop",fn(six,"read_completed_continuation").includes('for name, blob in p["fixed_source_files"].items():')&&fn(six,"read_completed_continuation").includes('regular_bytes(checkout, name) == regular_bytes(directory, name)'));
  ok("archived_root_alias_exact",fn(parent,"validate_original202_content").includes("root, tmp = directory, directory")&&fn(parent,"validate_original202_content").includes("authorities = t.load_authorities(checkout)")&&fn(parent,"validate_original202_content").includes("original_parser = t.load_pinned_parser(checkout)"));
  const protectedBody=fn(parent,"validate_archived_protected_files");
  ok("instruction_singleton_boundary_preserved",protectedBody.includes('name == "AGENTS.md"')&&protectedBody.includes('t.regular_bytes(checkout, name)'));
  const pending=input.held_sources["f0fb369888482bba759cefe47fd62e77902c6ce4"];
  ok("pending_helper_adjacent_import_and_donor_only_validation",pending.includes('authority_path = PACKET / "pending_original_authority.py"')&&!/\bROOT\b/.test(fn(pending,"authenticate_original")));
  function encode64(bytes) {
    const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let out="";for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=bytes[i+1],c=bytes[i+2];out+=alphabet[a>>2]+alphabet[((a&3)<<4)|((b||0)>>4)]+(i+1<bytes.length?alphabet[((b&15)<<2)|((c||0)>>6)]:"=")+(i+2<bytes.length?alphabet[c&63]:"=");}return out;
  }
  function decode64(s) {
    const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
    if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid b64");
    for(let i=0;i<s.length;i+=4){const a=alpha.indexOf(s[i]),b=alpha.indexOf(s[i+1]),c=alpha.indexOf(s[i+2]),d=alpha.indexOf(s[i+3]);out.push((a<<2)|(b>>4));if(c>=0)out.push(((b&15)<<4)|(c>>2));if(d>=0)out.push(((c&3)<<6)|d);}
    if(encode64(out)!==s)throw Error("Noncanonical b64");return out;
  }
  for(const len of [0,1,2,3,49151,49152,49153,98304,98305]) {
    const data=Array.from({length:len},(_,i)=>(i*37+17)&255),joined=[];let chunks=0;
    for(let i=0;i<len;i+=49152){const c=data.slice(i,i+49152),s=encode64(c);joined.push(...decode64(s));chunks++;}
    ok("raw_export_chunk_boundary:"+len,eq(joined,data)&&chunks===Math.ceil(len/49152));
  }
  const ns='{"mtime_ns":18446744073709551615,"ctime_ns":9007199254740993,"text":"和"}\n';
  const nsbytes=utf8(ns);ok("unsafe_integer_and_utf8_raw_roundtrip",eq(decode64(encode64(nsbytes)),Array.from(nsbytes))&&ns.includes("18446744073709551615")&&ns.includes("9007199254740993"));
  const budget=(sizes)=>{let sum=0;return sizes.map(s=>s===null?"NO_PRESERVED_REGULAR_FILE":s>33554432?"FILE_RAW_BYTE_LIMIT":sum+s>67108864?"TOTAL_RAW_BYTE_LIMIT":(sum+=s,"EXPORTED"));};
  ok("bounded_visibility_refusal_does_not_erase_artifact",deep(budget([33554432,33554432,1]),["EXPORTED","EXPORTED","TOTAL_RAW_BYTE_LIMIT"])&&deep(budget([33554433,null,0]),["FILE_RAW_BYTE_LIMIT","NO_PRESERVED_REGULAR_FILE","EXPORTED"]));
  return {schema:"p196-original231-eighteen-successor-author-checks-v1",status:"PASS",
    checks:checks.length,results:checks,inverse_summary:inv.summary,
    sparse_patterns:patterns.length,required_worktree_paths:paths.length,scope:input.closure.scope,
    selected_pins:input.selected_pins,
    actions:{python:0,lean:0,provider:0,archive_acquisition:0,refs:0},
    limitation:"Pure-JS source, identity, exact-inverse, path and synthetic-byte checks only; no Python/Lean/native acceptance is claimed."};
}
