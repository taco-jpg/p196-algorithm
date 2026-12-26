
function verifyNext9CompleteHostPeer(input) {
  "use strict";
  const U = new Function(input.utility.text + "\nreturn P196RawDataBytes;")();
  const rows = [];
  function ck(id, condition, evidence) {
    if (!condition) throw new Error("Independent next9 check failed: " + id);
    rows.push({id, status:"PASS", evidence:evidence === undefined ? null : evidence});
  }
  const rawId = text => U.rawIdentity(U.utf8Encode(text,U.LIMITS.logical_record_bytes));
  const equal = (a,b) => U.equalLosslessValues(a,b);
  const sameSet = (a,b) => a.length === b.length && [...a].sort().join("\n") === [...b].sort().join("\n");
  const parse = text => U.parseLosslessJSON(text).value;
  const sourceFunction = (text,name) => {
    const start=text.indexOf("\ndef "+name+"(")+1;
    if(start===0)throw Error("Missing complete function "+name);
    const end=text.indexOf("\ndef ",start+1);
    return text.slice(start,end<0?undefined:end);
  };
  ck("input schema",input.schema==="p196-next9-complete-independent-peer-input-v1");
  ck("reviewed byte utility",rawId(input.utility.text).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  ck("complete inverse raw identity",equal(rawId(input.journal.text),input.journal.record));
  const journal=JSON.parse(input.journal.text),pool=journal.source_pool,selected={};
  for(const [pin,text] of Object.entries(pool))ck("source pool "+pin,rawId(text).computed_git_blob===pin);
  function pair(p,kind) {
    let current=pool[p.before_ref],steps=0,positions=0;
    ck(kind+" initial "+(p.filename||p.name),typeof current==="string"&&rawId(current).computed_git_blob===p.before_ref);
    for(const stage of p.stages) {
      const old=stage.before_ref===undefined?stage.old:pool[stage.before_ref];
      const next=stage.after_ref===undefined?stage.new:pool[stage.after_ref];
      const ps=stage.positions||[stage.offset_utf16],before=current;
      let okay=rawId(before).computed_git_blob===stage.before_file &&
        typeof old==="string"&&typeof next==="string"&&
        ps.every((p,i)=>Number.isInteger(p)&&p>=0&&(i===0||p>=ps[i-1]+old.length));
      if(!okay)throw Error("Malformed exact inverse stage");
      for(const at of [...ps].reverse()) {
        if(current.slice(at,at+old.length)!==old)throw Error("Forward span mismatch");
        current=current.slice(0,at)+next+current.slice(at+old.length);
      }
      let back=current;
      for(const at of ps.map((p,i)=>p+i*(next.length-old.length)).reverse()) {
        if(back.slice(at,at+next.length)!==next)throw Error("Inverse span mismatch");
        back=back.slice(0,at)+old+back.slice(at+next.length);
      }
      ck(kind+" stage "+(p.filename||p.name)+" "+(++steps),
        rawId(current).computed_git_blob===stage.after_file && back===before,{positions:ps.length});
      positions+=ps.length;
    }
    ck(kind+" final "+(p.filename||p.name),current===pool[p.after_ref]&&rawId(current).computed_git_blob===p.after_ref);
    return {steps,positions};
  }
  let fileStages=0,filePositions=0,componentStages=0,componentPositions=0;
  for(const p of journal.pairs) {
    const r=pair(p,"file");fileStages+=r.steps;filePositions+=r.positions;
    selected[p.filename]={text:pool[p.after_ref],pin:p.after_ref};
  }
  for(const p of journal.historical_component_derivations) {
    const r=pair(p,"component");componentStages+=r.steps;componentPositions+=r.positions;
  }
  ck("complete file derivation scope",journal.pairs.length===20&&fileStages===89&&filePositions===104);
  ck("complete component scope",journal.historical_component_derivations.length===35&&componentStages===63&&componentPositions===72);
  const S=name=>selected[name].text;
  const data=text=>{const marker="_DATA = json.loads(r'''",a=text.indexOf(marker)+marker.length,b=text.indexOf("''')",a);if(a<marker.length||b<0)throw Error("Data boundary");return JSON.parse(text.slice(a,b));};
  const t=data(S("target_constants.py")),P=data(S("producer_target_constants.py"));
  const spec=parse(S("future-parent.json")),manifest=parse(S("candidate-inputs.json"));
  const C=parse(input.actual291.canonical),A=parse(input.actual291.acceptance),
        N=parse(input.actual291.intake),F=parse(input.actual291.imported),
        M=parse(input.actual291.manifest),provider=parse(input.actual291.provider);
  for(const [name,text] of Object.entries(input.actual291))ck("held actual291 identity "+name,
    equal(rawId(text),input.actual291_records[name]));
  ck("held actual291 parent",C.source_commit==="3ef089d396eb3db62863e4e802ed070b3c17af2c"&&
     C.base==="ebaf61089a8c73bacf1c347b93aab67cec7345c9"&&C.status==="passed");
  ck("actual291 full statements",A.first_same_object_replays===22&&A.full_source_audits===24&&A.explicit_arguments===382&&F.results.length===22);
  ck("actual parent bound status",spec.status==="BOUND_SUCCESSFUL_RECOVERY_PARENT"&&spec.parent.conclusion==="success"&&spec.parent.attempt===1);
  ck("exact parent source and base",spec.parent.source_commit===C.source_commit&&spec.parent.base_commit===C.base);
  ck("actual parent tree/run/job",spec.parent.tree==="2f09a12750bf84c3fc4fc0205e9c38a47af47b49"&&spec.parent.run_id===52002539089&&spec.parent.job_id===160785936659);
  const artifact=provider.artifacts[0];
  ck("sole saved artifact metadata",provider.artifacts.length===1&&provider.provider_acquisition===false&&
     spec.parent.artifact.id===artifact.id&&spec.parent.artifact.bytes===artifact.size_in_bytes&&
     "sha256:"+spec.parent.artifact.sha256===artifact.digest&&spec.parent.artifact.archive_download_url===artifact.archive_download_url&&
     artifact.workflow_run.head_sha===C.source_commit&&artifact.workflow_run.id===spec.parent.run_id);
  ck("exact outer membership and custody",spec.parent.payload_files===459&&spec.parent.zip_files===460&&
     equal(spec.parent.missing,[])&&equal(spec.parent.custody_errors,[])&&
     spec.parent.binding.computed_git_blob==="28130c28ecb88b4383c0af116fa64c86be15c78e"&&spec.parent.binding.bytes===136849);
  ck("actual root and independent evidence",spec.parent.independent_acceptance==="6a1b5446d45af752fd62bb0c29f8685513241c9e"&&
     spec.parent.root_acceptance==="f0c83143ee5e0a677cefcaf6354b4f535e1fca8d");
  const roleMap={canonical:"canonical_report",acceptance:"acceptance",intake:"intake",imported:"full_imported",manifest:"bound_manifest"};
  for(const [name,role]of Object.entries(roleMap))ck("raw parent role "+role,equal(spec.raw_members[role].record,rawId(input.actual291[name])));
  ck("whole current ledger identity",equal(spec.raw_members.ledger.record,A.current_ledger)&&A.current_ledger.bytes===15176&&
     A.current_ledger.computed_git_blob==="d567914abde94a738116606b441fc40bf328b689");
  ck("compiler raw observation identities",equal(spec.measured_parent_authority.compiler_records,A.compiler_observations));
  ck("archived after pointer",equal(spec.raw_members.after.record,A.after));
  ck("baseline is distinct from current ledger",spec.expected_producer.original279_pre_first_ledger.bytes===11937&&
     spec.expected_producer.original279_pre_first_ledger.computed_git_blob==="d1401645fbccca16fdcdcf471bc17ab906fa9c43");
  ck("unread parent projections remain honest",spec.measured_parent_authority.ledger_keys===null&&
     spec.measured_parent_authority.all259_product_fingerprints===null&&spec.raw_members.preparation.record===null);
  ck("new current runtime remains NULL",equal(spec.current,{base_commit:null,source_commit:null,run:null,job:null,artifact:null,receipt:null,ready:false})&&manifest.base_commit===null&&
     equal(manifest.current_runtime_authority,{source_commit:null,run_id:null,job_id:null,receipt:null,keys:null,ready:false}));
  const keys={...A.retained_accepted_keys,...A.accepted_module_keys};
  ck("37 accepted keys",Object.keys(keys).length===37&&equal(keys,spec.measured_parent_authority.accepted_module_keys)&&
     sameSet(Object.keys(keys),t.EXPECTED_PARENT_MODULES));
  ck("15 historical keys unchanged",equal(t.HISTORICAL_ACCEPTED15_KEYS,A.retained_accepted_keys));
  const products={...N.installed_original_product_records};
  for(const[path,record]of Object.entries(A.fresh_product_records)){
    if(path in products)ck("same cached product "+path,equal(products[path],record));
    products[path]=record;
  }
  ck("259 complete accepted product set",Object.keys(products).length===259&&
     sameSet(Object.keys(products),t.EXPECTED_PARENT_PRODUCTS)&&equal(products,spec.measured_parent_authority.accepted_product_records));
  ck("actual product cap regression fixture",products["lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean"].bytes===4926056&&4926056>4*1024*1024);
  for(const[m,pin]of Object.entries(t.EXPECTED_PARENT_SOURCE_PINS)){
    const text=input.parent_source_bodies[m],id=rawId(text);
    ck("parent canonical source "+m,id.computed_git_blob===pin.git_blob&&id.bytes===pin.bytes&&
       id.sha256===C.source_modules_sha256[m]&&pin.path==="lean/"+m.replaceAll(".","/")+".lean");
  }
  ck("parent source body coverage",Object.keys(input.parent_source_bodies).length===37);
  ck("full producer public interface unchanged",equal(P.APPLICATION_MODULES,A.target_modules)&&
     equal(P.APPLICATION_PUBLIC_TYPES,A.complete_source_public_types)&&equal(P.APPLICATION_RESULT_TYPES,A.public_result_types)&&
     equal(P.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,A.explicit_endpoint_argument_counts));
  const template=JSON.parse(S("producer_manifest.template.json"));template.base_commit=C.base;
  ck("whole historical NULL-template correspondence",Object.keys(template).length===78&&equal(template,M));
  ck("9/10/143 source scope",t.APPLICATION_MODULES.length===9&&t.APPLICATION_AUDITS.length===10&&
     equal(t.APPLICATION_AUDITS.map(e=>t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),[10,9,13,24,13,24,13,11,13,13]));
  ck("37-to46 custody and 39-node mathematics",t.APPLICATION_SOURCE_GRAPH.length===46&&t.APPLICATION_COMPILE_CLOSURE.length===39&&
     t.APPLICATION_IMPORTED_MODULES.length===30&&t.EXPECTED_PARENT_MODULES.length===37);
  ck("product scopes",t.EXPECTED_PARENT_PRODUCTS.length===259&&t.APPLICATION_FRESH_PRODUCT_PATHS.length===63&&t.EXPECTED_FINAL_PRODUCT_PATHS.length===322);
  ck("frozen mathematical assembly and peer",t.SOURCE_ASSEMBLY_INDEX==="f968d8276f33f3b24c5d2714b9e5c46087d7cb08"&&
     t.SOURCE_ASSEMBLY_PEER==="b5e1cc24cf991ddc2987d5bb337967eb0c4a7835");
  ck("no later donor scope added",t.APPLICATION_SOURCE_INPUTS.length===9&&t.APPLICATION_IMPORTED_AUDIT_INPUTS.length===9);
  const core=S("restore_inputs.py"),mapStart=core.indexOf("HELPER_BLOBS = ")+15,mapEnd=core.indexOf("\nINPUTS_BLOB",mapStart),
        helpers=JSON.parse(core.slice(mapStart,mapEnd));
  for(const[name,pin]of Object.entries(helpers))ck("current helper binding "+name,selected[name]&&selected[name].pin===pin);
  ck("current helper count",Object.keys(helpers).length===17);
  for(const m of core.matchAll(/_load_local\("([^"]+)"/g))ck("current load is mapped "+m[1],m[1] in helpers);
  ck("obsolete loader removed",!core.includes('_load_local("original285_authority.py"')&&!core.includes('_load_local("fetch_original285.py"'));
  const startupBefore=pool["a71a615d9e2595881e2f4e5d1eb409e385b7de3a"],startupAfter=pool["a35becd112ab35ad25ab425509232422d87f49df"];
  const removed='a = _load_local("original285_authority.py", "corridor22_original285_authority")\ng = _load_local("fetch_original285.py", "corridor22_original285_fetch")\nrequire(a.SPEC_RAW == g.a.SPEC_RAW, "Current helpers disagree on exact original285 authority")\nf = a.f\nSPEC = a.SPEC\nAXIOMS = set(t.AXIOMS)\n\n';
  ck("single startup deletion",startupBefore.split(removed).length===2&&startupBefore.replace(removed,"")===startupAfter);
  const correction=journal.constructor_exact_size_correction,shapeBefore=pool[correction.before_ref],shapeAfter=pool[correction.after_ref];
  ck("exact constructor correction",shapeBefore.slice(correction.offset_utf16,correction.offset_utf16+correction.old.length)===correction.old&&
     shapeBefore.slice(0,correction.offset_utf16)+correction.new+shapeBefore.slice(correction.offset_utf16+correction.old.length)===shapeAfter&&
     correction.new==='record(regular_bytes(root, name, canonical["final_fingerprints"][name]["bytes"]))');
  ck("small input default retained",S("input_primitives.py").includes("MAX_TEXT_BYTES = 4 * 1024 * 1024"));
  const pinOnly=[["a35becd112ab35ad25ab425509232422d87f49df","restore_inputs.py"],["7644d66e54d474955b7677eea82372b67f654cc3","parent_archive.py"],["9beb97fdc73ceeb32ca74a7f0366b819e503defb","original_parent_authority.py"],["fd6fb2d1709a34593bf870215e36884b5181939f","fetch_parent.py"],["6a8f07b152173d1b85b5410719fa8d318502ba41","collect_evidence.py"],["ab1ccca7761bca6e00290c5a6f5f831dd2e5c3dd","future_parent_guard.py"]];
  for(const[old,file]of pinOnly)ck("final binding changes pins only "+file,pool[old].replace(/[0-9a-f]{40}/g,"<PIN>")===S(file).replace(/[0-9a-f]{40}/g,"<PIN>"));
  function expr(s){
    if(s==="restorer_blob")return selected["restore_inputs.py"].pin;
    if(s==="base_commit")return null;if(s==="helper_blobs")return helpers;
    if(s==="True")return true;if(s==="False")return false;if(s==="None")return null;
    if(/^\d+$/.test(s))return Number(s);
    if(/^t\.[A-Z0-9_]+$/.test(s)){const key=s.slice(2);if(!(key in t))throw Error("Unresolved constant");return t[key];}
    if(/^parent_spec(?:\["[^"]+"\])+$/.test(s)){let v=spec;for(const m of s.matchAll(/\["([^"]+)"\]/g))v=v[m[1]];return v;}
    if(s==='"lean/registry.d/" + t.APPLICATION_PROJECT + ".json"')return"lean/registry.d/"+t.APPLICATION_PROJECT+".json";
    if(s.startsWith('{"author": parent_spec'))return{author:spec.expected_producer.author_index,independent_review:spec.expected_producer.independent_source_review,schema_handoff:spec.expected_producer.schema_handoff};
    if(s.startsWith("{"))return JSON.parse(s.replace(/\bNone\b/g,"null").replace(/\bFalse\b/g,"false").replace(/\bTrue\b/g,"true"));
    if(s.startsWith('"'))return JSON.parse(s);
    throw Error("Unsupported literal manifest expression: "+s);
  }
  const fields=[...S("manifest_contract.py").matchAll(/^ {8}"([a-z0-9_]+)": copy\.deepcopy\((.*)\),$/gm)];
  ck("whole manifest field set",fields.length===70&&sameSet(fields.map(x=>x[1]),Object.keys(manifest)));
  for(const[,key,expression]of fields)ck("complete manifest field "+key,equal(expr(expression),manifest[key]));
  const workflow=S("workflow.yml"),wp=JSON.parse(workflow.match(/          pins = (\{[\s\S]*?\n          \})/)[1]);
  ck("workflow whole source binding",equal(wp,{...helpers,"restore_inputs.py":selected["restore_inputs.py"].pin}));
  const stages=["Check the exact current source contract","Require the exact12-path activation","Install the pinned Lean toolchain manager","Record the exact compiler version","Acquire original291 once","Authenticate37 accepted modules","Run unchanged canonical verification","Check10 full imported statements","Freshly reauthenticate original291","Retain complete original291","Upload complete original custody"];
  let prev=-1;for(const stage of stages){const p=workflow.indexOf("- name: "+stage);ck("workflow order "+stage,p>prev);prev=p;}
  ck("AST and import before acquisition",workflow.indexOf('ast.parse(raw.decode("utf-8")')<workflow.indexOf('loader.loader.exec_module(t)')&&workflow.indexOf('loader.loader.exec_module(t)')<workflow.indexOf("- name: Acquire original291"));
  ck("sole filtered workflow trigger",workflow.includes("branches: [research/serotine90-zero-gap-predecessor-20261224]")&&
     workflow.includes("paths:\n      - "+t.APPLICATION_WORKFLOW)&&!workflow.includes("workflow_dispatch:")&&!workflow.includes("schedule:"));
  ck("read permissions and retained concurrency",workflow.includes("contents: read\n  actions: read")&&workflow.includes("cancel-in-progress: false"));
  ck("fixed resources and canonical engine",workflow.includes("timeout 1800 python3 -B tools/verify.py --changed")&&workflow.includes("ulimit -t 1800")&&
     workflow.includes("ulimit -v 8388608")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_BATCH_SIZE: "1"'));
  ck("always collect and upload",workflow.match(/if: always\(\)/g).length===2&&workflow.includes("include-hidden-files: true")&&workflow.includes("compression-level: 0"));
  const required=new Set(Object.keys(selected).map(f=>t.APPLICATION_PACKET+"/"+f));
  const historicalCanonical=Object.keys(N.protected_sources.files).filter(p=>/^lean\/P196\/.*\.lean$/.test(p));
  historicalCanonical.forEach(p=>required.add(p));
  t.APPLICATION_MODULES.forEach(m=>required.add("lean/"+m.replaceAll(".","/")+".lean"));
  [...t.APPLICATION_SOURCE_INPUTS,...t.APPLICATION_IMPORTED_AUDIT_INPUTS].forEach(r=>required.add(r.path));
  t.EXPECTED_PARENT_OWNER_PINS.forEach(r=>required.add(r.path));t.CONTROLS.forEach(p=>required.add(p));
  [".github/workflows/verify.yml",t.APPLICATION_WORKFLOW,"lean/registry.d/"+t.APPLICATION_PROJECT+".json","AGENTS.md"].forEach(p=>required.add(p));
  const optional=new Set();for(const path of required){const a=path.split("/");a.pop();while(a.length){const p=a.join("/")+"/AGENTS.md";if(!required.has(p))optional.add(p);a.pop();}}
  const patterns=workflow.match(/          sparse-checkout: \|\n([\s\S]*?)(?=      - name:)/)[1].trim().split("\n").map(s=>s.trim());
  function covered(path){return patterns.some(p=>p==="**/AGENTS.md"?path.endsWith("/AGENTS.md"):p.endsWith("/")?path.startsWith(p.slice(1)):path===p.slice(1));}
  ck("read-closure counts",required.size===123&&optional.size===15&&patterns.length===8&&historicalCanonical.length===60);
  for(const p of [...required,...optional])ck("sparse current read "+p,covered(p));
  ck("independent closure record",sameSet([...required],input.independent_read_closure.required)&&sameSet([...optional],input.independent_read_closure.optional_instruction_paths));
  const staticGroups=[
    ["byte-complete carrier",S("parent_archive.py"),["identity = archive_identity(archive, remaining)","set(members) == set(binding[\"files\"]) | {\"artifact-bindings.json\"}","stream_inner_member","temporary_inner_closed_before_return","actual == wanted"]],
    ["historical absolute paths",S("original_parent_authority.py"),["work == historical_work","str(historical_work.parent) == known_tmp","h.expected_preparation(","h.expected_after(","h.expected_acceptance("]],
    ["live authority boundary",S("original_parent_authority.py"),["value.get(\"_token\") is _LIVE_AUTHORITY","value.get(\"_reader_root\") == str(_ROOT)","value.get(\"_current_source\") == os.environ[\"GITHUB_SHA\"]","value = validate_parent(context, remaining)"]],
    ["genuine parent ledger",S("future_parent_guard.py"),["ledger == {**baseline, **current_keys}","FOUNDATION","baseline","set(t.APPLICATION_MODULES)"]],
    ["exact current ledger extension",sourceFunction(core,"validate_current_canonical"),["ledger == {**parent[\"ledger\"], **keys}","FOUNDATION not in parent[\"ledger\"] and FOUNDATION not in ledger","replay[\"accepted_unchanged_count\"] == replay[\"incomplete_count\"] == 0","unexpected == []"]],
    ["fresh installation authority",sourceFunction(core,"prepare_restore_admit"),["a.authenticate_inputs(remaining)","a.require_live_authority(authority)","len(install) == 260","c.require_fresh_products_absent(root)","regular_bytes(root, LEDGER) == authority[\"ledger_raw\"]"]],
    ["fresh final parent validation",sourceFunction(core,"finish_after_and_check"),["authority = a.authenticate_inputs(remaining)","validate_intake(root, tmp","validate_current_canonical(root, tmp","validate_full_imported(root, tmp","old_after == intake[\"installed_dependency_fingerprints\"]"]],
    ["whole receipt and epoch distinction",sourceFunction(core,"validate_intake"),["authority[\"summary\"]","installed_dependency_fingerprints","fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)","expected_preparation","compare_protected(root, intake[\"protected_sources\"])"]],
    ["imported full types and ownership",S("run_imported_audits.py"),["len(inputs) == 9","sum(arguments) == 143","len(products) == len(set(products)) == 322","source.count(header + delimiter) == 1","start_new_session=True","not cleanup.get(\"unexpected_residual_group\", False)","after == before and ledger_after == ledger_before"]],
    ["activation exact scope",S("preflight.py"),["changed == exact_paths","len(exact_paths) == 12","old_manifest == comparison","assert len(fresh_paths) == 10","ast.parse(core_raw.decode(\"utf-8\")"]],
    ["sole saved provider input",S("fetch_parent.py"),["compiler = require_preacquisition_compiler(root, tmp)","metadata = saved_provider_records()","response = _archive_response(token)","receipt[\"original291_acquisitions\"] = 1","\"fresh_provider_metadata_request_count\": 0"]],
    ["archive custody before bounded hash",S("collect_evidence.py"),["target = link_before_hash(archive, name)","identity = a.archive_identity(archive, remaining)","UNVERIFIED[diagnostic_name]","original/original291.zip","8 * 1024 * 1024","16 * 1024 * 1024","49152"]],
  ];
  for(const[id,text,needles]of staticGroups)ck(id,needles.every(x=>text.includes(x)));
  const collector=S("collect_evidence.py");ck("hardlink precedes full hash",collector.indexOf("target = link_before_hash(archive, name)")<collector.indexOf("identity = a.archive_identity(archive, remaining)"));
  ck("bounded visibility preserves opaque raw bytes",collector.includes('"raw_json_reserialized": False')&&collector.includes('"RAW_ARTIFACT_ONLY_OR_UNAVAILABLE"')&&collector.includes("base64.b64encode(part)"));
  ck("complete raw archive retained once",collector.includes('"loose_duplicate_inner_archives_preserved": False')&&!collector.includes('output_path("original/original285.zip")'));
  ck("source-only operation disclosure",equal(input.operations,{provider:0,original_acquisitions:0,native:0,refs:0,python_runtime:0}));
  if(input.author) {
    ck("author verifier identity",equal(rawId(input.author.verifier),input.author.verifier_record));
    ck("author full input identity",equal(rawId(input.author.input),input.author.input_record));
    ck("author result identity",equal(rawId(input.author.result),input.author.result_record));
    if(!/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(input.author.entry))throw Error("Unsafe author entry");
    const authorInput=JSON.parse(input.author.input);
    ck("author fixture uses identical complete inverse",authorInput.inverse_raw===input.journal.text);
    ck("author fixture selected runtime",sameSet(Object.keys(authorInput.current_files),Object.keys(selected))&&Object.entries(selected).every(([name,row])=>authorInput.current_files[name].git_blob===row.pin));
    ck("author closure identity",equal(rawId(input.author.closure.text),input.author.closure.record));
    const authorClosure=JSON.parse(input.author.closure.text);
    ck("author independent closure agreement",authorInput.read_closure_raw===input.author.closure.text&&sameSet(authorClosure.required.map(x=>x.path),[...required])&&sameSet(authorClosure.optional_ancestor_instruction_paths.map(x=>x.path),[...optional])&&equal(authorClosure.sparse_patterns,patterns));
    const authorFunction=new Function(input.author.verifier+"\nreturn "+input.author.entry+";")();
    const result=authorFunction(authorInput);
    const rendered=JSON.stringify(result,null,2)+"\n";
    ck("author complete reproduction",rendered===input.author.result);
  } else if(!input.allow_incomplete_author) {
    throw Error("Complete frozen author evidence is required");
  }
  return {schema:"p196-next9-complete-independent-source-peer-results-v1",status:input.author?"PASS":"PASS_PENDING_AUTHOR_RECORDS",
    checks:rows.length,failed:0,file_pairs:20,file_stages:89,file_positions:104,
    component_pairs:35,component_stages:63,component_positions:72,
    current_required_paths:123,optional_instruction_paths:15,sparse_patterns:8,
    scope:{retained_modules:37,retained_products:259,new_modules:9,first_replays:9,full_endpoints:10,explicit_arguments:143,final_modules:46,final_products:322},
    source_only:true,python_execution:false,native_execution:false,original_acquisitions:0,
    records:rows};
}
