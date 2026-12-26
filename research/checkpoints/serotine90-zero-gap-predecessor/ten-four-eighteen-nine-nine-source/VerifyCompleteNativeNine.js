function utf8Bytes(s) {
  const out=[];
  for (const ch of s) {
    const n=ch.codePointAt(0);
    if (n>=0xd800 && n<=0xdfff) throw Error("unpaired surrogate");
    if(n<0x80)out.push(n);
    else if(n<0x800)out.push(0xc0|(n>>>6),0x80|(n&63));
    else if(n<0x10000)out.push(0xe0|(n>>>12),0x80|((n>>>6)&63),0x80|(n&63));
    else out.push(0xf0|(n>>>18),0x80|((n>>>12)&63),0x80|((n>>>6)&63),0x80|(n&63));
  }
  return out;
}
function sha1Bytes(bytes){
  const data=bytes.slice(),bits=bytes.length*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(let n=24;n>=0;n-=8)data.push((hi>>>n)&255);
  for(let n=24;n>=0;n-=8)data.push((lo>>>n)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let pos=0;pos<data.length;pos+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++){const p=pos+4*i;w[i]=(data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3];}
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d);
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const z=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=z;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(n=>(n>>>0).toString(16).padStart(8,"0")).join("");
}
function gitIdentity(s) {
  const bytes=utf8Bytes(s);
  return {git_blob:sha1Bytes(utf8Bytes("blob "+bytes.length+"\0").concat(bytes)),bytes:bytes.length};
}
function verifyNative9Host(input) {
 const checks=[];
 function check(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw Error("FAIL "+name+(detail?": "+JSON.stringify(detail):""));}
 function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
 function same(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
 function occurrences(s,t){if(!t)return 0;return s.split(t).length-1;}
 function identity(text){return gitIdentity(text);}
 const inv=input.inverse,files=Object.fromEntries(inv.files.map(r=>[r.path.slice(inv.packet.length+1),r]));
 check("Fourteen complete current-file inverse pairs",inv.files.length===14&&Object.keys(files).length===14);
 let stages=0,positions=0;
 for(const row of inv.files){
   const name=row.path.slice(inv.packet.length+1);
   check(name+": before/after complete Git byte identities",same(identity(row.before.text),{git_blob:row.before.git_blob,bytes:row.before.bytes})&&same(identity(row.after.text),{git_blob:row.after.git_blob,bytes:row.after.bytes}));
   let text=row.before.text;
   for(let i=0;i<row.stages.length;i++){
     const st=row.stages[i],label=name+": stage"+(i+1);
     check(label+" exact predecessor",same(identity(text),st.from));
     if(st.creation){check(label+" absent whole creation",!row.before_exists&&text===""&&st.before===""&&same(st.offsets,[0]));text=st.after;}
     else {
       const offsets=[];let at=0;while((at=text.indexOf(st.before,at))>=0){offsets.push(at);at+=st.before.length;}
       check(label+" exact literal positions",st.before!==""&&same(offsets,st.offsets)&&offsets.length===st.occurrences);
       for(const at of [...offsets].reverse())text=text.slice(0,at)+st.after+text.slice(at+st.before.length);
     }
     check(label+" exact successor",same(identity(text),st.to));
     stages++;positions+=st.occurrences;
   }
   check(name+": whole forward result",text===row.after.text);
   for(const st of [...row.stages].reverse()){
     if(st.creation){check(name+": whole creation inverse",text===st.after);text="";}
     else {
       const offsets=st.offsets.map((at,i)=>at+i*(st.after.length-st.before.length));
       for(const at of [...offsets].reverse()){
         check(name+": inverse span at"+at,text.slice(at,at+st.after.length)===st.after);
         text=text.slice(0,at)+st.before+text.slice(at+st.after.length);
       }
     }
     check(name+": exact inverse predecessor",same(identity(text),st.from));
   }
   check(name+": whole inverse result",text===row.before.text);
 }
 check("All whole-file stage/position totals",stages===inv.stage_count&&positions===inv.position_count);
 const body=name=>files[name].after.text;
 const manifest=JSON.parse(body("candidate-inputs.json"));
 const constants=input.constants;
 check("Selected CORE self pin",manifest.restorer_source_git_blob===files["restore_inputs.py"].after.git_blob);
 check("Exact complete59-field manifest",Object.keys(manifest).length===59&&same(manifest,input.expected_manifest));
 check("NULL activation/current authority",manifest.base_commit===null&&same(manifest.current_runtime_authority,{source_commit:null,run_id:null,job_id:null,attempt:null,receipt:null,ledger:null,accepted_keys:null,ready:false}));
 check("Frozen constants unchanged",files["target_constants.py"].before.text===files["target_constants.py"].after.text&&files["target_constants.py"].after.git_blob==="4cf5a16158f20ed030caee01a5e9440144c8706b");
 check("Frozen registry unchanged",files["Registry.json"].before.text===files["Registry.json"].after.text&&files["Registry.json"].after.git_blob==="d50adf71c456631fdd17ad57ab93c56072a39f2a");
 check("Exact9 targets/11 full endpoints/120 arguments",constants.APPLICATION_MODULES.length===9&&constants.APPLICATION_AUDITS.length===11&&same(Object.values(constants.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),[8,0,10,10,23,9,9,9,9,24,9])&&Object.values(constants.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)===120);
 check("Whole target rows and imported inputs retained",same(manifest.targets,constants.APPLICATION_SOURCE_INPUTS)&&same(manifest.imported_audit_inputs,constants.APPLICATION_IMPORTED_AUDIT_INPUTS));
 check("All source type/result/audit maps retained",same(manifest.audit_public_types,constants.APPLICATION_PUBLIC_TYPES)&&same(manifest.audit_result_types,constants.APPLICATION_RESULT_TYPES)&&same(manifest.source_audit_declarations,constants.APPLICATION_SOURCE_AUDITS));
 const graph=new Map(constants.APPLICATION_SOURCE_GRAPH.map(r=>[r.module,r]));
 check("Exact21-node graph/12 imported nodes",graph.size===21&&constants.APPLICATION_IMPORTED_MODULES.length===12&&same([...graph.keys()].filter(m=>!constants.APPLICATION_MODULES.includes(m)).sort(),[...constants.APPLICATION_IMPORTED_MODULES].sort()));
 check("64 old modules448 products plus9 new63 final511",manifest.retained_modules.length===64&&new Set(manifest.retained_modules).size===64&&manifest.expected_retained_products===448&&manifest.expected_fresh_products===63&&manifest.expected_final_products===511&&manifest.expected_installed_files_including_genuine_ledger===449);
 check("No fresh/old module collision",constants.APPLICATION_MODULES.every(m=>!manifest.retained_modules.includes(m)));
 check("Exact25 old ownership files plus unchanged central423 owner",Object.keys(manifest.owner_pins).length===25&&manifest.supplier_central_owner.path==="lean/registry.json"&&manifest.supplier_central_owner.git_blob==="47438c0ba613448b9180b9e8dd20017d7324a369"&&manifest.supplier_central_owner.supplier_project==="Agent119EightFamilies"&&!Object.keys(manifest.owner_pins).some(p=>p.endsWith("/Incoming1000PredecessorControls.json")));
 for(const row of input.source_copies){
   check(row.module+": exact complete source",identity(row.source).git_blob===row.git_blob&&graph.get(row.module).git_blob===row.git_blob);
   for(const endpoint of constants.APPLICATION_ENDPOINTS[row.module])
     check(endpoint+": whole public delimiter",occurrences(row.source,constants.APPLICATION_PUBLIC_TYPES[endpoint]+" := by")===1);
 }
 for(const row of input.audit_copies){
   const binding=constants.APPLICATION_IMPORTED_AUDIT_INPUTS.find(r=>r.module===row.module);
   check(row.module+": exact imported audit",identity(row.source).git_blob===row.git_blob&&binding.git_blob===row.git_blob);
   check(row.module+": complete example count",(row.source.match(/^example\b/gm)||[]).length===binding.endpoints.length);
   for(let i=0;i<binding.endpoints.length;i++){
     const expected=constants.APPLICATION_PUBLIC_TYPES[binding.endpoints[i]].replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
     check(binding.endpoints[i]+": unspecialized imported header",binding.full_example_headers[i]===expected&&occurrences(row.source,expected+" := by")===1);
   }
 }
 const core=body("restore_inputs.py"),parent=body("original239_authority.py"),supplier=body("original423_inputs.py"),
       fetch=body("fetch_original239.py"),collector=body("collect_evidence.py"),workflow=body("workflow.yml"),
       front=body("preflight.py"),runner=body("run_imported_audits.py"),checker=body("check.py");
 const coreFunctions=[...core.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(m=>m[1]);
 check("CORE22 complete distinct functions",coreFunctions.length===22&&new Set(coreFunctions).size===22);
 const directExports=new Set([...coreFunctions,...Object.keys(constants).filter(k=>k.startsWith("APPLICATION_")),...[
 "CONTROL_PINS","CONTROLS","LEDGER","FOUNDATION","TOOLCHAIN","AXIOMS","record","git_blob","parse_json","source_path","build_paths","regular_bytes","installed_file_fingerprint","APPLICATION_ACCEPTED_MODULES","APPLICATION_ACCEPTED_KEYS","APPLICATION_IMPORTED_KEYS","APPLICATION_OWNER_PINS","APPLICATION_SUCCESS"]]);
 for(const [name,source]of [["preflight",front],["imported runner",runner],["checker",checker]]){
   const refs=[...new Set([...source.matchAll(/\bt\.([A-Za-z_][A-Za-z0-9_]*)/g)].map(m=>m[1]))];
   check(name+": every direct CORE export resolves",refs.every(r=>directExports.has(r)),{count:refs.length,unresolved:refs.filter(r=>!directExports.has(r))});
 }
 const allBodies=Object.fromEntries(Object.entries(files).map(([k,v])=>[k,v.after.git_blob]));
 for(const [name,pin]of Object.entries(manifest.helper_blobs))
   check("Relative helper pin "+name,pin===(allBodies[name]??input.authority_record_pins[name])&&!name.startsWith("/")&&!name.includes(".."));
 check("Workflow validates exact CORE and15 helpers before imports",occurrences(workflow,manifest.restorer_source_git_blob)===1&&Object.entries(manifest.helper_blobs).every(([n,pin])=>workflow.includes(JSON.stringify(n)+": "+JSON.stringify(pin)))&&workflow.indexOf("for name, expected in pins.items()")<workflow.indexOf('loader.loader.exec_module(t)'));
 check("Root frontend bytes unchanged",files["preflight.py"].after.git_blob==="464e836c50a99a20a76f6d52d3ca08e9d287a66c"&&files["run_imported_audits.py"].after.git_blob==="41b81d14372d8f1bf6640ba02086eb8eb4ed8ae4");
 check("Full511 imported snapshot field interface",runner.includes('"all511_product_fingerprints_before"')&&runner.includes('"all511_product_fingerprints_after"')&&core.includes('receipt["all511_product_fingerprints_before"]')&&core.includes('receipt["all511_product_fingerprints_after"]'));
 check("Full11 imported schema/status coupling",runner.includes('"p196-ten-four-eighteen-nine-native9-full-imported-audits-v1"')&&core.includes('"p196-ten-four-eighteen-nine-native9-full-imported-audits-v1"')&&runner.includes('"ALL_ELEVEN_FULL_IMPORTED_EXAMPLES_PASSED"')&&core.includes('"ALL_ELEVEN_FULL_IMPORTED_EXAMPLES_PASSED"'));
 check("Exact12 activation paths and only base mutation",front.includes("assert len(exact_paths) == 12")&&front.includes('comparison["base_commit"] = None')&&front.includes("assert old_manifest == comparison"));
 check("All current helper Python files parsed before acquisition",workflow.includes('if name.endswith(".py"):')&&workflow.includes('ast.parse(raw.decode("utf-8"), filename=name)'));
 const parentSpec=JSON.parse(body("original239-spec.json"));
 check("Actual239 original metadata exact",same(parentSpec.artifact,input.actual239.artifact)&&parentSpec.source_commit===input.actual239.source_commit&&parentSpec.run_id===51936138021&&parentSpec.job_id===160575988754&&parentSpec.run_attempt===1);
 check("All9 raw original receipt pins retained",same(parentSpec.raw_receipt_pins,input.actual239.raw_receipt_pins)&&Object.keys(parentSpec.raw_receipt_pins).length===9);
 check("Whole47MB acceptance remains artifact-only until current intake",parentSpec.full_acceptance_bytes===46854685&&parentSpec.full_acceptance_raw_readback_before_runtime===false&&parent.includes('len(raw) == 46854685 and acceptance == result'));
 check("Explicit parent receipt cap covers all pinned bodies",parentSpec.current_receipt_single_raw_limit===64*1024*1024&&Object.values(parentSpec.raw_receipt_pins).every(r=>r.bytes<=parentSpec.current_receipt_single_raw_limit)&&parent.includes('max_bytes=expected["bytes"]'));
 check("Whole239 inventory22642+binding",parent.includes('len(files) == 22642')&&parent.includes('disk == set(files) | {"artifact-bindings.json"}')&&fetch.includes("EXPECTED_PAYLOADS = 22642")&&collector.includes('len(files) == 22642'));
 check("Parent actual63 modules441 products and25 owner files",parentSpec.all_parent_modules.length===63&&Object.keys(parentSpec.all_parent_keys).length===63&&Object.keys(parentSpec.owner_pins).length===25&&parent.includes('len(products) == 441'));
 check("No new native authority in source manifest",parentSpec.current_runtime_base===null&&parentSpec.current_runtime_run===null&&parentSpec.current_runtime_acceptance===null);
 for(const original of inv.unchanged_historical_sources)
   check("Exact historical authority retained "+original,identity(input.historical_sources[original]).git_blob===original);
 const initialParent=files["original239_authority.py"].stages[0].after;
 for(const d of inv.derived_original_functions){
   check(d.function+": whole original function present",input.historical_sources[d.baseline].includes(d.before));
   let text=d.before;
   for(const edit of d.edits){check(d.function+": exact derived edit positions",occurrences(text,edit.before)===edit.occurrences);text=text.split(edit.before).join(edit.after);}
   check(d.function+": complete bounded derived body",text===d.after&&initialParent.includes(d.after));
 }
 const constructor=inv.complete_original_acceptance_constructor;
 check("Complete original acceptance constructor retained",input.historical_sources[constructor.baseline].includes(constructor.before)&&constructor.before.replace('os.environ["GITHUB_SHA"]','SPEC["source_commit"]')===constructor.after);
 check("Constructor uses whole original result in new function",parent.includes(constructor.after.split("\n").map(line=>"    "+line).join("\n")));
 check("Original receipt absolute-path epoch explicit",parent.includes('original_carrier = Path("/home/runner/work/_temp") / (RUNTIME + "-compiled235-carrier-donor")')&&parent.includes('"carrier_directory": str(original_carrier)')&&parent.includes('"logical208_directory": str(original_carrier / original_views["original208_view"])'));
 check("Current original directory remains separate from historical receipt strings",parent.includes('"directory": directory, "checkout": checkout')&&parent.includes('nested = admission.read_future_carrier(directory / prefix, checkout, reader)'));
 check("No historical main, restoration or proof call in parent authenticator",!/\b(?:parent|admission|old|t|a)\.main\s*\(/.test(parent)&&!parent.includes("subprocess.")&&!parent.includes("install_exact("));
 check("Complete parent final acceptance validation precedes authority summary",parent.indexOf("validate_complete_parent_acceptance(context)",parent.indexOf("def authenticate_original239("))<parent.indexOf('context["compact_authority"] ='));
 check("One full live parent authentication before any restoration",core.indexOf("parent = p.authenticate_original239(donor, root)",core.indexOf("def prepare_restore_admit"))<core.indexOf("legacy.install_exact(root, name, data)",core.indexOf("def prepare_restore_admit")));
 check("Fresh after phase does not trust a serialized history cache",core.slice(core.indexOf("def finish_after_and_check")).includes("parent = p.authenticate_original239(donor, root)")&&!core.includes("pickle")&&!core.includes("marshal"));
 check("Every old byte plan originates in authentic parent or supplier bytes",core.includes('install = {**parent["products"], LEDGER: parent["ledger_raw"]}')&&core.includes('all_bytes = {**parent["products"], **supplied["product_bytes"]}'));
 check("Genuine parent ledger byte exact before native",core.includes('regular_bytes(root, LEDGER) == parent["ledger_raw"]')&&core.includes('not (set(APPLICATION_MODULES) & set(parent["ledger"]))'));
 check("Only nine actual keys after native",core.includes('ledger == {**parent["ledger"], **keys}')&&core.includes('replay["module_count"] == replay["requested_replay_count"] == 9')&&core.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0'));
 check("Original423/Foundation membership never synthesized",core.includes('(t.ORIGINAL423["module"] in ledger) == (t.ORIGINAL423["module"] in parent["ledger"])')&&core.includes('(FOUNDATION in ledger) == (FOUNDATION in parent["ledger"])')&&!supplier.includes("install_exact")&&!supplier.includes("write_receipt"));
 check("Actual448 byte/stat epoch compared",core.includes('intake["installed_dependency_fingerprints"] ==\n                fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)')&&core.includes('after["all448_product_fingerprints_before"] == after["all448_product_fingerprints_after"]'));
 check("Final511 snapshot and imported preservation",core.includes('len(final) == 511')&&core.includes('before == after == canonical["final_fingerprints"]')&&runner.includes("assert after == before and ledger_after == ledger_before"));
 check("Exact canonical engine and same-object key formula",core.includes('h = hashlib.sha256(TOOLCHAIN.encode())')&&core.includes('h.update(regular_bytes(root, stem + ".olean"))')&&core.includes('h.update(regular_bytes(root, stem + ".trace"))')&&same(manifest.canonical_verifier,{path:"tools/verify.py",git_blob:"10fbd2b28ebef21370adac7f9a18f0a91632b5d3"}));
 check("No accepted source build or replay added",core.includes("unexpected == []")&&core.includes('set(report["endpoint_audits"]) == {APPLICATION_PROJECT}')&&workflow.includes('tools/verify.py --changed "$BASE_COMMIT"')&&occurrences(workflow,"tools/verify.py --changed")===1);
 check("All eleven exact full source axioms checked",core.includes('audit["requested"] == APPLICATION_AUDITS')&&core.includes('set(audit["observed_axioms"]) == set(APPLICATION_AUDITS)')&&core.includes('set(value) <= AXIOMS'));
 check("Source and original448 fingerprints remain distinct from archive inode epochs",parent.includes('"archive_inode_stats_claimed_as_original": False')&&core.includes("installed_file_fingerprint = legacy.installed_file_fingerprint")&&core.includes('"original_stat_epochs_compared_as_exact_python_integers"')===false);
 const originalReport=JSON.parse(input.supplier_records.originalVerification.text);
 const originalDeps=JSON.parse(input.supplier_records.originalDependencies.text);
 const originalBinding=JSON.parse(input.supplier_records.originalBinding.text);
 const supplierModule=constants.ORIGINAL423.module,supplierKey=constants.ORIGINAL423.historical_authority.original_accepted_module_key;
 check("Existing423 exact accepted replay key in original raw report",originalReport.phases.kernel_replay.accepted_module_keys[supplierModule]===supplierKey&&originalReport.phases.kernel_replay.module_count===5&&originalReport.phases.kernel_replay.requested_replay_count===5&&originalReport.phases.kernel_replay.accepted_unchanged_count===0&&originalReport.phases.kernel_replay.incomplete_count===0&&same(originalReport.phases.kernel_replay.errors,[]));
 check("423 reconstruction products/source exactly match dependency record",same(originalDeps.records[supplierModule],constants.ORIGINAL423.expected_original_dependency_record)&&originalDeps.records[supplierModule].mode==="necessary_reconstruction"&&originalDeps.records[supplierModule].matches_original_accepted_key===true);
 check("Supplier imported audit scope remains its original target only",same(Object.keys(originalReport.endpoint_audits),["Incoming1000PredecessorControls"])&&supplier.includes('report["endpoint_audits"].keys() == {"Incoming1000PredecessorControls"}'));
 check("423 physical original custody is nested dependency ZIP",originalBinding.original_archive_members["_temp/r74-gate/dependency-products-after.zip"].bytes===6667047&&originalBinding.original_archive_members["_temp/r74-gate/dependency-products-after.zip"].sha256==="e633921aef7c70c9736899ac65288cd3374513739ba73bf7b8bee9168e0cde04");
 check("423 current all7 Foundation comparison and observed compiler",supplier.includes('for row in FOUNDATION["expected_products"]:')&&supplier.includes('len(products) == 7')&&supplier.includes('compiler_version_observation == FOUNDATION["expected_compiler_version"]')&&core.includes('["lake", "env", "lean", "--version"]'));
 check("Supplier trace value/source axiom authority retained",supplier.includes('products[stem + ".trace"] == c.regular_bytes(')&&supplier.includes("' depends on axioms: [propext, Quot.sound]"));
 check("Published423 read has fixed immutable Git route and no new provider original",fetch.includes('"/git/blobs/" + expected["computed_git_blob"]')&&fetch.includes('"original_provider_acquisitions": 0')&&fetch.includes('815a447703488a96130f5122e831070b35302f9e'));
 check("One239 original acquisition and no retry loop",occurrences(fetch,'state["archive_acquisitions"] = 1')===1&&occurrences(fetch,'api + "/zip"')===1&&!fetch.includes("retry"));
 check("API credential not sent to signed storage",fetch.includes('urllib.request.Request(location), timeout=remaining()')&&!fetch.includes('urllib.request.Request(location, headers='));
 check("Strict ZIP duplicate/path/kind/file count and complete member checks",fetch.includes("Duplicate ZIP member path")&&fetch.includes("Special or symlink ZIP member")&&fetch.includes("File/directory ZIP path collision")&&fetch.includes('set(entries) == set(files) | {"artifact-bindings.json"}')&&fetch.includes('binding.get("missing") == []'));
 check("Verified ZIP identity retained before collector traversal",collector.indexOf("early_original_zip_fallback()",collector.indexOf("def main()"))<collector.indexOf("preserve_current()",collector.indexOf("def main()"))&&collector.includes('saved == {"dev": actual.st_dev')&&fetch.includes('state["archive_hash_verified"] = True'));
 check("ZIP fallback removed only after complete original links",collector.indexOf("ORIGINAL_LINKED = True",collector.indexOf("def preserve_original"))<collector.indexOf("(OUTPUT / ZIP_FALLBACK).unlink()",collector.indexOf("def preserve_original")));
 check("Expired work deadline does not suppress bounded failure records",collector.includes("def retain_small_failure_sources():")&&collector.slice(collector.indexOf("def retain_small_failure_sources():"),collector.indexOf("def main():")).includes("remaining()")===false&&collector.includes("2 * 1024 * 1024"));
 check("Original239 complete nested carrier retained once",collector.includes('prefix = "original/original239/"')&&collector.includes('copy_exact(directory, name, prefix + name, pin)')&&collector.includes('views["original239_" + key] = prefix + value'));
 check("Raw current export bounds unchanged32/64 MiB and49152",collector.includes("MAX_RAW_FILE = 32 * 1024 * 1024")&&collector.includes("MAX_RAW_TOTAL = 64 * 1024 * 1024")&&collector.includes("RAW_CHUNK = 49152")&&collector.includes('"json_reserialized": False'));
 check("Oversized or missing current raw visibility stays explicit",collector.includes("ARTIFACT_ONLY_EXPLICIT_RAW_BOUND")&&collector.includes("UNAVAILABLE_ORIGINAL_FILE_NOT_PRESERVED")&&collector.includes('"semantic_acceptance_claimed_by_exporter": False'));
 check("Collector never acquires or invokes a proof",!collector.includes("urllib")&&!collector.includes("subprocess")&&!collector.includes("lake build")&&collector.includes('"native_acceptance_claimed_by_collector": False'));

 const expectedResources={restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1};
 check("All unchanged resource limits",same(manifest.resource_limits,expectedResources)&&same(constants.RESOURCE_LIMITS,expectedResources));
 check("Canonical serial kernel and build boundaries",workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&workflow.includes('KERNEL_REPLAY_BATCH_SIZE: "1"')&&workflow.includes("ulimit -t 1800")&&workflow.includes("timeout 1800 python3 -B tools/verify.py"));
 check("All300-second acquisition restoration binding collection phases",occurrences(workflow,"timeout 300 python3 -B")===4&&occurrences(workflow,"ulimit -v 8388608")===6&&workflow.includes("timeout-minutes: 60"));
 check("Imported900 total and60 per file stay explicit",workflow.includes("timeout 900 python3 -B")&&runner.includes("900")&&runner.includes("60")&&runner.includes("start_new_session=True"));
 check("Owned imported process cleanup precedes accepted receipt",runner.includes("killpg")&&runner.includes("except BaseException:")&&runner.includes('"cleanup": cleanup')&&core.includes('cleanup = row["cleanup"]'));
 check("Read-only workflow permissions and one carrier invocation",workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write")&&occurrences(workflow,"/fetch_original239.py")===1&&!workflow.includes("actions/download-artifact"));
 check("Original423 and parent proofs are not new target roots",same(JSON.parse(body("Registry.json"))[constants.APPLICATION_PROJECT].roots,constants.APPLICATION_MODULES)&&!constants.APPLICATION_MODULES.includes(constants.ORIGINAL423.module));
 check("Protected original controls are the exact five paths",same(manifest.protected_control_paths,["lean/lean-toolchain","lean/lakefile.toml","lean/lake-manifest.json","tools/verify.py","tools/lean_source.py"])&&same(manifest.protected_control_sha256,input.control_pins));
 check("Collector follows exact protected control manifest",collector.includes('manifest["protected_control_paths"]')&&!collector.includes("lakefile.lean"));
 check("Full source validator remains exact",same(manifest.source_validator,{path:"tools/lean_source.py",git_blob:"e5be91155c1263d12742047dee17bfc1a831b411"}));
 const sparse=workflow.match(/          sparse-checkout: \|\n([\s\S]*?)      - name:/);
 check("Sparse block exists with cone disabled and depth2",!!sparse&&workflow.includes("sparse-checkout-cone-mode: false")&&workflow.includes("fetch-depth: 2"));
 const patterns=sparse[1].trim().split("\n").map(x=>x.trim());
 check("Exact24-pattern sparse selection",patterns.length===24&&new Set(patterns).size===24&&same(patterns,input.sparse_patterns));
 function covered(path){return patterns.some(pattern=>{
   if(pattern==="**/AGENTS.md")return path==="AGENTS.md"||path.endsWith("/AGENTS.md");
   const p=pattern.replace(/^\//,"");return p.endsWith("/")?path.startsWith(p):path===p;
 });}
 const paths=new Set([
  ...Object.keys(manifest.protected_source_pins),...Object.keys(manifest.owner_pins),
  ...manifest.protected_control_paths,manifest.supplier_central_owner.path,
  manifest.registry_path,manifest.workflow_path,".github/workflows/verify.yml",
  ...Object.keys(manifest.retained_source_blobs).map(m=>"lean/"+m.replace(/\./g,"/")+".lean"),
  ...constants.APPLICATION_SOURCE_INPUTS.flatMap(r=>[r.path,r.canonical_path]),
  ...constants.APPLICATION_IMPORTED_AUDIT_INPUTS.map(r=>r.path),
  ...Object.keys(manifest.helper_blobs).map(p=>inv.packet+"/"+p),
  inv.packet+"/restore_inputs.py",inv.packet+"/candidate-inputs.json",inv.packet+"/workflow.yml"
 ]);
 for(const row of input.source_copies){paths.add(row.path);paths.add(row.canonical_path);}
 for(const row of input.audit_copies)paths.add(row.path);
 check("All explicit current runtime source/control routes covered",![...paths].some(p=>typeof p!=="string"||!covered(p)),{count:paths.size,missing:[...paths].filter(p=>typeof p!=="string"||!covered(p))});
 const ancestorInstructions=new Set(["AGENTS.md"]);
 for(const path of paths){const parts=path.split("/");for(let n=1;n<parts.length;n++)ancestorInstructions.add(parts.slice(0,n).join("/")+"/AGENTS.md");}
 check("All ancestor instruction paths covered by sparse selection",[...ancestorInstructions].every(covered),{count:ancestorInstructions.size});
 const continuation="research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/";
 check("All four current continuation authority files explicit",["continue_original202.py","continue_imported_audits.py","continuation-workflow.yml","continuation-audits/Audit2.lean.txt"].every(p=>patterns.includes("/"+continuation+p)));
 check("Restore source-only library avoids old inactive manifest coupling",!body("native9_inputs.py").includes("def expected_manifest(")&&!body("native9_inputs.py").includes('json.loads(regular_bytes(root, PACKET + "/candidate-inputs.json")')&&core.includes('require(manifest == expected_manifest(core_blob, base)'));
 check("One current prepare/restore/admit entry and fresh after checker",occurrences(workflow,"restore_inputs.py prepare_restore_admit")===1&&occurrences(workflow,"/check.py")===1&&checker.includes("finish_after_and_check"));
 check("Collector and final artifact upload remain unconditional",occurrences(workflow,"if: always()")===2&&workflow.includes("include-hidden-files: true")&&workflow.includes("if-no-files-found: error")&&workflow.includes("retention-days: 30"));
 check("Canonical proof source copies equal effective annex",manifest.source_annex_index===input.annex_index&&manifest.source_annex_peer===input.annex_peer&&same(constants.APPLICATION_BLOBS,Object.fromEntries(input.source_copies.map(r=>[r.module,r.git_blob]))));
 check("Original six and frozen nine remain provenance only",input.preserved_original_six==="97dbbaf44f15cea83573823b72a61c05b926714e"&&input.preserved_frozen_nine==="20d4e1f58b8c74b5feab5a76947c2d11c93065ab");
 check("Root frontend author88 identity retained",inv.root_frontend_authority.index==="8d122c1b15a5c7b310fc4d19564242a84ce58e4a"&&inv.root_frontend_authority.count===88&&files["preflight.py"].before_exists===false&&files["run_imported_audits.py"].before_exists===false);
 check("No new original acquisition or execution by author",same(input.author_actions,{python_execution:false,lean_execution:false,controller_execution:false,original_archive_acquisition:false,provider_log_acquisition:false,ref_mutation:false,math_census:false}));

 const actualEvidence=input.actual239_saved_evidence;
 check("Parent source/run/base from saved independent evidence",actualEvidence.source===parentSpec.source_commit&&actualEvidence.base===parentSpec.base_commit&&actualEvidence.run===parentSpec.run_id&&actualEvidence.job===parentSpec.job_id);
 check("All nine complete raw pins match saved actual239 evidence",same(actualEvidence.receipt_pins,parentSpec.raw_receipt_pins)&&actualEvidence.full_acceptance_raw_readback===false&&actualEvidence.archive_acquisitions===0);
 check("Saved original239 evidence and independent204 retained",actualEvidence.input_git_blob==="87d3d828d965b2cc97c5532ebf1e453a933c7541"&&actualEvidence.independent_review_index==="4e0694017e832486cc59397a1f3426067cac5335"&&actualEvidence.original_log.computed_git_blob==="e84a0a45729e0a1f240205f307fd8a3391c00aff");
 for(const name of ["originalVerification","originalDependencies","originalBinding","originalTrace"]){
   const row=input.supplier_records[name];
   check("Exact saved423 original record "+name,identity(row.text).git_blob===row.git_blob);
 }
 return {
  schema:"p196-native9-complete-host-author-source-verification-v1",
  status:"PASS_SOURCE_ONLY_RUNTIME_UNEXECUTED",
  count:checks.length,
  checks,
  scope:{new_modules:9,new_builds:9,new_FIRST:9,full_endpoints:11,explicit_arguments:120,parent_modules:63,parent_products:441,supplier_modules:1,supplier_products:7,retained_modules:64,retained_products:448,new_products:63,final_products:511,whole_file_pairs:14,literal_stages:stages,literal_positions:positions,sparse_patterns:patterns.length,covered_current_paths:paths.size,ancestor_instruction_paths:ancestorInstructions.size},
  qualifications:[
   "This executable checks immutable source text, complete literal inverses and interface data; it does not execute Python, Lean, controller, filesystem restoration or a provider request.",
   "The actual239 full acceptance and large original receipts remain artifact-only until the sole future carrier intake authenticates every pinned byte.",
   "Original423 replay authority is present in the saved original report; current Foundation/source/product/key equality and installation must still pass at runtime.",
   "The source manifest base and all native9 runtime authority remain NULL. Successful publication and exact readback are not native acceptance."
  ],
  actions:input.author_actions
 };
}
