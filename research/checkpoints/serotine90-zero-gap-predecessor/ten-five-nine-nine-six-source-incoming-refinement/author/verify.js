function verifySixSourcePacket(input) {
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


const checks=[];
const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const equal=(a,b)=>same(canon(a),canon(b));
const ex=new Function("return ("+input.extract_function_source+")")();
const header=new Function("return ("+input.header_extractor_source+")")();
const args=new Function("return ("+input.argument_parser_source+")")();
const f=input.files,c=input.constants,m=input.manifest,p=input.logical_producer,carrier=input.carrier;
for(const [name,row] of Object.entries(f))check("exact file:"+name,git(row.text)===row.pin);
for(const row of input.inverse.files){
 let s=row.before;
 for(const stage of row.stages){
  if(git(s)!==stage.before_git_blob)throw Error(row.name+" stage-before "+(stage.label||stage.name));
  if(stage.spans){
   for(const x of [...stage.spans].reverse()){
    if(s.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error(row.name+" span-before");
    s=s.slice(0,x.offset)+x.after+s.slice(x.offset+x.before.length);
   }
   if(git(s)!==stage.after_git_blob)throw Error(row.name+" span-after");
   continue;
  }
  let at=0,positions=[];while((at=s.indexOf(stage.old,at))!==-1){positions.push(at);at+=stage.old.length;}
  if(!same(positions,stage.positions)||positions.length!==stage.occurrences)throw Error(row.name+" stage-positions "+stage.label);
  s=s.split(stage.old).join(stage.new);
  if(git(s)!==stage.after_git_blob)throw Error(row.name+" stage-after "+stage.label);
 }
 check("whole forward:"+row.name,s===row.after);
 for(const stage of [...row.stages].reverse()){
  if(stage.spans){
   const places=[];let shift=0;
   for(const x of stage.spans){places.push({...x,current:x.offset+shift});shift+=x.after.length-x.before.length;}
   for(const x of places.reverse()){
    if(s.slice(x.current,x.current+x.after.length)!==x.after)throw Error(row.name+" span-inverse");
    s=s.slice(0,x.current)+x.before+s.slice(x.current+x.after.length);
   }
   if(git(s)!==stage.before_git_blob)throw Error(row.name+" span-inverse-identity");
   continue;
  }
  for(let j=stage.positions.length-1;j>=0;j--){
   const at=stage.positions[j]+j*(stage.new.length-stage.old.length);
   if(s.slice(at,at+stage.new.length)!==stage.new)throw Error(row.name+" inverse-position "+stage.label);
   s=s.slice(0,at)+stage.old+s.slice(at+stage.new.length);
  }
  if(git(s)!==stage.before_git_blob)throw Error(row.name+" inverse-identity "+stage.label);
 }
 check("whole inverse:"+row.name,s===row.before);
}
const core=f.core.text,checker=f.checker.text,collector=f.collector.text,workflow=f.workflow.text;
const baseline=input.baseline_core;
const originalNames=[...baseline.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
const newNames=[...core.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
check("20 complete functions",newNames.length===20&&originalNames.length===17);
check("only3 existing function changes",same(originalNames.filter(n=>ex(core,n)!==ex(baseline,n)),["require_application_target_pins","expected_manifest","main"]));
for(const n of originalNames.filter(n=>!["require_application_target_pins","expected_manifest","main"].includes(n)))
 check("byte-exact inherited function:"+n,ex(core,n)===ex(baseline,n));
check("3 new carrier functions",same(newNames.filter(n=>!originalNames.includes(n)),["carrier_metadata","require_carrier211_pins","read_carried_completed_continuation"]));
const originalProducer=JSON.parse(core.match(/CONTINUATION_PRODUCER = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
const oldProducer=JSON.parse(baseline.match(/CONTINUATION_PRODUCER = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
check("original208 producer exact and separate",same(originalProducer,oldProducer)&&equal(originalProducer,p)&&p.run_id===51898600920);
check("outer211 separate data",same(JSON.parse(core.match(/CARRIER211 = json\.loads\(r'''([\s\S]*?)'''\)/)[1]),carrier)&&carrier.run_id===51901881711&&carrier.native_outcomes_required===false);
check("no historical APPLICATION mutation",!/(?:_t|_c)\.APPLICATION_\w+\s*=/.test(core)&&!/(?:setattr|globals\(\)\.update)\((?:_t|_c)/.test(core));
check("old helper imported under non-main guard",core.includes('require(module.__name__ != "__main__"')&&core.includes('PARENT_HELPER_BLOB = "a98c4482e1e198ae16debbeccdb4aefd1d226fc7"'));
check("selected preventive source and exact peer",c.APPLICATION_BLOBS[c.APPLICATION_MODULES[0]]==="ba788edc1f94f8abe57de6ec3d8a7662e0111fbb"&&core.includes('PREVENTIVE_SOURCE_PEER = "87201e6e445a352f67eb449c95a24e2e1a4cf5fa"'));

let allEndpoints=[],allArgs=[];
for(const [ordinal,row] of input.math.entries()){
 const n=row.module;
 check("math exact source:"+ordinal,git(row.source)===row.pin&&c.APPLICATION_BLOBS[n]===row.pin);
 check("math exact audit:"+ordinal,git(row.audit)===row.auditPin&&c.APPLICATION_IMPORTED_AUDIT_INPUTS[ordinal].git_blob===row.auditPin);
 const imports=[...row.source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1].trim());
 check("source imports:"+ordinal,same(imports,c.APPLICATION_IMPORTS[n]));
 check("no source proof holes:"+ordinal,!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(row.source));
 const audits=[...row.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim()).map(x=>x.includes(".")?x:n+"."+x);
 check("ordered source axiom prints:"+ordinal,same(audits,c.APPLICATION_SOURCE_AUDITS[n])&&same(audits,c.APPLICATION_ENDPOINTS[n]));
 check("exact imported file examples:"+ordinal,[...row.audit.matchAll(/^example\b/gm)].length===row.endpoints.length);
 for(const e of row.endpoints){
  const h=header(row.source,e.name),qualified=n+"."+e.name;
  allEndpoints.push(qualified);allArgs.push(args(h).length);
  check("literal full source type:"+qualified,h===c.APPLICATION_PUBLIC_TYPES[qualified]&&args(h).length===c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[qualified]);
  check("one complete source boundary:"+qualified,row.source.split(h+" := by").length-1===1);
  const eh=h.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
  check("one complete imported boundary:"+qualified,row.audit.split(eh+" := by").length-1===1);
  check("full result recorded:"+qualified,c.APPLICATION_RESULT_TYPES[qualified]===e.result);
 }
}
check("six roots and9 full endpoints",c.APPLICATION_MODULES.length===6&&same(allEndpoints,c.APPLICATION_AUDITS)&&allEndpoints.length===9);
check("full arities and106",same(allArgs,[13,10,10,12,9,9,23,10,10])&&allArgs.reduce((a,b)=>a+b,0)===106);
const oldImports=new Set(),edges=[];
for(const n of c.APPLICATION_MODULES)for(const dep of c.APPLICATION_IMPORTS[n]){
 if(c.APPLICATION_MODULES.includes(dep)){edges.push([n,dep]);if(c.APPLICATION_MODULES.indexOf(dep)>=c.APPLICATION_MODULES.indexOf(n))throw Error("DAG order");}
 else oldImports.add(dep);
}
for(const row of input.old_import_sources){
 check("actual imported old source:"+row.module,git(row.source)===row.pin);
 for(const mm of row.source.matchAll(/^import (P196\.[^\n]+)/gm))oldImports.add(mm[1].trim());
}
check("exact3 old import closure",equal([...oldImports].sort(),[...c.APPLICATION_IMPORTED_MODULES].sort())&&oldImports.size===3);
check("exact5 fresh internal edges",edges.length===5&&same(edges,input.contract.closure.fresh_internal_edges));
check("empty fresh standard-import allowance",same(c.APPLICATION_STANDARD_IMPORTS,[]));
const legacy=JSON.parse(input.authorities.legacy_authority.match(/^APPLICATION_ACCEPTED_MODULES = (\[[\s\S]*?^\])/m)[1]);
const extra=JSON.parse(input.authorities.extra_admission.match(/ADDITIONAL_MODULES = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
const old7=input.authorities.parent_manifest.source_modules;
const ordered=[...legacy,...extra,...old7],oldM=input.authorities.old_manifest;
const keys={...oldM.accepted_dependencies,...p.original_first_replay_keys};
check("real34+4+7 list ordering",legacy.length===34&&extra.length===4&&old7.length===7&&same(ordered,input.contract.closure.retained_old_modules));
check("45 original keys and3 projection",Object.keys(keys).length===45&&equal(m.accepted_dependencies,keys)&&equal(m.imported_dependencies,Object.fromEntries(c.APPLICATION_IMPORTED_MODULES.map(n=>[n,keys[n]]))));
check("42 retained-only list exact",same(m.retained_not_imported_modules,ordered.filter(n=>!c.APPLICATION_IMPORTED_MODULES.includes(n)))&&m.retained_not_imported_modules.length===42);
const auth={};for(const n of ordered){const rel=legacy.includes(n)||extra.includes(n)?input.authorities.parent_manifest.original.view_prefixes[oldM.acceptance_authorities[n].donor]+oldM.acceptance_authorities[n].path:input.authorities.parent_manifest.original.original_report;auth[n]={donor:"continuation202",path:p.original202_view+rel};}
check("all45 original report authorities",equal(m.acceptance_authorities,auth));
check("all24 original owner order",same(m.ownership_files,[...oldM.ownership_files,"lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json"])&&m.ownership_files.length===24);
check("all original owner bodies",equal(m.ownership_file_blobs,{...oldM.ownership_file_blobs,"lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json":"70433433d7f306f38dd5ef7f7725d09cbdb7dee2"}));
check("12 helpers retain original9 plus old7wrapper/a98/currentconstants",Object.keys(m.authority_helper_blobs).length===12&&Object.entries(oldM.authority_helper_blobs).every(([k,v])=>m.authority_helper_blobs[k]===v)&&m.authority_helper_blobs[c.APPLICATION_PACKET+"/target_constants.py"]===f.constants.pin);

const helperPaths={...oldM.authority_helper_blobs,
 [p.packet+"/restore_inputs.py"]:"6ddc03aa51c748ae7499374e3d367738414245b9",
 [p.packet+"/continue_original202.py"]:"a98c4482e1e198ae16debbeccdb4aefd1d226fc7",
 [c.APPLICATION_PACKET+"/target_constants.py"]:f.constants.pin};
const sourcePeers=["5654135da72c5d4638206b9933fb0441a6203728","bd4157167cdace3767ff50ffdd7cab953b90ab3c","af534180dc1e9b2d73b96ae984bd43c85057bc83","87201e6e445a352f67eb449c95a24e2e1a4cf5fa"];
const expected={
 base_commit:null,targets:input.math.map(row=>({module:row.module,source_path:"lean/"+row.module.replaceAll(".","/")+".lean",source_git_blob:row.pin,source_checkpoint_path:c.APPLICATION_PACKET+"/"+row.module.split(".").at(-1)+".lean.txt",imports:c.APPLICATION_IMPORTS[row.module],endpoints:c.APPLICATION_ENDPOINTS[row.module]})),
 registry_path:"lean/registry.d/"+c.APPLICATION_PROJECT+".json",registry_key:c.APPLICATION_PROJECT,workflow_path:c.APPLICATION_WORKFLOW,endpoints:c.APPLICATION_AUDITS,
 imported_audit_inputs:c.APPLICATION_IMPORTED_AUDIT_INPUTS,audit_explicit_argument_counts:c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:c.APPLICATION_PUBLIC_TYPES,audit_result_types:c.APPLICATION_RESULT_TYPES,source_audit_declarations:c.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:[],fresh_module_dependencies:c.APPLICATION_FRESH_DEPENDENCIES,
 expected_fresh_modules:6,expected_fresh_replays:6,expected_audited_endpoints:9,expected_imported_project_modules:3,expected_restored_project_modules:45,expected_original_product_count:315,expected_installed_file_count:316,
 accepted_dependencies:keys,imported_dependencies:Object.fromEntries(c.APPLICATION_IMPORTED_MODULES.map(n=>[n,keys[n]])),dependency_donors:Object.fromEntries(ordered.map(n=>[n,"continuation202"])),retained_not_imported_modules:ordered.filter(n=>!c.APPLICATION_IMPORTED_MODULES.includes(n)),acceptance_authorities:auth,
 ownership_files:[...oldM.ownership_files,"lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json"],ownership_file_blobs:{...oldM.ownership_file_blobs,"lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json":"70433433d7f306f38dd5ef7f7725d09cbdb7dee2"},ownership_file_donors:Object.fromEntries(m.ownership_files.map(n=>[n,"continuation202"])),
 support_file_blobs:oldM.support_file_blobs,authority_helper_blobs:helperPaths,donors:[p],acquisition_carrier:carrier,source_peer_indexes:sourcePeers,live_ledger_donor:"continuation202",known_absent_accepted_ledger_keys:oldM.known_absent_accepted_ledger_keys,additional_ledger_membership:"OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",
 provenance_only_modules:[...new Set([...oldM.provenance_only_modules.filter(n=>!c.APPLICATION_IMPORTED_MODULES.includes(n)),...ordered.filter(n=>!c.APPLICATION_IMPORTED_MODULES.includes(n))])],
 resource_limits:{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1},restorer_source_git_blob:f.core.pin};
check("complete39-field independent NULL manifest",Object.keys(m).length===39&&equal(m,expected));
check("sole NULL is current clean base",!JSON.stringify({...m,base_commit:0}).includes(":null"));
check("current contract and manifest helper pins",equal(helperPaths,input.contract.companion_interface.helper_paths)&&same(sourcePeers,input.contract.source_peer_indexes));
const reg=JSON.parse(f.registry.text);
check("exact registry roots/ownership",same(Object.keys(reg),[c.APPLICATION_PROJECT])&&same(reg[c.APPLICATION_PROJECT].roots,c.APPLICATION_MODULES)&&same(reg[c.APPLICATION_PROJECT].modules,c.APPLICATION_MODULES)&&same(reg[c.APPLICATION_PROJECT].endpoints,c.APPLICATION_AUDITS));

const rawPinRows=input.original211_saved_records.find(r=>r.value.status==="ORIGINAL_RECEIPT_IDENTITIES").value;
const collection=input.original211_saved_records.find(r=>r.value.copied_files!==undefined).value;
check("four actual original211 raw pins",equal(carrier.raw_receipt_pins,rawPinRows.pins)&&Object.keys(rawPinRows.pins).length===4);
check("actual19474 payloads42 missing zero custody errors",carrier.expected_bound_payloads===19474&&same(carrier.expected_missing,collection.missing)&&collection.missing.length===42&&collection.copied_files===19474&&same(collection.custody_errors,[]));
check("outer failure metadata not mathematical authority",carrier.status==="BOUND_ORIGINAL211_FAILED_TRANSPORT_CARRIER_ONLY"&&carrier.native_outcomes_required===false);
check("excluded nine modules outside all admitted and fresh modules",carrier.excluded_native_modules.length===9&&!carrier.excluded_native_modules.some(n=>ordered.includes(n)||c.APPLICATION_MODULES.includes(n)));
check("same genuine7514 outer pin only inspected",equal(carrier.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"],p.ledger_pin)&&p.ledger_pin.bytes===7514);
check("exact nested208 view",carrier.original208_view==="original/continuation202/"&&p.original202_view==="original/original205/original/original202/");
check("exact834998 diagnostic identity",carrier.diagnostic_report==="serotine90-actual-four-incoming-prefix-exclusions-verification.json"&&carrier.raw_receipt_pins[carrier.diagnostic_report].computed_git_blob==="5a88cc18637ab1ad653c16b05588226b24a42fb1"&&carrier.raw_receipt_pins[carrier.diagnostic_report].bytes===834998);
const read=ex(core,"read_carried_completed_continuation"),main=ex(core,"main");
for(const [label,text]of[
 ["pin outer binding",'check_pin(raw, p["binding_pin"]'],
 ["exact source identity",'binding["source_commit"] == p["source_commit"]'],
 ["complete failure missing set",'binding["missing"] == p["expected_missing"]'],
 ["no expected missing inside208",'not any(name.startswith(p["original208_view"])'],
 ["exact disk inventory",'disk == set(files) | {"artifact-bindings.json"}'],
 ["full streamed member identities",'_c.stream_record(safe_path(carrier, name)) == pin'],
 ["all original raw records",'for name, pin in p["raw_receipt_pins"].items()'],
 ["only nested logical parent",'inner = safe_path(carrier, p["original208_view"].rstrip("/"))'],
 ["unchanged nested reader",'inner, inner_binding = read_completed_continuation(inner, checkout)'],
 ["explicit four-result interface",'return carrier, binding, inner, inner_binding']])
 check("carrier reader:"+label,read.includes(text));
check("reader imports no carrier code",!/exec_module|spec_from_file_location|subprocess|lake|install_exact/.test(read));
check("main uses four-result interface",main.includes("carrier, carrier_binding, directory, binding = read_carried_completed_continuation(carrier, root)")&&main.includes("parent = validate_completed_continuation(root, directory, binding)"));
check("only inner208 old315 selected",main.includes("selected = validate_selected_inputs(parent, parser)")&&main.includes("original_ledger_raw = parent[\"ledger_raw\"]")&&main.includes("install = {name: selected[m][name] for m in APPLICATION_ACCEPTED_MODULES for name in build_paths(m)}"));
check("six42 products absent before compile",main.includes('len(target_products) == 42')&&main.includes('not safe_path(root, name).exists(), "Fresh target product already exists: "'));
check("315 originals and genuine316 installation",main.includes('len(install) == 315')&&main.includes('install[LEDGER] = original_ledger_raw')&&main.includes('len(install) == 316'));
check("new intake execution counters0",["compiler_invocations","lake_build_invocations","kernel_replay_invocations","ledger_entries_synthesized","source_overwrites"].every(n=>main.includes('"'+n+'": 0')));

const preflight=f.preflight.text,runner=f.imported_runner.text;
for(const [label,text]of[
 ["6 selected native modules",'report["phases"]["build"]["selected_module_count"] == 6'],
 ["6 first requested replays",'replay["module_count"] == replay["requested_replay_count"] == 6'],
 ["no old official replay",'replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0'],
 ["9 full registered endpoints",'report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 9'],
 ["42 fresh products",'set(new_products) == target_products and len(new_products) == 42'],
 ["357 full audit products",'len(all_products) == 357'],
 ["315 current original stats",'t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name]'],
 ["genuine ledger plus six keys",'assert ledger == {**original_ledger, **new_keys}'],
 ["same original exact token guard",'r"(?<![A-Za-z0-9_.])" + re.escape(module)'],
 ["all four build verbs",'("Built ", "Rebuilt ", "Building ", "Compiling ")'],
 ["raw parent acceptance whole20",'parent["acceptance"]["complete_imported_examples"] == 20'],
 ["original restored full315",'parent["acceptance"]["all315_original_bytes_and_continuation_stats_unchanged"] is True'],
 ["separate carrier receipt",'manifest["acquisition_carrier"] == intake["acquisition_carrier"] == t.carrier_metadata()'],
 ["no outer211 requested source",'not (set(t.CARRIER211["excluded_native_modules"]) & set(report["requested_build_modules"]))'],
 ["honest zero outer211 proof admission",'"outer211_new_proof_results_admitted": 0'],
 ["full acceptance separate stdout",'STDOUT_INDEX_OF_COMPLETE_ARTIFACT_ACCEPTANCE']])
 check("final checker:"+label,checker.includes(text));
check("intake/checker retain357 audit stat maps",checker.includes('full_audits["all357_product_fingerprints_before"] == full_audits["all357_product_fingerprints_after"]')&&runner.includes('"all357_product_fingerprints_before":before')&&runner.includes('receipt["all357_product_fingerprints_after"] = after'));
check("runner exact9 endpoint schema",runner.includes('"p196-ten-five-nine-nine-six-source-incoming-refinement-full-imported-audits-v1"')&&runner.includes('"ALL_NINE_FULL_IMPORTED_EXAMPLES_PASSED"'));
check("runner6 files9 examples106",runner.includes("len(inputs) == 6")&&runner.includes("== [13,10,10,12,9,9,23,10,10]")&&runner.includes("== 106"));
check("full header plus delimiter in all source consumers",[core,preflight,checker,runner].every(x=>x.includes('header + " := by"')||x.includes('public + " := by"')));
check("runner has no product-output options",runner.includes('command = ["lake", "env", "lean", str(local)]')&&!/command\s*=\s*\[[^\n]*(?:"-o"|"-i"|"-c")/.test(runner));
check("runner accepted compilations and kernel replay zero",runner.includes('"accepted_input_compilations":0, "kernel_replay_invocations":0'));
check("runner total900 perfile60 and currentledger bytes",runner.includes('limits["imported_audit_wall_seconds"] == 900')&&runner.includes('limits["audit_file_wall_seconds"] == 60')&&runner.includes('assert t.regular_bytes(root,t.LEDGER) == ledger_before'));
check("preflight exact39 carrier source review fields",preflight.includes("assert len(manifest) == 39")&&preflight.includes('manifest["acquisition_carrier"] == t.carrier_metadata()')&&preflight.includes('len(manifest["source_peer_indexes"])')&&preflight.includes("== 4"));
check("collector copies complete physical donor once",collector.includes('prefix = "original/carrier211/"')&&collector.includes('for name in sorted(set(original_files) | {"artifact-bindings.json"}):')&&(collector.match(/copy\(t\.safe_path\(carrier, name\), prefix \+ name, link_original=True\)/g)||[]).length===1);
check("collector logical208 authority path is deeper",collector.includes('"continuation202": prefix + t.CARRIER211["original208_view"]')&&collector.includes('copied.get(view_prefixes["continuation202"] + name)'));
check("collector binds actual outer receipt",collector.includes('t.check_pin(original_raw, t.CARRIER211["binding_pin"]')&&collector.includes('"acquisition_carrier": t.carrier_metadata()'));
check("live checked products copied separately",collector.includes("shutil.copyfile(source, destination)")&&collector.includes("os.link(source, destination)")&&collector.includes("link_original=False"));
check("raw208 bounded export kept at inner path",collector.includes('raw = t.regular_bytes(directory, name)')&&collector.includes('assert len(raw) <= 512 * 1024')&&collector.includes('<= 1024 * 1024'));
check("one exact211 report17 chunks",collector.includes('assert len(raw) == 834998')&&collector.includes('assert len(chunks) == 17')&&collector.includes('carrier_report_name = t.CARRIER211["diagnostic_report"]'));
check("raw report exported without JSON rewrite",collector.includes('"data": base64.b64encode(chunk).decode("ascii")')&&collector.includes('"json_reserialization": False')&&collector.includes('"mathematical_acceptance_claim": False'));
check("raw export40 chunks1833557 bytes",Math.ceil(344663/49152)+Math.ceil(255867/49152)+Math.ceil(398029/49152)===23&&Math.ceil(834998/49152)===17&&344663+255867+398029+834998===1833557);

check("workflow no placeholders",!workflow.includes("PENDING_EXACT"));
check("one physical artifact download", (workflow.match(/uses: actions\/download-artifact@v4/g)||[]).length===1&&workflow.includes("steps.input_pins.outputs.carrier211_id")&&workflow.includes("steps.input_pins.outputs.carrier211_run")&&!workflow.includes("steps.input_pins.outputs.continuation202_id"));
check("workflow actual211 metadata exact",workflow.includes("(17894378096,51901881711,160467011697,1)")&&workflow.includes("1583817843")&&workflow.includes(carrier.artifact.sha256));
check("workflow old208 guard remains provenance only",workflow.includes("(17892881541,51898600920,160456502120,1)")&&workflow.includes("d=t.producer_metadata('continuation202')")&&workflow.includes("c=t.carrier_metadata()"));
check("workflow native invocation exactly1",(workflow.match(/python3 -B tools\/verify\.py/g)||[]).length===1);
check("workflow restoration300",workflow.includes("ulimit -t 300")&&workflow.includes("timeout 300 python3 -B"));
check("workflow native1800",workflow.includes("ulimit -t 1800")&&workflow.includes("timeout 1800 python3 -B tools/verify.py"));
check("workflow imported900 andjob60",workflow.includes("timeout 900 python3 -B")&&workflow.includes("timeout-minutes: 60"));
check("workflow8GiBserial andisolated host",workflow.includes("ulimit -v 8388608")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes("usage.free>=8*1024**3")&&workflow.includes("=='github-hosted'"));
check("workflow exact branch and unchanged guarded installer",workflow.includes("branches: [research/serotine90-zero-gap-predecessor-20261224]")&&workflow.includes("curl --fail --show-error --location --retry 3 --retry-all-errors --retry-delay 2 --retry-max-time 90 --connect-timeout 15 --max-time 45")&&workflow.includes('test -x "$HOME/.elan/bin/lake"'));
for(const [name,key]of[["preflight.py","preflight"],["check.py","checker"],["collect_evidence.py","collector"],["run_imported_audits.py","imported_runner"]])
 check("workflow exact companion:"+name,workflow.includes("'"+name+"':'"+f[key].pin+"'"));
check("workflow exact full106 vector",workflow.includes("[13,10,10,12,9,9,23,10,10]")&&workflow.includes("expected_imported_project_modules']==3"));
const globals=new Set([...core.matchAll(/^([A-Za-z_]\w*)\s*=/gm)].map(x=>x[1]));
newNames.forEach(n=>globals.add(n));Object.keys(c).forEach(n=>globals.add(n));
for(const n of ["sha","record","git_blob","source_path","object_stem","build_paths","safe_path","regular_bytes","check_record","parse_json","replay_key","validate_report","write_receipt","install_exact","installed_file_fingerprint","declared_audits","load_pinned_parser","TOOLCHAIN","CONTROLS","CONTROL_PINS","LEDGER","FOUNDATION","AXIOMS"])globals.add(n);
const apiNames=[...new Set([preflight,checker,collector,runner,workflow].flatMap(s=>[...s.matchAll(/\bt\.([A-Za-z_]\w*)/g)].map(x=>x[1])))].sort();
check("every companion t API resolves",apiNames.every(n=>globals.has(n)),{count:apiNames.length,missing:apiNames.filter(n=>!globals.has(n))});
const reads=[...new Set([...checker.matchAll(/\bintake\["([^"]+)"\]/g)].map(x=>x[1]))].sort();
const writes=new Set([...main.matchAll(/state\["([^"]+)"\]\s*=/g)].map(x=>x[1]));
const stateBlock=main.slice(main.indexOf("state = {"),main.indexOf("write_receipt(receipt, state)"));
for(const mm of stateBlock.matchAll(/"([A-Za-z_]\w*)":/g))writes.add(mm[1]);
check("all current intake fields are authored",reads.every(n=>writes.has(n)),{count:reads.length,missing:reads.filter(n=>!writes.has(n))});
const importedReads=[...new Set([...checker.matchAll(/\bfull_audits\["([^"]+)"\]/g)].map(x=>x[1]))].sort();
const importedFields=new Set([...runner.matchAll(/receipt\["([^"]+)"\]\s*=/g)].map(x=>x[1]));
const receiptBlock=runner.slice(runner.indexOf("receipt = {"),runner.indexOf("receipt_path ="));
for(const mm of receiptBlock.matchAll(/"([A-Za-z_]\w*)":/g))importedFields.add(mm[1]);
check("all imported receipt fields are authored",importedReads.every(n=>importedFields.has(n)),{count:importedReads.length,missing:importedReads.filter(n=>!importedFields.has(n))});

function balancedPython(s){
 let stack=[],quote=null,triple=false,comment=false;
 for(let n=0;n<s.length;n++){
  const ch=s[n];
  if(comment){if(ch==="\n")comment=false;continue;}
  if(quote){
   if(ch==="\\"){n++;continue;}
   if(triple){if(s.slice(n,n+3)===quote.repeat(3)){n+=2;quote=null;triple=false;}}
   else if(ch===quote)quote=null;
   continue;
  }
  if(ch==="#"){comment=true;continue;}
  if(ch==="'"||ch==='"'){quote=ch;triple=s.slice(n,n+3)===ch.repeat(3);if(triple)n+=2;continue;}
  if("([{".includes(ch))stack.push(ch);
  if(")]}".includes(ch)){const p=stack.pop();if("([{".indexOf(p)!==")]}".indexOf(ch))return false;}
 }
 return !quote&&stack.length===0;
}
for(const name of ["core","checker","collector","preflight","imported_runner","constants"])
 check("balanced Python delimiters/strings:"+name,balancedPython(f[name].text));
function envelopeFields(b){
 return b.source_commit===carrier.source_commit&&String(b.run_id)===String(carrier.run_id)&&
 String(b.run_attempt)===String(carrier.run_attempt)&&same(b.missing,carrier.expected_missing)&&
 same(b.custody_errors,[])&&equal(b.preserved_original_view_prefixes,{continuation202:carrier.original208_view})&&
 b.bound_payload_count===19474&&!b.extra_disk_member&&!b.symlink&&!b.missing_inside208;
}
const fixture={source_commit:carrier.source_commit,run_id:carrier.run_id,run_attempt:1,
 missing:carrier.expected_missing,custody_errors:[],preserved_original_view_prefixes:{continuation202:carrier.original208_view},
 bound_payload_count:19474,extra_disk_member:false,symlink:false,missing_inside208:false};
check("synthetic field model valid failed carrier",envelopeFields(fixture));
for(const [name,patch]of[
 ["wrong source",{source_commit:p.source_commit}],["wrong run",{run_id:p.run_id}],["wrong attempt",{run_attempt:2}],
 ["erased original failure missing set",{missing:[]}],["reordered missing paths",{missing:[...carrier.expected_missing].reverse()}],
 ["custody error",{custody_errors:[{error:"changed"}]}],
 ["shallow inner path",{preserved_original_view_prefixes:{continuation202:"original/original202/"}}],
 ["wrong payload count",{bound_payload_count:18964}],["extra unbound member",{extra_disk_member:true}],
 ["symlink",{symlink:true}],["missing nested208",{missing_inside208:true}]
])check("synthetic envelope rejection:"+name,!envelopeFields({...fixture,...patch}));
const logicalAuthority=p.original202_view+"serotine90-actual-incoming-prefix-exclusions-intake.json";
check("actual nested preserved authority path",("original/carrier211/"+carrier.original208_view+logicalAuthority).startsWith("original/carrier211/original/continuation202/original/original205/original/original202/"));
check("only base deferred; no future provider pin fabricated",carrier.expected_bound_payloads===19474&&carrier.artifact.id===17894378096&&m.base_commit===null);
check("author source-only execution scope",equal(input.execution,{native:0,provider:0,artifact:0,refs:0,python:0,lean:0}));
return {
 schema:"p196-six-source-first-native-controller-author-verification-v1",
 status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_BASE_NULL":"FAIL",
 passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,
 interfaces:{t_apis:apiNames,intake_fields:reads,imported_receipt_fields:importedReads},
 full_scope:{fresh:6,first_replays:6,endpoints:9,explicit_arguments:106,actual_imported:3,restored:45,old_products:315,installed_files:316,owners:24,new_products:42,all_products:357},
 qualifications:{runtime_execution:false,original_archive_acquired:false,synthetic_envelope_model_only:true,raw_runtime_records_validated_by_future_host:true,no_mathematical_or_native_acceptance_claim:true}
};
}
