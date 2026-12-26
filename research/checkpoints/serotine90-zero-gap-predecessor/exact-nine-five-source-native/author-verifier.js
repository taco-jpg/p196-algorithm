/* Source-only verification. No Python, Lean, archive or provider execution. */
function verifyExactNineNative5Host(input,U) {
"use strict";
const checks=[];
function ok(name,value,detail){checks.push({name,pass:value===true,...(detail===undefined?{}:{detail})});}
function same(a,b){
 if(a===b)return true;
 if(typeof a!==typeof b||a===null||b===null||typeof a!=="object")return false;
 if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));
 const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return same(ka,kb)&&ka.every(k=>same(a[k],b[k]));
}
function positions(s,n){if(n==="")return s===""?[0]:[];const p=[];let at=0;while((at=s.indexOf(n,at))>=0){p.push(at);at+=n.length;}return p;}
function replaceAt(s,from,to,ps){
 for(let i=ps.length-1;i>=0;i--){const at=ps[i];if(s.slice(at,at+from.length)!==from)throw Error("Position does not match selected span");s=s.slice(0,at)+to+s.slice(at+from.length);}
 return s;
}
function ident(s){return U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));}
function body(s,name){
 const m=new RegExp("^def "+name+"\\(","m").exec(s);if(!m)throw Error("Missing function "+name);
 const lines=s.slice(m.index).split("\n");let end=lines[0].length+1;
 for(let i=1;i<lines.length;i++){if(lines[i].trim()&&!/^[ \t]/.test(lines[i]))return s.slice(m.index,m.index+end).trimEnd()+"\n";end+=lines[i].length+1;}
 return s.slice(m.index).trimEnd()+"\n";
}
function has(s,parts){return parts.every(p=>s.includes(p));}
const inv=input.inverse,F=Object.fromEntries(inv.files.map(f=>[f.name,f])),text=n=>F[n].selected_content;
ok("source-only operations",same(input.operations,{provider_requests:0,native_runs:0,ref_changes:0,raw267_receipts_acquired:false}));
let stages=0,locations=0,cs=0,cp=0;
for(const [group,rows] of [["file",inv.files],["historical",inv.derived_historical_components]]){
 for(const f of rows){
  const label=group+":"+f.name;let s=f.original_content,n=0;
  ok(label+":original identity",same(ident(s),f.original_identity));
  for(let i=0;i<f.stages.length;i++){
   const a=f.stages[i],ps=positions(s,a.from);
   ok(label+":stage"+i+":input",ps.length===a.occurrences&&same(ps,a.from_positions_utf16));
   const next=replaceAt(s,a.from,a.to,a.from_positions_utf16);
   ok(label+":stage"+i+":output",same(a.from_positions_utf16.map((p,j)=>p+j*(a.to.length-a.from.length)),a.to_positions_utf16)&&a.to_positions_utf16.every(p=>next.slice(p,p+a.to.length)===a.to));
   ok(label+":stage"+i+":inverse",replaceAt(next,a.to,a.from,a.to_positions_utf16)===s);s=next;n+=a.occurrences;
  }
  ok(label+":complete forward",s===f.selected_content);
  ok(label+":selected identity",same(ident(s),f.selected_identity));
  for(let i=f.stages.length-1;i>=0;i--){const a=f.stages[i];s=replaceAt(s,a.to,a.from,a.to_positions_utf16);}
  ok(label+":complete inverse",s===f.original_content);
  ok(label+":totals",f.stage_count===f.stages.length&&f.position_count===n);
  if(group==="file"){stages+=f.stages.length;locations+=n;}else{cs+=f.stages.length;cp+=n;}
 }
}
ok("26 whole pairs / 139 stages / 174 positions",inv.files.length===26&&stages===139&&locations===174);
ok("6 historical components / 30 stages / 35 positions",inv.derived_historical_components.length===6&&cs===30&&cp===35);
ok("literal inverse totals",same(inv.counts,{files:26,file_stages:139,file_positions:174,historical_components:6,historical_component_stages:30,historical_component_positions:35}));
const C=input.constants,M=JSON.parse(text("candidate-inputs.json")),S=JSON.parse(text("original267-spec.json"));
const cm=/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/.exec(text("target_constants.py"));
ok("complete constants serialization",!!cm&&same(JSON.parse(cm[1]),C));


const sourcePins=["6f88809f4c761d124fe950c89da05fae7a67d188","184faef08ac69a9995ccfd8463ed41f31edd6ed2","3f2d1a5bcb983d41515878edcabbe8a6255d7e7d","d74b60f151829f8ce075ea309273dfcc72361f08","6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d"];
const auditPins=["02b232677a4c4de426dab155bfb10c95502ebb6f","1680e29d6bbec63152ee26b330af09ae0c9d221d","b7cd65f46dd17a4d8668dc736ab6f0b23716e77d","fee09f442a309d373925cf69e6492431896a6f4c","6d0905d11f4bc7eeb58b15493e45d90df02f134e"];
const arities=[13,10,12,9,9];
ok("exact five source pins",same(C.APPLICATION_SOURCE_INPUTS.map(x=>x.git_blob),sourcePins));
ok("exact five audit pins",same(C.APPLICATION_IMPORTED_AUDIT_INPUTS.map(x=>x.git_blob),auditPins));
ok("five complete endpoints / 53 explicit arguments",same(C.APPLICATION_AUDITS.map(e=>C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),arities)&&arities.reduce((a,b)=>a+b,0)===53);
for(let i=0;i<5;i++){
 const r=C.APPLICATION_SOURCE_INPUTS[i],ar=C.APPLICATION_IMPORTED_AUDIT_INPUTS[i],e=C.APPLICATION_AUDITS[i],
  s=text("sources/"+r.module.split(".").pop()+".lean.txt"),aud=text("audits/Audit"+i+".lean.txt"),
  h=C.APPLICATION_PUBLIC_TYPES[e],target=input.source_package.targets[i];
 ok("target"+i+":full source pin and length",ident(s).computed_git_blob===r.git_blob&&ident(s).bytes===r.bytes);
 ok("target"+i+":full audit pin and length",ident(aud).computed_git_blob===ar.git_blob&&ident(aud).bytes===ar.bytes);
 ok("target"+i+":unchanged source-package bodies",r.git_blob===target.source_git_blob&&ar.git_blob===target.imported_audit_git_blob);
 ok("target"+i+":complete public theorem boundary",positions(s,h+" := by").length===1);
 ok("target"+i+":complete imported example boundary",positions(aud,ar.full_example_headers[0]+ar.proof_delimiters[0]).length===1);
 ok("target"+i+":full arity/result retained",same(ar.explicit_arguments,[arities[i]])&&ar.endpoints[0]===e&&h.includes(C.APPLICATION_RESULT_TYPES[e]));
 ok("target"+i+":one unspecialized example",[...aud.matchAll(/^example\b/gm)].length===1);
 ok("target"+i+":exact imports",same([...s.matchAll(/^import ([^\r\n]+)$/gm)].map(m=>m[1]),C.APPLICATION_IMPORTS[r.module]));
 ok("target"+i+":no unchecked proof construct",!/\b(sorry|admit|unsafe|axiom)\b/.test(s.replace(/--[^\n]*/g,"").replace(/\/-[\s\S]*?-\//g,"")));
}
ok("R134 direct-term audit delimiter retained",same(C.APPLICATION_AUDITS.map(e=>C.APPLICATION_AUDIT_DELIMITERS[e]),[" := by"," := by"," :="," := by"," := by"]));
const graph=new Map(C.APPLICATION_SOURCE_GRAPH.map(r=>[r.module,r])),seen=new Set(['Std',...C.APPLICATION_STANDARD_IMPORTS]);
ok("15 physical nodes / 13 mathematical nodes",graph.size===15&&C.APPLICATION_COMPILE_CLOSURE.length===13);
ok("10 accepted retained / 8 mathematical imports",C.APPLICATION_ACCEPTED_MODULES.length===10&&C.APPLICATION_IMPORTED_MODULES.length===8);
ok("both accepted native2 modules custody-only",C.NATIVE2_RETAINED_MODULES.length===2&&C.NATIVE2_RETAINED_MODULES.every(m=>C.APPLICATION_ACCEPTED_MODULES.includes(m)&&!C.APPLICATION_COMPILE_CLOSURE.includes(m)));
for(const module of C.APPLICATION_COMPILE_CLOSURE){const node=graph.get(module);ok("topological closure:"+module,!!node&&node.imports.every(m=>seen.has(m)));seen.add(module);}
ok("effective accepted679 source",graph.get("P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile").git_blob==="679145c7099c9b240474804fc64104377522ada9");
ok("no failed historical15e selected",!C.APPLICATION_SOURCE_GRAPH.some(r=>r.git_blob==="15e214da28e9a557f919cde2f104b6cb99f9d033"));
ok("70 retained / 35 fresh / 105 disjoint products",C.APPLICATION_RETAINED_PRODUCT_PATHS.length===70&&C.APPLICATION_FRESH_PRODUCT_PATHS.length===35&&new Set([...C.APPLICATION_RETAINED_PRODUCT_PATHS,...C.APPLICATION_FRESH_PRODUCT_PATHS]).size===105);
ok("literal resource limits",same(C.RESOURCE_LIMITS,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1}));
ok("Foundation remains separately accepted / absent in raw ledger",C.FOUNDATION_KNOWN_ABSENT_FROM_PARENT_LEDGER===true);
ok("genuine267 baseline11217 bytes",C.ORIGINAL267_LEDGER.bytes===11217&&C.ORIGINAL267_LEDGER.computed_git_blob==="be5210a179040ecfaf90095d291ab8bba233b685");
ok("FiveTwoG exact accepted source and key",C.FIVE_TWO_SOURCE.git_blob==="25137efc804f29b5b1fdb1571764fd975dac8db3"&&C.FIVE_TWO_KEY==="41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020");
ok("FiveTwoG seven original products",C.FIVE_TWO_PRODUCTS.length===7&&C.FIVE_TWO_PRODUCTS.reduce((a,b)=>a+b.bytes,0)===165282);
ok("unread raw-ledger qualification",same(input.raw_ledger_readback,{original239:false,original257:false,original267:false,five_two_current_membership:null}));
ok("original267 independent204 remains scoped",input.acceptance_peer.independent_pass===204&&input.acceptance_peer.actual_scope.current_artifact_independently_acquired===false);
for(const owner of input.owner_evidence){
 ok("owner full original identity:"+owner.pin.path,ident(owner.source_record.content).computed_git_blob===owner.pin.git_blob);
 const parsed=JSON.parse(owner.source_record.content),entry=owner.pin.central?parsed.projects[owner.pin.project]:parsed[owner.pin.project];
 ok("owner exact selected project:"+owner.pin.path,same(entry,owner.entry)&&owner.pin.modules.every(m=>entry.modules.includes(m)));
}
ok("all five exact accepted owners",input.owner_evidence.length===5&&same(input.owner_evidence.map(x=>x.pin),C.APPLICATION_OWNER_PINS));


const reader=text("original267_authority.py"),core=text("restore_inputs.py"),fetch=text("fetch_original267.py"),
 collector=text("collect_evidence.py"),runner=text("run_imported_audits.py"),preflight=text("preflight.py"),wf=text("workflow.yml");
const p=S.parent,peer=input.acceptance_peer;
ok("one exact original267 carrier/source/run/job",
 p.source_commit===peer.original.source&&p.base_commit===peer.original.base&&p.run_id===51973228699&&
 p.job_id===160692674355&&p.run_attempt===1&&p.artifact.id===17922041228&&p.artifact.bytes===2319119255&&
 p.artifact.sha256==="b223f26d4f8bd881f06de58dc951aa29db336739b45a9849c6cc6505467fb9ad");
ok("complete 531 payloads / 532 ZIP members",p.payload_files===531&&p.zip_files===532&&same(p.expected_missing,[]));
ok("exact actual267 binding",same(p.binding,((r)=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256}))(peer.actual_collector.binding)));
ok("all nine accepted267 key identities",same(S.historical.accepted_module_keys,peer.accepted_nine_module_authority.source_bound_accepted_object_keys));
ok("original267 raw receipts explicitly not previously acquired",S.historical.current_raw_record_bodies_previously_read===false);
for(const [path,pin] of Object.entries(S.historical.raw_known_records)){
 const found=Object.values(peer.raw_current_receipt_pointers).find(r=>r.computed_git_blob===pin.computed_git_blob)||
   (peer.evidence_read.bound_manifest.git_blob===pin.computed_git_blob?peer.evidence_read.bound_manifest:null);
 ok("saved actual raw pointer:"+path,!!found&&found.bytes===pin.bytes&&found.sha256===pin.sha256);
}
for(const f of inv.derived_historical_components){
 ok("selected historical component included:"+f.name,reader.includes(f.selected_content.trimEnd()));
 let originalBound;
 if(f.name.endsWith("complete_original_after_and_acceptance")){
  const spans=f.original_content.split("\n\n    result = ");
  const dedented=input.baselines.core.replace(/^    /gm,"");
  originalBound=spans.length===2&&dedented.includes(spans[0].trimEnd())&&
   dedented.includes("    result = "+spans[1].trimEnd());
 }else originalBound=(f.baseline_blob==="388f4fc17b15e0dd8d6a5cbf604e4f13a386039d"?input.baselines.reader:input.baselines.core).includes(f.original_content.trimEnd());
 ok("authentic historical source component:"+f.name,originalBound);
}
ok("entire historical after/acceptance constructors explicitly equal",
 has(reader,['after_observed == after','acceptance_observed == result'])||
 has(reader,['== after,','== result,']));
ok("historical originals never authorize from selected receipts alone",
 has(reader,["outer = inspect_carrier(","old = a.authenticate_current_inputs(root, remaining)",
 "a.require_live_authority(old)","parent = authenticate_original267(root, outer, old)",
 "growth = authenticate_five_two(root, data, foundation, parent)"]));
ok("opaque same-process live capability",
 has(reader,["_LIVE_AUTHORITY = object()",'"_live_authority": _LIVE_AUTHORITY','authority.get("_live_authority") is _LIVE_AUTHORITY']));
ok("whole original carrier zip path/name/duplicates checked",
 has(reader,["a.zip_members(z, 532, remaining)",'actual == wanted and len(actual) == 531',
 '"all532_names_sizes_and_raw_identities_authenticated": True']));
ok("FiveTwoG current/historical exact source and owner",
 has(body(reader,"authenticate_five_two"),['raw == regular_bytes(root, n.FIVE_TWO_SOURCE["path"])',
 'owner_raw == regular_bytes(root, n.FIVE_TWO_OWNER["path"])',
 'project["endpoint_modules"][endpoint] == n.FIVE_TWO']));
ok("FiveTwoG exact seven original products and key",
 has(body(reader,"authenticate_five_two"),['len(products) == 7','sum(map(len, products.values())) == 165282',
 'n.TOOLCHAIN.encode("utf-8") + products[stem + ".olean"]','products[stem + ".trace"]',
 'key == n.FIVE_TWO_KEY']));
ok("FiveTwoG membership must preexist in both genuine ledgers",
 has(body(reader,"authenticate_five_two"),['foundation["ledger"].get(n.FIVE_TWO) == key','parent["ledger"].get(n.FIVE_TWO) == key']));
ok("accepted FiveTwoG not mislabeled as original239 FIRST",
 has(body(reader,"authenticate_five_two"),['n.FIVE_TWO not in replay["accepted_module_keys"]','"new_original239_first_claimed": False']));
ok("same Foundation all seven byte products and toolchain",
 has(body(reader,"authenticate_five_two"),['for pin in n.FOUNDATION_PRODUCTS:',
 'parent["products"][name] == foundation["products"][name]','foundation["key"] == n.FOUNDATION_KEY',
 'foundation["selected_data"]["lean/lean-toolchain"].decode("utf-8").strip() == n.TOOLCHAIN']));
const original239=U.parseLosslessJSON(input.original239.imported.content).value;
const original239Report=U.parseLosslessJSON(input.original239.verification.content).value;
ok("exact published239 full-imported source record",ident(input.original239.imported.content).computed_git_blob==="f39eb381bcf1eb797dac5371f6213021b762a499");
ok("exact published239 canonical source record",ident(input.original239.verification.content).computed_git_blob==="a30724860f17b056743485e02943c2986f4a894a");
ok("original239 source binding is actual FiveTwoG",original239Report.source_modules_sha256[C.FIVE_TWO]===C.FIVE_TWO_SOURCE.sha256);
ok("original239 full441 before/after inventory",Object.keys(original239.all441_product_fingerprints_before).length===441&&Object.keys(original239.all441_product_fingerprints_after).length===441);
for(const pin of C.FIVE_TWO_PRODUCTS){
 const before=original239.all441_product_fingerprints_before[pin.path],after=original239.all441_product_fingerprints_after[pin.path];
 ok("FiveTwoG lossless historical epoch:"+pin.path,U.equalLosslessValues(before,after));
}
ok("restoration uses untouched actual267 ledger",
 has(body(core,"prepare_restore_admit"),['a.require_live_authority(authority)','install = {**authority["products"], LEDGER: authority["ledger_raw"]}',
 'len(install) == 71 and len(authority["products"]) == 70','regular_bytes(root, LEDGER) == authority["ledger_raw"]']));
const prep=body(core,"prepare_restore_admit");
ok("live authentication precedes every installation",
 prep.indexOf("authority = a.authenticate_inputs")<prep.indexOf("install_exact(")&&
 prep.indexOf("a.require_live_authority(authority)")<prep.indexOf("install_exact("));
ok("genuine newly measured70 epoch before native",
 has(prep,['before = fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)','len(before) == 70',
 '"installed_dependency_fingerprints": before','c.require_fresh_products_absent(root)']));
ok("after phase reauthenticates original inputs",body(core,"finish_after_and_check").includes("a.authenticate_inputs(root, remaining)"));
ok("all70 stat and byte fingerprints preserved through native",
 has(body(core,"finish_after_and_check"),['old_after == intake["installed_dependency_fingerprints"]','len(old_after) == 70']));
ok("only five genuine new FIRST keys may extend current ledger",
 has(body(core,"validate_current_canonical"),['ledger == {**parent["ledger"], **keys}',
 'FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger','ledger.get(FIVE_TWO) == FIVE_TWO_KEY',
 'replay["accepted_module_keys"] == keys','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0']));
ok("accepted compilation rejected and final105 required",
 has(body(core,"validate_current_canonical"),['unexpected == []','len(final) == 105']));
ok("complete current105 before/after imported equality",
 has(body(core,"validate_full_imported"),['before == after == canonical["final_fingerprints"]','len(after) == 105']));


const mf=body(core,"expected_manifest"),expr=mf.slice(mf.indexOf("    return ")+11).trim();
const erased=expr.replace(/"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'/g,'""');
const allowed=new Set([...Object.keys(C),"copy","deepcopy","list","a","SPEC","CARRIER","HELPER_BLOBS","restorer_blob","base_commit","True","False","None"]);
const tokens=[...erased.matchAll(/[A-Za-z_]\w*/g)].map(m=>m[0]);
ok("manifest projection is a bounded literal data expression",tokens.every(t=>allowed.has(t))&&!/;|=>|\x60|__/.test(erased));
if(!tokens.every(t=>allowed.has(t)))throw Error("Unrecognized manifest expression token");
const clone=x=>JSON.parse(JSON.stringify(x));
const scope={...C,copy:{deepcopy:clone},list:clone,a:{a:{SPEC:input.historical_spec}},
 SPEC:S,CARRIER:S,HELPER_BLOBS:M.helper_blobs,restorer_blob:F["restore_inputs.py"].selected_identity.computed_git_blob,base_commit:null};
const projected=Function(...Object.keys(scope),"return ("+expr.replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null")+");")(...Object.values(scope));
ok("complete67-field actual source manifest projection",Object.keys(M).length===67&&same(projected,M));
ok("all future runtime authority absent",M.base_commit===null&&Object.values(M.current_runtime_authority).every(v=>v===null||v===false)&&Object.values(S.future_runtime).every(v=>v===null||v===false));
for(const [name,pin]of Object.entries(M.helper_blobs)){
 ok("current helper binding:"+name,!!F[name]&&F[name].selected_identity.computed_git_blob===pin&&core.includes('"'+name+'": "'+pin+'"'));
}
ok("13 current helper bindings",Object.keys(M.helper_blobs).length===13);
ok("immutable27 historical helper bindings",Object.keys(M.historical_helper_blobs).length===27&&same(M.historical_helper_blobs,S.historical.helper_pins));
ok("historical spec remains selected as immutable lineage",S.historical.spec_git_blob===input.historical_spec_identity.computed_git_blob);
const reg=JSON.parse(text("Registry.json"))[C.APPLICATION_PROJECT];
ok("registry complete5 roots/modules/endpoints",same(reg.roots,C.APPLICATION_MODULES)&&same(reg.modules,C.APPLICATION_MODULES)&&same(reg.endpoints,C.APPLICATION_AUDITS));
ok("registry endpoint ownership",C.APPLICATION_AUDITS.every((e,i)=>reg.endpoint_modules[e]===C.APPLICATION_MODULES[i]));
ok("actual old263 provider requests stay zero in new host",M.old_original_provider_acquisitions===0&&M.current_parent_acquisitions===1&&M.separate_capsule_acquisitions===0);
const runnerBefore=F["run_imported_audits.py"].original_content;
for(const name of ["save_receipt","group_exists","stop_group"]){
 ok("literal imported process helper:"+name,body(runner,name)===body(runnerBefore,name));
}
ok("imported acceptance requires complete process-group cleanup",has(runner,["start_new_session=True",'cleanup["unexpected_residual_group"] = True','assert not cleanup.get("unexpected_residual_group", False)']));
ok("imported work has105 guarded products and exact53 args",has(runner,["len(products) == len(set(products)) == 105",'"all105_product_fingerprints_before": before','sum(arguments) == 53']));
ok("R134 direct-term delimiter handled without proof weakening",has(runner,["proof_delimiters","full_example_headers"]));
ok("network only fixed current267 artifact endpoint",p.artifact.archive_download_url==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17922041228/zip"&&fetch.includes('CARRIER["parent"]["artifact"]["archive_download_url"]'));
ok("network credentials do not follow redirect",has(fetch,["class _NoRedirect","return None",'headers={"User-Agent": "p196-exact-nine-data-intake"}','if error.code != 302:','parsed.scheme == "https"']));
ok("download exact single request counters",has(fetch,['receipt["archive_endpoint_request_count"] = receipt["current_parent_acquisitions"] = 1','"fresh_provider_metadata_request_count": 0','"old_provider_acquisitions": 0']));
const fetchMain=body(fetch,"main");
ok("existing compiler observed before original endpoint",fetchMain.indexOf("require_preacquisition_compiler(root, tmp)")>=0&&fetchMain.indexOf("require_preacquisition_compiler(root, tmp)")<fetchMain.indexOf("_archive_response(token)"));
ok("complete original267 retained once",has(collector,['output_path("original/original267.zip")','"preserved_original_zip": "original/original267.zip" if ARCHIVE_COMPLETE else None']));
ok("failure preserves incomplete and unverified ZIP",has(collector,['diagnostics/original267-retained-unverified.zip','diagnostics/original267-incomplete.zip.partial']));
const archiveFn=body(collector,"preserve_archive");
ok("same owned inode retained before full ZIP identity pass",archiveFn.indexOf("os.link(")>=0&&archiveFn.indexOf("os.link(")<archiveFn.indexOf("a.archive_identity("));
ok("bounded current raw visibility keeps complete artifacts",has(body(collector,"export_current_raw"),["8 * 1024 * 1024, 16 * 1024 * 1024, 49152","base64.b64encode","RAW_ARTIFACT_ONLY_OR_UNAVAILABLE"])&&!body(collector,"export_current_raw").includes("json.loads"));
ok("collector records failed custody without acceptance",has(collector,['"custody_errors": ERRORS','"acceptance_claimed": False','"final_products_if_native_succeeds": 105']));
const closure=input.read_closure,paths=closure.current_checkout_paths.map(r=>r.path);
ok("complete121 distinct current checkout paths",paths.length===121&&new Set(paths).size===121);
ok("105 required /16 optional instruction paths",closure.current_checkout_paths.filter(r=>r.required).length===105&&closure.current_checkout_paths.filter(r=>!r.required).length===16);
ok("all owner module source routes included",input.owner_evidence.every(o=>o.entry.modules.every(m=>paths.includes("lean/"+m.replace(/\./g,"/")+".lean"))));
const covers=(patt,path)=>patt==="**/AGENTS.md"?path==="AGENTS.md"||path.endsWith("/AGENTS.md"):patt.endsWith("/")?path.startsWith(patt.slice(1)):path===patt.slice(1);
ok("eight sparse patterns cover every current path",closure.patterns.length===8&&paths.every(path=>closure.patterns.some(pattern=>covers(pattern,path))));
ok("central registry current authority explicitly covered",paths.includes("lean/registry.json"));
const sparse=/          sparse-checkout: \|\n((?:            .+\n)+)/.exec(wf);
ok("literal sparse workflow projection",!!sparse&&same(sparse[1].trimEnd().split("\n").map(l=>l.trim()),closure.patterns));
ok("non-cone sparse checkout with exact parent depth",has(wf,["fetch-depth: 2","sparse-checkout-cone-mode: false","timeout-minutes: 60"]));
ok("restricted branch/path trigger and no write permissions",has(wf,["branches: [research/serotine90-zero-gap-predecessor-20261224]","      - "+C.APPLICATION_WORKFLOW,"contents: read","actions: read","cancel-in-progress: false"])&&!/contents:\s*write/.test(wf));
ok("exact activation only5 roots+registry+manifest+workflow",has(preflight,["fresh_paths =","exact_paths = fresh_paths | {manifest_path, manifest[\"workflow_path\"]}","len(exact_paths) == 8"]));
ok("parent manifest mutation only NULL base",has(preflight,['comparison["base_commit"] = None','old_manifest == comparison and old_manifest["base_commit"] is None']));
ok("preflight full actual67-field equality",preflight.includes('manifest == t.expected_manifest(core_blob, base)'));
ok("preflight retains exact70/105 and genuine11217 boundary",has(preflight,['manifest["genuine_current267_baseline_ledger"]["bytes"] == 11217','manifest["expected_retained_products"] == 70','manifest["expected_final_products"] == 105']));


const pinsMatch=/          pins = (\{[\s\S]*?\n          \})/.exec(wf);
const histMatch=/          historical = (\{[\s\S]*?\n          \})/.exec(wf);
const parseMap=m=>JSON.parse(m[1].replace(/,\s*}/g,"}"));
ok("workflow exact14 current hash pins",!!pinsMatch&&same(parseMap(pinsMatch),{"restore_inputs.py":F["restore_inputs.py"].selected_identity.computed_git_blob,...M.helper_blobs}));
ok("workflow exact27 frozen authority hash pins",!!histMatch&&same(parseMap(histMatch),M.historical_helper_blobs));
const firstStep=wf.slice(wf.indexOf("      - name: Check every"),wf.indexOf("      - name: Require the exact"));
ok("hosted syntax validation occurs before any helper import",firstStep.indexOf("ast.parse(")>=0&&firstStep.lastIndexOf("ast.parse(")<firstStep.indexOf("loader.loader.exec_module(t)"));
ok("hosted source/import preflight precedes the sole acquisition",
 wf.indexOf("      - name: Check every")<wf.indexOf("      - name: Require the exact")&&
 wf.indexOf("      - name: Require the exact")<wf.indexOf("      - name: Record the exact compiler")&&
 wf.indexOf("      - name: Record the exact compiler")<wf.indexOf("      - name: Acquire original267 once"));
const acquisitionStep=wf.slice(wf.indexOf("      - name: Acquire original267 once"),wf.indexOf("      - name: Authenticate complete267"));
ok("acquisition has default success dependency, no unconditional override",
 !acquisitionStep.includes("if:")&&!acquisitionStep.includes("continue-on-error")&&
 acquisitionStep.includes("timeout 300 python3 -B "+C.APPLICATION_PACKET+"/fetch_original267.py"));
ok("only collector and upload are unconditional",[...wf.matchAll(/if: always\(\)/g)].length===2&&
 wf.indexOf("if: always()")>wf.indexOf("      - name: Retain complete original267 custody"));
ok("normal canonical engine/source validator unchanged",
 same(C.CANONICAL_VERIFIER,JSON.parse(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/.exec(F["target_constants.py"].original_content)[1]).CANONICAL_VERIFIER)&&
 same(C.SOURCE_VALIDATOR,JSON.parse(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/.exec(F["target_constants.py"].original_content)[1]).SOURCE_VALIDATOR)&&
 has(wf,["timeout 1800 python3 -B tools/verify.py --changed","timeout 900 python3 -B",
 "ulimit -v 8388608","ulimit -t 1800",'LEAN_NUM_THREADS: "1"']));
ok("collector and full artifacts always uploaded",
 has(wf,["actions/upload-artifact@v4","if-no-files-found: error","compression-level: 0"]));
function lexicalPython(s){
 const stack=[];let i=0,line=1;
 while(i<s.length){
  const c=s[i];
  if(c==="\n"){line++;i++;continue;}
  if(c==="#"){const end=s.indexOf("\n",i);i=end<0?s.length:end;continue;}
  if(c==="'"||c==='"'){
   const quote=c,triple=s.slice(i,i+3)===quote.repeat(3),delimiter=triple?quote.repeat(3):quote;
   i+=delimiter.length;let closed=false;
   while(i<s.length){
    if(s[i]==="\\"){i+=2;continue;}
    if(s.slice(i,i+delimiter.length)===delimiter){i+=delimiter.length;closed=true;break;}
    if(s[i]==="\n"){if(!triple)throw Error("unterminated single string at line "+line);line++;}
    i++;
   }
   if(!closed)throw Error("unclosed string at line "+line);continue;
  }
  if("([{".includes(c))stack.push(c);
  if(")]}".includes(c)){const expected={")":"(","]":"[","}":"{"}[c];if(stack.pop()!==expected)throw Error("unbalanced delimiter at line "+line);}
  i++;
 }
 if(stack.length)throw Error("unclosed delimiters");
 if(s.includes("\u0000")||s.split("\n").some(l=>/^\t/.test(l)))throw Error("NUL or tab indentation");
 return true;
}
for(const f of inv.files.filter(f=>f.name.endsWith(".py"))){
 let lexical=true,detail="";try{lexicalPython(f.selected_content);}catch(e){lexical=false;detail=e.message;}
 ok("Python string/comment/delimiter lexical check:"+f.name,lexical,detail||undefined);
}
ok("local AST execution explicitly unclaimed",input.static_parse.executed===false&&input.static_parse.result==="No execution environment is selected for this turn.");
ok("workflow hashes and AST-parses all current Python files",
 has(firstStep,['for name, expected in pins.items():','if name.endswith(".py"):','ast.parse(raw.decode("utf-8"), filename=name)']));
ok("workflow hashes and AST-parses all historical Python files",
 has(firstStep,['for name, expected in historical.items():','assert manifest["historical_helper_blobs"] == historical']));
const fail=checks.filter(c=>!c.pass);
return {schema:"p196-exact-nine-native5-host-author-checks-v1",
 status:fail.length?"FAIL":"PASS_SOURCE_ONLY",
 total:checks.length,passed:checks.length-fail.length,failed:fail.length,
 scope:{new_modules:5,new_builds:5,first_replays:5,full_endpoints:5,explicit_arguments:53,
   retained_modules:10,retained_products:70,fresh_products:35,final_products:105,
   mathematical_source_nodes:13,physical_source_nodes:15,
   whole_file_pairs:26,primary_stages:139,primary_positions:174,
   historical_components:6,historical_stages:30,historical_positions:35,
   manifest_fields:67,current_checkout_paths:121,sparse_patterns:8},
 qualifications:[
 "Source-only pure JavaScript verification. No Python, Lean, controller, archive, provider or ref operation.",
 "Lexical Python checks cover strings, comments and paired delimiters only; they are not Python AST execution.",
 "The attempted local environment probe did not execute: no execution environment was selected.",
 "The exact hosted hash/ast.parse/import and activation preflight precedes any original267 endpoint request and fails closed.",
 "Original267 raw receipts, ledger and product bodies remain artifact-only until the sole authorized intake.",
 "FiveTwoG ledger membership is a mandatory runtime assertion against genuine239 and267 bytes; no entry is fabricated.",
 "The NULL base and absent future runtime authority require separate Root binding after independent peer."
 ],checks};
}
