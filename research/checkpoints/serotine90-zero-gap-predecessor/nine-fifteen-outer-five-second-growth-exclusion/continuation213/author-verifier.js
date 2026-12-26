(function(input){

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


function stableJSON(v) {
  if(Array.isArray(v)) return "["+v.map(stableJSON).join(",")+"]";
  if(v&&typeof v==="object") return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stableJSON(v[k])).join(",")+"}";
  return JSON.stringify(v);
}
function identical(a,b){return stableJSON(a)===stableJSON(b);}
function pyJSONGlobals(source){
  const matches=[...source.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)], out={};
  for(let i=0;i<matches.length;i++){
    const m=matches[i],end=i+1<matches.length?matches[i+1].index:source.length;
    try{out[m[1]]=JSON.parse(source.slice(m.index+m[0].length,end).trim());}catch(_){}
  }
  return out;
}
function topDef(source,name){
  const start=source.indexOf("def "+name+"(");
  if(start<0)throw Error("Missing function "+name);
  const ends=[source.indexOf("\ndef ",start+1),source.indexOf('\nif __name__ == "__main__":',start+1)].filter(x=>x>=0);
  return source.slice(start,ends.length?Math.min(...ends):source.length).trimEnd();
}
function pythonDelimiterSanity(source){
  const stack=[];let i=0,strings=0;
  while(i<source.length){
    const ch=source[i];
    if(ch==="#"){const n=source.indexOf("\n",i);i=n<0?source.length:n+1;continue;}
    if(ch==='"'||ch==="'"){
      const triple=source.slice(i,i+3)===ch.repeat(3),quote=ch.repeat(triple?3:1);
      i+=quote.length;let closed=false;
      while(i<source.length){
        if(source[i]==="\\"){i+=2;continue;}
        if(source.slice(i,i+quote.length)===quote){i+=quote.length;closed=true;strings++;break;}
        i++;
      }
      if(!closed)throw Error("Unclosed Python string");
      continue;
    }
    if("([{".includes(ch))stack.push(ch);
    else if(")]}".includes(ch)){
      const expected={")":"(","]":"[","}":"{"}[ch];
      if(stack.pop()!==expected)throw Error("Mismatched Python delimiter at "+i);
    }
    i++;
  }
  if(stack.length)throw Error("Unclosed Python delimiter");
  if(/^\t/m.test(source))throw Error("Tab indentation");
  return {strings,balanced_delimiters:true,python_ast_executed:false};
}
function verifyJournal(j){
 const records=[];
 for(const f of j.files){
  if(gitBlob(f.before)!==f.baseline_git_blob||gitBlob(f.after)!==f.selected_git_blob)throw Error("Journal endpoints "+f.filename);
  let s=f.before;
  for(const stage of f.stages){
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Forward initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("Forward position "+stage.name);
    s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);
   }
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Forward terminal "+stage.name);
  }
  if(s!==f.after)throw Error("Whole forward "+f.filename);
  for(const stage of [...f.stages].reverse()){
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Inverse initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    const at=p.offset+stage.spans.filter(q=>q.offset<p.offset).reduce((n,q)=>n+q.after.length-q.before.length,0);
    if(s.slice(at,at+p.after.length)!==p.after)throw Error("Inverse position "+stage.name);
    s=s.slice(0,at)+p.before+s.slice(at+p.after.length);
   }
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Inverse terminal "+stage.name);
  }
  if(s!==f.before)throw Error("Whole inverse "+f.filename);
  records.push({file:f.filename,stages:f.stages.length,positions:f.stages.reduce((n,x)=>n+x.spans.length,0),forward_exact:true,inverse_exact:true});
 }
 return records;
}
function pyExports(wrapper,targets){
 const out=new Set(["__file__","__name__",...[...wrapper.matchAll(/^(?:def )?([A-Za-z_]\w*)\s*(?:=|\()/gm)].map(m=>m[1])]);
 for(const match of wrapper.matchAll(/for _name in \(([\s\S]*?)\):/g)){
  for(const m of match[1].matchAll(/"([A-Za-z_]\w*)"/g))out.add(m[1]);
 }
 for(const name of Object.keys(targets))out.add(name);
 return out;
}
function refs(source,prefix){return [...new Set([...source.matchAll(new RegExp("\\b"+prefix+"\\.([A-Za-z_]\\w*)","g"))].map(m=>m[1]))].sort();}


function verify(input) {
  const checks=[], details={};
  function ck(name,ok,evidence={}){checks.push({id:checks.length+1,name,pass:!!ok,evidence});if(!ok)throw Error("CHECK_FAILED "+name);}
  const eq=identical;
  const jf=input.journal, by=Object.fromEntries(jf.files.map(f=>[f.filename,f]));
  const body=n=>by[n].after, prior=n=>by[n].before;
  const exactPins={
    "target_constants.py":"1e851b0cfbacb8cc3a2301cdc843719eb13851b6",
    "restore_inputs.py":"f18dcb2edadc2cf77ada05a39c506521bb8a01d4",
    "admit_compiled194.py":"6a3b686e780f419f8fa6d07aa9472987b4a598ac",
    "fetch_original213.py":"3e6cf870a911c86303f2e4651053e6f44426ca63",
    "resume_compiled213.py":"f3a2be535642f4f56c49150db682c1e19332f39f",
    "check.py":"0149ca546d7e21af99aa7f77944bc5fc4ca70171",
    "preflight.py":"c5368a68e9403829a1a4692c1b201a03fe7cb9dc",
    "collect_evidence.py":"39496c4ce49c2de6f1c615c00a389fe66aefefc8",
    "workflow.yml":"47395bcc554fb95d1507148a3a82646907ee1227",
    "candidate-inputs.json":"5df9e113423ab2297006d8613a2667ca4cf52bec",
    "validate_carrier213.py":"39f0ce33ee1e24ed800135a4e300e473a1598965",
    "original213-carrier-spec.json":"98a88345a9d727ba1e678832db9ca9d819f3ae33"
  };
  ck("Twelve complete selected source identities",Object.keys(by).length===12&&Object.entries(exactPins).every(([n,p])=>by[n].selected_git_blob===p&&gitBlob(body(n))===p));
  const inverse=verifyJournal(jf);details.complete_inverses=inverse;
  ck("All72 positioned forward/inverse stages and118 actual occurrences",inverse.length===12&&inverse.reduce((n,r)=>n+r.stages,0)===72&&inverse.reduce((n,r)=>n+r.positions,0)===118);
  const python=Object.keys(by).filter(n=>n.endsWith(".py")).map(n=>({file:n,...pythonDelimiterSanity(body(n))}));
  details.python_delimiters=python;
  ck("Nine Python sources have balanced lexical delimiters; no Python execution",python.length===9&&python.every(r=>r.balanced_delimiters&&!r.python_ast_executed));
  function parseEmbedded(source,name){
    const marker=name+" = json.loads(r'''";const at=source.indexOf(marker);
    if(at<0)throw Error("Missing embedded "+name);const start=at+marker.length,end=source.indexOf("''')",start);
    if(end<0)throw Error("Unclosed embedded "+name);return JSON.parse(source.slice(start,end));
  }
  function names(source){return [...source.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]);}
  function includesAll(source,pieces){return pieces.every(x=>source.includes(x));}
  function diffs(a,b,p=""){if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){return [...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>diffs(a[k],b[k],p?p+"."+k:k));}return[{path:p,before:a,after:b}];}
  const cg=pyJSONGlobals(body("target_constants.py")),pg=pyJSONGlobals(prior("target_constants.py"));
  const a=parseEmbedded(body("admit_compiled194.py"),"SPEC"),oa=parseEmbedded(prior("admit_compiled194.py"),"SPEC");
  const spec=parseEmbedded(body("validate_carrier213.py"),"SPEC213");
  const mf=JSON.parse(body("candidate-inputs.json")),omf=JSON.parse(prior("candidate-inputs.json"));
  const sourceDiff=diffs(pg,cg);details.target_deltas=sourceDiff;
  ck("Only three current source constants change",sourceDiff.length===3&&sourceDiff.every(x=>x.path.startsWith("APPLICATION_BLOBS.")));
  ck("All20 full public types and exact arities are unchanged",eq(cg.APPLICATION_PUBLIC_TYPES,pg.APPLICATION_PUBLIC_TYPES)&&Object.keys(cg.APPLICATION_PUBLIC_TYPES).length===20&&eq(cg.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,pg.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)&&Object.values(cg.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((x,y)=>x+y,0)===373);
  ck("All source prints, imported20 examples, imports and fresh DAG remain exact",["APPLICATION_SOURCE_AUDITS","APPLICATION_IMPORTED_AUDIT_INPUTS","APPLICATION_IMPORTS","APPLICATION_FRESH_DEPENDENCIES","APPLICATION_AUDITS","APPLICATION_RESULT_TYPES"].every(k=>eq(cg[k],pg[k])));
  ck("Thirteen target roots and29 actual old imports remain exact",cg.APPLICATION_MODULES.length===13&&cg.APPLICATION_IMPORTED_MODULES.length===29&&eq(cg.APPLICATION_MODULES,pg.APPLICATION_MODULES));
  const adNames=names(body("admit_compiled194.py"));details.admission_function_identities=adNames.map(n=>({name:n,git_blob:gitBlob(topDef(body("admit_compiled194.py"),n)),exact:topDef(body("admit_compiled194.py"),n)===topDef(prior("admit_compiled194.py"),n)}));
  ck("All14 reviewed admission bodies are byte exact",adNames.length===14&&details.admission_function_identities.every(r=>r.exact));
  const wrNames=names(body("restore_inputs.py"));details.wrapper_function_identities=wrNames.map(n=>({name:n,git_blob:gitBlob(topDef(body("restore_inputs.py"),n)),exact:topDef(body("restore_inputs.py"),n)===topDef(prior("restore_inputs.py"),n)}));
  ck("Every reviewed wrapper body remains byte exact",wrNames.length===15&&details.wrapper_function_identities.every(r=>r.exact),{count:wrNames.length});
  const overlay=diffs(oa,a);details.admission_data_overlay=overlay;
  ck("Admission changes only two current helper pins and three source leaves",overlay.length===5&&overlay.every(x=>["current_core_git_blob","current_targets_git_blob"].includes(x.path)||x.path.startsWith("current_source_blobs.")));
  ck("Historical source_repairs and every original194 authority field are preserved",eq(a.source_repairs,oa.source_repairs)&&Object.keys(oa).filter(k=>!["current_core_git_blob","current_targets_git_blob","current_source_blobs"].includes(k)).every(k=>eq(a[k],oa[k])));
  ck("All four prior successful source pins remain exact",a.selected_modules.length===4&&a.selected_modules.every(m=>cg.APPLICATION_BLOBS[m]===a.source_blobs[m])&&a.selected_product_paths.length===28&&a.rejected_partial_product_paths.length===2&&!a.selected_product_paths.some(p=>a.rejected_partial_product_paths.includes(p)));
  const md=diffs(omf,mf);details.manifest_deltas=md;
  ck("Full37-field manifest changes exactly five required leaves",Object.keys(mf).length===37&&mf.base_commit===null&&md.length===5&&md.filter(x=>/^targets\.\d+\.source_git_blob$/.test(x.path)).length===3);
  ck("Unchanged resources and all old custody maps remain exact",["accepted_dependencies","imported_dependencies","dependency_donors","retained_not_imported_modules","acceptance_authorities","ownership_files","ownership_file_blobs","ownership_file_donors","support_file_blobs","donors","live_ledger_donor","known_absent_accepted_ledger_keys","additional_ledger_membership","provenance_only_modules","resource_limits"].every(k=>eq(mf[k],omf[k])));
  ck("Current target manifest rows bind the exact13 sources and full types",mf.targets.length===13&&mf.targets.every((r,i)=>r.module===cg.APPLICATION_MODULES[i]&&r.source_git_blob===cg.APPLICATION_BLOBS[r.module]&&eq(r.imports,cg.APPLICATION_IMPORTS[r.module])&&eq(r.endpoints,cg.APPLICATION_ENDPOINTS[r.module]))&&eq(mf.audit_public_types,cg.APPLICATION_PUBLIC_TYPES));
  ck("Actual source-count and installed-product geometry remain38/29/266/267/23",Object.keys(mf.accepted_dependencies).length===38&&Object.keys(mf.imported_dependencies).length===29&&mf.expected_original_product_count===266&&mf.expected_installed_file_count===267&&mf.ownership_files.length===23);
  ck("Embedded carrier spec equals separate complete metadata bytes",eq(spec,JSON.parse(body("original213-carrier-spec.json"))));
  ck("Actual213 source/run/job/artifact bind the saved original locator",["source_commit","source_tree","base_commit","run_id","job_id","run_attempt"].every(k=>eq(spec[k],input.locator[k]))&&eq(spec.artifact,{id:input.locator.artifact.id,name:input.locator.artifact.name,bytes:input.locator.artifact.size_in_bytes,sha256:input.locator.artifact.digest.replace(/^sha256:/,"")})&&spec.run_id===51904249085&&spec.job_id===160474582630&&spec.artifact.id===17895183389&&spec.artifact.bytes===1556744619);
  ck("All seven actual raw receipt pins match saved original stdout metadata",eq(spec.raw_receipt_pins,input.locator.raw_receipt_identities.pins)&&Object.keys(spec.raw_receipt_pins).length===7);
  ck("Saved diagnostic is exact8000 characters/8044 bytes; no location reconstructed",input.diagnostic_tail.length===8000&&utf8(input.diagnostic_tail).length===8044&&gitBlob(input.diagnostic_tail)===spec.failure.diagnostic_tail_git_blob);
  ck("Saved original log identity is retained without provider reacquisition",gitBlob(input.original_log)==="b72778aec88350f96e7c912985275b6f477ce55c");
  ck("All21 fixed source routes were checked against actual213 tree",input.source_routes.length===21&&input.source_routes.every(r=>r.match&&r.expected===r.actual&&spec.fixed_files[r.path]===r.actual));
  ck("Actual213 active and packet workflow routes both bind actual5ade",spec.fixed_files[spec.workflow]==="5ade753a670b5ade04172c827a4ff4e1c1e9676d"&&spec.fixed_files[spec.packet+"/workflow.yml"]===spec.fixed_files[spec.workflow]);
  ck("Current overlay data bind every selected helper and all13 sources",spec.current_core_git_blob===exactPins["restore_inputs.py"]&&spec.current_targets_git_blob===exactPins["target_constants.py"]&&spec.current_admission_git_blob===exactPins["admit_compiled194.py"]&&eq(spec.selected_current_source_blobs,cg.APPLICATION_BLOBS));
  const cr=body("validate_carrier213.py"), fetch=body("fetch_original213.py"), resume=body("resume_compiled213.py"), checker=body("check.py"), pre=body("preflight.py"), col=body("collect_evidence.py"), wf=body("workflow.yml");
  const cbody=n=>topDef(cr,n),abody=n=>topDef(body("admit_compiled194.py"),n),rbody=n=>topDef(resume,n);
  ck("Carrier has nine explicit read-only functions and no main or provider/copy calls",names(cr).length===9&&!/^if __name__/m.test(cr)&&!/\b(?:subprocess|urllib|requests|shutil|os\.link)\b/.test(cr)&&!/\.(?:write_bytes|write_text|mkdir|unlink)\(/.test(cr));
  ck("Pinned ordinary original loaders never invoke historical main",includesAll(cbody("load_original213_module"),['t.git_blob(raw) == SPEC213["fixed_files"][relative]','module.__name__ != "__main__"'])&&!/\bmain\(\)/.test(cbody("load_original213_module")));
  ck("Full binding and exact64 missing names are required",spec.exact_missing.length===64&&includesAll(cbody("validate_carrier213"),['len(files) == SPEC213["expected_bound_payloads"] == 18887','missing == sorted(set(missing)) == sorted(SPEC213["exact_missing"])','len(missing) == 64','disk == set(files) | {"artifact-bindings.json"}']));
  ck("Every bound payload streams SHA256 with full stat-stability guards",includesAll(cbody("stream_bound213"),["before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns",'digest.hexdigest() == identity["sha256"]','count == before.st_size == identity["bytes"]','not path.is_symlink()']));
  ck("Exactly one complete nested194 payload is authenticated",includesAll(cbody("validate_carrier213"),['admission.read_compiled194_original(nested_directory, root, t)','admission.validate_compiled194_original(nested_bundle, t)','== {prefix + name for name in validated["payload"]}','files[prefix + name]'])&&spec.nested194_prefix==="original/compiled194/");
  ck("Only28 selected products and two rejected archived partials exist in original213",includesAll(cbody("validate_carrier213"),['set(files) & all_targets == selected | rejected','len(selected) == 28 and len(rejected) == 2','read(name) == raw'])&&spec.original_after294_claimed===false);
  ck("Original213 failed canonical report requires exact pre-replay phases and tail",includesAll(cbody("validate_original213_failure"),['set(phases) == {"rules", "build"}','build["status"] == "failed" and build["returncode"] == 1','expected["diagnostic_tail_git_blob"]','"official_first_replays": 0','"stack_location": None']));
  ck("Original213 selected source/checkpoint/import/print and full header checks persist",includesAll(cbody("validate_original213_intake"),['raw_source == read(target["source_checkpoint_path"])','original.APPLICATION_IMPORTS[module]','original.APPLICATION_SOURCE_AUDITS[module]','original.require_application_audit_contract(manifest, module, raw_source)']));
  ck("Only seven current restoration fields vary from complete nested194 intake",includesAll(cbody("validate_original213_intake"),['set(intake) == set(prior)','all(intake[name] == prior[name] for name in set(prior) - variable)','"carrier_commit", "candidate_base_commit", "candidate_manifest", "authority_helpers"','"protected_checkout_files", "protected_absent_agents_files"','"installed_dependency_fingerprints"']));
  ck("All old266 fingerprint records are byte checked without comparing extraction stat epochs",includesAll(cbody("validate_original213_intake"),['len(fingerprints) == 266','admission.check_original194_fingerprint(t, read(name), fingerprint, name)']));
  ck("Historical AGENTS omission is limited and authenticated without reconstruction",includesAll(cbody("validate_protected213"),['omitted <= {"AGENTS.md"}','t.git_blob(raw) == historical["computed_git_blob"]','t.check_record(raw, identity','"archive_member_present": False','NOT_ARCHIVE_RECONSTRUCTION'])&&spec.historical_instruction.computed_git_blob==="08af4a0f492127612e865341a43a1f9a8dc9037f");
  ck("Original213 real before294 raw pin is retained and original after remains absent",spec.raw_receipt_pins[spec.original213_before_path].bytes===10559525&&includesAll(cbody("validate_carrier213"),['SPEC213["original213_after_path"] not in files','"original213_after_snapshot_present": False','"historical_after294_invented": False']));
  ck("Original213 before receipt binds exact original admission and all28 fingerprints",includesAll(cbody("validate_original213_before"),['receipt["admission"] == validated["receipt"]','snapshot["accepted_product_fingerprints"] == intake["installed_dependency_fingerprints"]','len(snapshot["installed_pending_fingerprints"]) == 28','admission.check_original194_fingerprint(t, raw_product, fingerprint, name)']));
  ck("Historical before result has empty final keys rather than a fabricated after result",includesAll(cbody("validate_original213_before"),['"final_new_module_keys": {}, "final_product_records": {}','"status": "ORIGINAL294_PRESERVATION_PASSED_BEFORE"']));
  ck("Archived original194 download and metadata require exact successful one-acquisition receipt",includesAll(cbody("validate_original213_download"),['download["archive_acquisitions"] == 1','download["bound_payloads"] == 18305 and download["total_files"] == 18306','metadata["workflow_run"]["head_sha"] == old["source_commit"]']));
  ck("Fetch metadata bind exact carrier source/id/count before extraction",includesAll(fetch,['"run_id": 51904249085','"id": 17895183389','EXPECTED_PAYLOADS = 18887','record(binding_raw) == BINDING_PIN','set(entries) == set(files) | {"artifact-bindings.json"}']));
  ck("Fetch writes unmodified raw ZIP member bytes after exact case inventory",includesAll(fetch,['directory.mkdir()','destination.open("xb")','output.write(chunk)','count == identity["bytes"] and digest.hexdigest() == identity["sha256"]'])&&fetch.indexOf('set(entries) == set(files)')<fetch.indexOf('directory.mkdir()'));
  ck("Fetch rejects duplicate JSON keys, aliases and noncanonical ZIP names",includesAll(fetch,['object_pairs_hook=unique_object','canonical_name(name)','case_aliases_synthesized','instruction_files_synthesized']));
  ck("Resume pins four exact helper bodies and current source!=archived source",includesAll(rbody("load_context"),['carrier.validate_carrier213(original_directory, root, admission, current)','carried["receipt"]["original_producer"]["source_commit"] != os.environ["GITHUB_SHA"]','validated["receipt"]["original_producer"]["source_commit"] != os.environ["GITHUB_SHA"]']));
  ck("Resume restore copies exactly28 and excludes every rejected partial path",includesAll(rbody("main"),['len(plan["files"]) == 28','set(a.SPEC["selected_product_paths"])','set(a.SPEC["rejected_partial_product_paths"])','plan["ledger_write_permitted"] is plan["source_write_permitted"] is False']));
  ck("Actual partial-copy progress is written before each next copy and completion only after snapshot",includesAll(rbody("main"),['"status": "COPYING_ORIGINAL28_NOT_ACCEPTED"','"expected_products": 28, "copied_paths": [], "acceptance_claimed": False','progress["copied_paths"].append(name)','progress["status"] = "EXACT28_COPY_AND294_SNAPSHOT_COMPLETE"'])&&rbody("main").indexOf('c.write_receipt(progress_path, progress)')<rbody("main").indexOf('for name, raw in plan["files"].items():')&&rbody("main").indexOf('a.snapshot_compiled194_preservation')<rbody("main").indexOf('progress["status"] = "EXACT28_COPY_AND294_SNAPSHOT_COMPLETE"'));
  ck("Current progress receipt binds current head, both historical runs and exact ordered28 list",includesAll(rbody("validate_restore_receipt"),['receipt["copy_progress"] == c.record(progress_raw)','progress["source_commit"] == os.environ["GITHUB_SHA"]','progress["carrier_run_id"] == 51904249085','progress["compiled_origin_run_id"] == 51881813141','progress["copied_paths"] == list(v["selected_products"])']));
  ck("Before preservation checks exact raw6535 and zero fresh keys",includesAll(abody("validate_compiled194_preservation"),['if not after:','raw == validated["ledger_raw"] and final == baseline','all(m not in baseline for m in SPEC["modules"])']));
  ck("After preservation derives all13 actual object/trace keys and protects four prior keys",includesAll(abody("validate_compiled194_preservation"),['for module in SPEC["modules"]}','new_keys[module] == key','set(final) == set(baseline) | set(new_keys)','all(final[module] == key for module, key in baseline.items())','all(final[module] == key for module, key in new_keys.items())']));
  ck("After completion explicitly calls after=True and does not repeat pre-native validator",includesAll(abody("validate_compiled194_canonical_completion"),['root, validated, snapshot, t, c, after=True)'])&&!/after=False|check_original194_current_restore/.test(abody("validate_compiled194_canonical_completion")));
  ck("Read-only after resume does not call before branch",rbody("validate_resume").includes('if not after:')&&rbody("validate_resume").indexOf('expected = completion_result')>rbody("validate_resume").indexOf('return {"intake": receipt, "before": before}')&&!rbody("completion_result").includes("after=False"));
  ck("Carrier reauthentication reads6535 only from archived directory",includesAll(cbody("validate_carrier213"),['ledger_raw = read(t.LEDGER)','ledger_raw == validated["ledger_raw"]'])&&!/regular_bytes\(root,\s*(?:t|current_core)\.LEDGER/.test(cr));
  ck("Canonical completion requires13 FIRST/zero unchanged/full20 at current head/base",includesAll(abody("validate_compiled194_canonical_completion"),['replay["module_count"] == replay["requested_replay_count"] == 13','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','report["source_commit"] == snapshot["current_source_commit"]','report["base"] == current_manifest["base_commit"] == snapshot["current_base_commit"]','["endpoint_entries_checked"] == 20']));
  ck("Canonical completion rejects recompilation of each reused original module",includesAll(abody("validate_compiled194_canonical_completion"),['for module in SPEC["selected_modules"]','("Built ", "Rebuilt ", "Building ", "Compiling ")','t.require(not repeated']));
  ck("Final checker invokes read-only phase-correct validation and binds carrier/origin separately",includesAll(checker,['resume.validate_resume(root, tmp, after=True, current_core=t)','continuation["original194"]["original_producer"]["run_id"] == 51881813141','continuation["original213"]["original_producer"]["run_id"] == 51904249085','continuation["original213"]["historical_after294_invented"] is False']));
  ck("Final checker compares exact full13/20 audits and observed standard axioms",includesAll(checker,['replay["module_count"] == replay["requested_replay_count"] == 13','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','set(audit["observed_axioms"]) == set(t.APPLICATION_AUDITS)','set(axioms) <= t.AXIOMS','report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 20']));
  ck("Final ledger exactly extends original rather than merging archived6517",includesAll(checker,['assert ledger == {**original_ledger, **new_keys}','extra["receipt"]["archived_ledger"]["installed"] is False','extra["receipt"]["archived_ledger"]["merged"] is False','extra["receipt"]["archived_ledger"]["bytes"] == 6517']));
  ck("Full imported verification protects all357 fingerprints and the post-canonical ledger",includesAll(checker,['fingerprints == full_audits["all357_product_fingerprints_before"] == full_audits["all357_product_fingerprints_after"]','full_audits["ledger_before"] == full_audits["ledger_after"] == t.record(t.regular_bytes(root,t.LEDGER))']));
  ck("Complete acceptance file is written before compact stdout and histories stay out of stdout",checker.indexOf('write_text(json.dumps(result, indent=2)')>=0&&checker.indexOf('write_text(json.dumps(result, indent=2)')<checker.indexOf('"schema": "COMPACT_ACCEPTANCE_THIRTEEN_SOURCE_V1"')&&!checker.slice(checker.indexOf('"schema": "COMPACT_ACCEPTANCE_THIRTEEN_SOURCE_V1"')).includes('"original_producer_histories"'));
  ck("Preflight preserves exact14 retirement/addition requirements",includesAll(pre,['active == expected','subprocess.run(["git", "cat-file", "-e", base + ":" + name]','returncode != 0','split("\\t", 1)[0] == "A"'])&&mf.targets.length+1===14);
  ck("Preflight still verifies source=checkpoint and complete header-plus-proof boundaries",includesAll(pre,['source == (root / target["source_checkpoint_path"]).read_bytes()','text.count(header + " := by") == 1','t.require_application_audit_contract(manifest, module, source)']));
  ck("Preflight keeps canonical files and instruction protections unchanged",includesAll(pre,['"tools/verify.py", "tools/lean_source.py"','".github/workflows/verify.yml", "AGENTS.md"','subprocess.run(["git", "diff", "--exit-code", base, "HEAD", "--", *protected], check=True)']));
  ck("Collector retains single full213 tree and exact nested views",includesAll(col,['prefix = "original/compiled213/"','len(original_files) != 18887','"compiled194": "original/compiled213/original/compiled194/"','actual = copied.get(view_prefixes[tag] + name)']));
  ck("Collector preserves progress and failure receipts even without final acceptance",includesAll(col,['"compiled-prefix-progress.json"','"-compiled-prefix-failure.json"','"original213-download.json"','"original213-artifact-metadata.json"']));
  ck("Failed extraction preserves exact sole authenticated ZIP by stable hardlink",includesAll(col,['if not complete_extraction:','"expected_bytes": 1556744619','bc74f1fb18b4d84979e9f4025f17a0f6afaa03c8757b67f3eb81e557ee3a8094','os.link(zip_source, destination)','"EXACT_ORIGINAL213_ZIP_PRESERVED_AFTER_INCOMPLETE_EXTRACTION"']));
  ck("Success avoids ZIP duplication; partial directory never becomes an authority tree",includesAll(col,['"NOT_DUPLICATED_AFTER_COMPLETE_EXTRACTION" if complete_extraction','diagnostic_name = "diagnostics/original213-partial/" + name','"accepted_result_claimed": False']));
  ck("Collector reports current raw identities without reconstructing original raw receipt JSON",includesAll(col,['pins = {}','"computed_git_blob"','"custody_errors": custody_errors'])&&!col.includes('json.dumps(original_binding'));
  const workflowPins=JSON.parse(wf.match(/^\s*pins=(\{[^\n]+\})$/m)[1]);
  details.workflow_pins=workflowPins;
  ck("Workflow pins all10 exact current bodies including unchanged imported runner",Object.keys(workflowPins).length===10&&Object.entries(workflowPins).every(([n,p])=>n==="run_imported_audits.py"?p==="6251cff0482fb2ea8a38b91f05da0d0f80dae1c4":exactPins[n]===p));
  ck("Workflow downloads only physical original213",wf.includes("/fetch_original213.py")&&!/download-artifact|fetch_original194\.py/.test(wf)&&wf.match(/timeout 300 python3 -B [^\n]*fetch_original213\.py/g)?.length===1);
  const nested=["/original/compiled194/original/centralone/original/uniform","/original/compiled194/original/centralone/original/history","/original/compiled194/original/centralone","/original/compiled194/original/actual1359"];
  ck("All four restore CLI donor views are nested inside the one213 archive",nested.every(p=>wf.includes("-compiled213-donor"+p)));
  const order=["/fetch_original213.py","/restore_inputs.py \"$RUNNER_TEMP","/resume_compiled213.py restore","timeout 1800 python3 -B tools/verify.py","timeout 900 python3 -B","/resume_compiled213.py after","/check.py\n","/collect_evidence.py"];
  const positions=order.map(x=>wf.indexOf(x));details.workflow_order=order.map((token,i)=>({token,position:positions[i]}));
  ck("Workflow stages retain restoration/copy/native/imported/after/checker order",positions.every((p,i)=>p>=0&&(!i||p>positions[i-1])));
  ck("No resource increase and serial memory limits remain exact",eq(mf.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1})&&wf.includes("timeout-minutes: 60")&&/LEAN_NUM_THREADS:\s*["\']1["\']/.test(wf)&&wf.includes("ulimit -v 8388608"));
  const originalWf=prior("workflow.yml");
  const installer=s=>s.slice(s.indexOf("      - name: Install pinned Lean toolchain manager"),s.indexOf("      - name:",s.indexOf("      - name: Install pinned Lean toolchain manager")+10));
  ck("Reviewed guarded installer block remains byte exact",installer(wf)===installer(originalWf)&&installer(wf).length>500);
  ck("Always collection/upload retain all hidden source/product evidence",includesAll(wf,['if: always()','include-hidden-files: true','if-no-files-found: error','retention-days: 30']));
  const ex=pyExports(body("restore_inputs.py"),cg),ae=new Set([...body("admit_compiled194.py").matchAll(/^(?:def )?([A-Za-z_]\w*)\s*(?:=|\()/gm)].map(m=>m[1]).concat(["__file__"]));
  const refsTable=[],unknown=[];
  for(const [label,prefixes,ap] of [
    ["validate_carrier213.py",["t","original","current_core"],"admission"],
    ["resume_compiled213.py",["c","current","old"],"a"],
    ["check.py",["t"],null],["preflight.py",["t"],"admission"]]){
    for(const prefix of prefixes)for(const name of refs(body(label),prefix)){refsTable.push({file:label,prefix,name});if(!ex.has(name))unknown.push({file:label,prefix,name});}
    if(ap)for(const name of refs(body(label),ap)){refsTable.push({file:label,prefix:ap,name});if(!ae.has(name))unknown.push({file:label,prefix:ap,name});}
  }
  details.source_interfaces=refsTable;
  ck("All152 referenced wrapper/admission APIs resolve in the actual selected source",refsTable.length===152&&unknown.length===0,{unknown});
  function ledgerOK(base,current,derived,after){
    if(!after)return eq(base,current)&&Object.keys(derived).every(m=>!(m in base));
    return Object.keys(current).length===Object.keys(base).length+Object.keys(derived).length&&Object.keys(base).every(m=>current[m]===base[m]&&!(m in derived))&&Object.keys(derived).every(m=>current[m]===derived[m]);
  }
  const base={oldA:"ka",oldB:"kb"},keys=Object.fromEntries(Array.from({length:13},(_,i)=>["fresh"+i,"key"+i])),full={...base,...keys};
  const tests=[
    ["before exact old ledger",ledgerOK(base,base,keys,false),true],
    ["before rejects added fresh keys",ledgerOK(base,full,keys,false),false],
    ["after exact13 keys",ledgerOK(base,full,keys,true),true],
    ["after rejects unchanged old-only ledger",ledgerOK(base,base,keys,true),false],
    ["after rejects corrupted original value",ledgerOK(base,{...full,oldA:"bad"},keys,true),false],
    ["after rejects unrelated key",ledgerOK(base,{...full,other:"bad"},keys,true),false],
    ["after rejects changed SAME-object key",ledgerOK(base,{...full,fresh7:"bad"},keys,true),false]
  ];details.phase_regression=tests.map(([name,actual,expected])=>({name,actual,expected,pass:actual===expected}));
  ck("Seven bounded logical phase fixtures catch old-only-after and mutated ledger regressions",details.phase_regression.every(r=>r.pass),{scope:"Pure-JS predicate transcription; no Python/controller/native execution."});
  ck("Final contract binds full20 headers,14 future-base paths and the same72-stage journal",input.contract.status==="COMPLETE_INACTIVE_SOURCE_ONLY_NATIVE_PENDING"&&input.contract.base_commit===null&&eq(input.contract.full_target_contract.full_public_types,cg.APPLICATION_PUBLIC_TYPES)&&input.contract.required_future_base.canonical_paths_absent.length===14&&input.contract.complete_inverse.stages===72);
  return {schema:"p196-original213-carried194-author-source-checks-v1",status:"PASS",check_count:checks.length,checks,details,execution:{javascript_source_checks:true,python_execution:false,controller_execution:false,lean_execution:false,provider_requests:false,artifact_payload_acquisition:false,ref_changes:false},limitations:["Source and frozen-byte review only; raw213 artifact bodies and runtime fit remain pending the single authorized original acquisition.","Phase fixtures transcribe the exact source predicates and do not execute Python or prove successful runtime acceptance."]};
}
return verify(input);

})
