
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


function verify194Host(input){
 const checks=[];
 const check=(name,ok,evidence)=>{checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const f=input.files, body=n=>f[n].body;
 for(const [name,row] of Object.entries(f))check("immutable source identity: "+name,gitBlob(row.body)===row.git_blob);
 const source=body("helper"), current=body("wrapper"), original=body("original_wrapper");
 const target=pyJSONGlobals(body("targets")), oldTarget=pyJSONGlobals(body("original_targets"));
 const manifest=JSON.parse(body("manifest")), oldManifest=JSON.parse(body("original_manifest"));
 const spec=JSON.parse(body("original_spec"));
 const helperSpec=JSON.parse(source.split("SPEC = json.loads(r'''")[1].split("''')")[0]);
 check("complete helper authority matches the saved original spec",identical(spec,helperSpec));
 check("source-only original/current candidate distinction",spec.source_commit==="0a6e30063abfc331bfc95bf48b8fde196e8e4e3e"&&spec.current_candidate===null&&manifest.base_commit===null);
 check("unchanged reviewed admission body",f.helper.git_blob==="49bc3e0a661b02106d354c7b48c9edc600862a1e");
 check("current wrapper is exactly the original target-pin substitution",
   current===original.replaceAll(f.original_targets.git_blob,f.targets.git_blob));
 const defs=[...current.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]);
 check("all15 original wrapper functions remain byte-exact",defs.length===15&&defs.every(n=>topDef(current,n)===topDef(original,n)));
 const targetChanges=Object.keys(target.APPLICATION_BLOBS).filter(m=>target.APPLICATION_BLOBS[m]!==oldTarget.APPLICATION_BLOBS[m]);
 check("only the three reviewed target source pins change",identical(targetChanges,[...spec.source_repairs.map(r=>r.module)])&&Object.keys(target).every(k=>k==="APPLICATION_BLOBS"||identical(target[k],oldTarget[k])));
 check("all selected4 source pins are original and unchanged",spec.selected_modules.length===4&&spec.selected_modules.every(m=>target.APPLICATION_BLOBS[m]===spec.source_blobs[m]));
 const manifestChanges=Object.keys(manifest).filter(k=>!identical(manifest[k],oldManifest[k]));
 check("only four complete original manifest fields change",identical(manifestChanges,["base_commit","targets","authority_helper_blobs","restorer_source_git_blob"]));
 check("full37-field current manifest remains base-NULL",Object.keys(manifest).length===37&&manifest.restorer_source_git_blob===f.wrapper.git_blob);
 const targetManifest=oldManifest.targets.map(t=>({...t,source_git_blob:target.APPLICATION_BLOBS[t.module]}));
 const expectedHelpers={...oldManifest.authority_helper_blobs,[target.APPLICATION_PACKET+"/target_constants.py"]:f.targets.git_blob};
 check("exact source and helper manifest projections",identical(manifest.targets,targetManifest)&&identical(manifest.authority_helper_blobs,expectedHelpers));
 check("all20 public types and373 argument bindings remain unchanged",
   identical(target.APPLICATION_PUBLIC_TYPES,oldTarget.APPLICATION_PUBLIC_TYPES)&&
   identical(manifest.audit_public_types,target.APPLICATION_PUBLIC_TYPES)&&
   Object.keys(target.APPLICATION_PUBLIC_TYPES).length===20&&
   Object.values(target.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)===373);
 check("full13 imported files and20 exact endpoints remain unchanged",
   identical(target.APPLICATION_IMPORTED_AUDIT_INPUTS,oldTarget.APPLICATION_IMPORTED_AUDIT_INPUTS)&&
   target.APPLICATION_IMPORTED_AUDIT_INPUTS.length===13&&
   identical(target.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(r=>r.endpoints),target.APPLICATION_AUDITS)&&
   identical(target.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(r=>r.explicit_arguments),Object.values(target.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)));
 const registry=JSON.parse(body("registry"));
 check("unchanged exact13/20 registry",f.registry.git_blob==="f2be64e5a8374d42ce9c5471db4205a0fd569f74"&&
   identical(Object.keys(registry),[target.APPLICATION_PROJECT])&&
   identical(registry[target.APPLICATION_PROJECT].roots,target.APPLICATION_MODULES)&&
   identical(registry[target.APPLICATION_PROJECT].endpoints,target.APPLICATION_AUDITS));
 check("unchanged imported runner6251",f.imported_runner.git_blob==="6251cff0482fb2ea8a38b91f05da0d0f80dae1c4");
 check("known original194 archive identity and exact18305 binding",spec.artifact.id===17887531874&&spec.artifact.bytes===1524872168&&
   spec.artifact.sha256==="fbe2aa14962c3a2e3341be19452c3ed375507380bbbe06fd9b9f8e06ebd3b63a"&&
   spec.expected_bound_payloads===18305&&spec.raw_receipt_pins["artifact-bindings.json"].bytes===6260627);
 check("original28 plus rejected2 plus missing61 partition all91 target products",
   spec.selected_product_paths.length===28&&spec.rejected_partial_product_paths.length===2&&spec.missing_products.length===61&&
   new Set([...spec.selected_product_paths,...spec.rejected_partial_product_paths,...spec.missing_products]).size===91);
 const products=[...spec.selected_product_paths,...spec.rejected_partial_product_paths,...spec.missing_products];
 const productCoverage=Object.fromEntries(spec.modules.map(m=>[m,products.filter(p=>p.includes("/"+m.split(".").at(-1)+".")).length]));
 check("each of13 original target groups contains exactly7 paths",Object.values(productCoverage).every(n=>n===7));
 check("unknown original product records and keys stay unresolved",spec.original_product_records===null&&spec.original_pending_keys===null&&spec.actual_inventory_confirmed===false);
 const inverse=verifyJournal(input.journal);
 check("all six complete source forward/inverses match",inverse.length===6&&inverse.every(r=>r.forward_exact&&r.inverse_exact));
 check("all35 actual positioned stages are covered",inverse.reduce((n,r)=>n+r.stages,0)===35&&inverse.reduce((n,r)=>n+r.positions,0)===35);
 for(const row of input.journal.files){
   const label={"preflight.py":"preflight","check.py":"checker","collect_evidence.py":"collector","workflow.yml":"workflow","fetch_original194.py":"fetch","resume_compiled194.py":"runner"}[row.filename];
   check("inverse selects actual "+label,row.after===body(label));
 }
 const lexical={};
 for(const name of ["helper","wrapper","targets","runner","fetch","checker","preflight","collector","imported_runner"])lexical[name]=pythonDelimiterSanity(body(name));
 check("complete Python lexical delimiters and strings are balanced",Object.values(lexical).every(v=>v.balanced_delimiters));
 const workflow=body("workflow"), runner=body("runner"), checker=body("checker"), preflight=body("preflight"), collector=body("collector"), fetch=body("fetch"), imported=body("imported_runner");
 const actualPins=JSON.parse(workflow.match(/^\s+pins=(\{[^\n]+\})$/m)[1]);
 const expectedPins={"preflight.py":f.preflight.git_blob,"check.py":f.checker.git_blob,"collect_evidence.py":f.collector.git_blob,
  "run_imported_audits.py":f.imported_runner.git_blob,"admit_compiled194.py":f.helper.git_blob,
  "resume_compiled194.py":f.runner.git_blob,"fetch_original194.py":f.fetch.git_blob,
  "restore_inputs.py":f.wrapper.git_blob,"target_constants.py":f.targets.git_blob};
 check("workflow pins every selected host body exactly",identical(actualPins,expectedPins));
 check("runner pins the exact current/admission/fetch bodies",
  runner.includes('"restore_inputs.py": "'+f.wrapper.git_blob+'"')&&
  runner.includes('"admit_compiled194.py": "'+f.helper.git_blob+'"')&&
  runner.includes('"fetch_original194.py": "'+f.fetch.git_blob+'"'));
 check("checker pins the exact read-only runner",checker.includes('== "'+f.runner.git_blob+'"')&&
  checker.includes("resume.validate_resume(root, tmp, after=True, current_core=t)"));
 check("preflight parses all three new host files and pins their bodies",
  ["admit_compiled194.py","resume_compiled194.py","fetch_original194.py"].every(n=>preflight.includes('"'+n+'"'))&&
  [f.helper.git_blob,f.runner.git_blob,f.fetch.git_blob].every(p=>preflight.includes(p)));
 const exports=pyExports(current,target);
 const refsFound=[...new Set([...refs(checker,"t"),...refs(preflight,"t"),...refs(collector,"t"),...refs(imported,"t"),...refs(runner,"current"),...refs(runner,"c")])].sort();
 check("all concrete current-wrapper API references resolve",refsFound.every(n=>exports.has(n)),refsFound);
 const admissionExports=new Set([...source.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]).concat(["SPEC"]));
 const admissionRefs=[...new Set([...refs(runner,"admission"),...refs(runner,"a"),...refs(preflight,"admission")])].sort();
 check("all concrete admission API references resolve",admissionRefs.every(n=>admissionExports.has(n)),admissionRefs);
 check("exact historical core loader is used; no original main executes",
  runner.includes("old = admission.load_original194_core(original_directory)")&&
  runner.includes("admission.require_current194_core(current, old)")&&
  !/\b(?:old|admission|original_core)\.main\s*\(/.test(runner));
 check("original190 load_exact authority primitive is retained byte-exact",
  topDef(runner,"load_exact")===topDef(body("original190_runner"),"load_exact"));
 check("current carrier is bound to actual GITHUB_SHA before admission",
  runner.includes('assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]')&&
  runner.includes('assert snapshot["current_source_commit"] == os.environ["GITHUB_SHA"]')&&
  runner.includes('assert canonical["source_commit"] == os.environ["GITHUB_SHA"]'));
 check("host copies only28 exact returned product byte strings",
  runner.includes('assert set(plan["files"]) == set(a.SPEC["selected_product_paths"])')&&
  runner.includes('assert plan["ledger_write_permitted"] is plan["source_write_permitted"] is False')&&
  runner.includes('assert not (set(plan["files"]) & set(a.SPEC["rejected_partial_product_paths"]))')&&
  runner.includes('old.install_exact(root, name, raw)'));
 check("new294 snapshot precedes every fresh native process",
  runner.indexOf("a.snapshot_compiled194_preservation(")>runner.indexOf("old.install_exact(root, name, raw)")&&
  runner.includes('assert snapshot["accepted_product_fingerprints"] == context["intake"]["installed_dependency_fingerprints"]'));
 check("read-only checker entry has no installation or receipt write",
  !/\b(?:install_exact|write_receipt|write_bytes|write_text)\(/.test(topDef(runner,"validate_resume"))&&
  !/\b(?:install_exact|write_receipt|write_bytes|write_text)\(/.test(topDef(runner,"completion_result")));
 check("full helper canonical completion is mandatory",
  runner.includes("canonical = a.validate_compiled194_canonical_completion(")&&
  runner.includes('assert canonical["first_official_replays"] == 13')&&
  runner.includes('assert canonical["full_source_audits"] == 20 and canonical["explicit_arguments"] == 373'));


 check("all13 FIRSTs are required with zero unchanged/incomplete",
  checker.includes('replay["module_count"] == replay["requested_replay_count"] == 13')&&
  checker.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0')&&
  source.includes('replay["module_count"] == replay["requested_replay_count"] == 13'));
 check("exact final357 objects and all four original pending keys are bound",
  checker.includes('new_keys == continuation["after"]["preservation"]["final_new_module_keys"]')&&
  checker.includes('for module, key in continuation["original194"]["original_pending_module_keys"].items():')&&
  checker.includes('len(continuation["after"]["preservation"]["final_product_records"]) == 357'));
 check("no accepted or reused source recompilation is allowed",
  checker.includes('for module in t.APPLICATION_ACCEPTED_MODULES + continuation["original194"]["selected_modules"]')&&
  source.includes('r"(?<![A-Za-z0-9_.])" + re.escape(module)')&&
  source.includes('("Built ", "Rebuilt ", "Building ", "Compiling ")'));
 check("imported20 audit gate still covers all357 byte/stat fingerprints",
  ["ALL_TWENTY_FULL_IMPORTED_EXAMPLES_PASSED","all357_product_fingerprints_before","all357_product_fingerprints_after"].every(s=>checker.includes(s)&&imported.includes(s))&&
  checker.includes('assert full_audits["full_example_count"] == 20 and len(full_audits["results"]) == 13')&&
  checker.includes('assert fingerprints == full_audits["all357_product_fingerprints_before"] == full_audits["all357_product_fingerprints_after"]'));
 check("complete header-plus-proof-delimiter checks remain in both callers",
  checker.includes('text.count(header + " := by") == 1')&&
  preflight.includes('text.count(header + " := by") == 1')&&
  imported.includes('source.count(header + " := by") == 1'));
 check("live6535 and archived6517 ledgers remain distinct",
  checker.includes("assert len(original_raw) == 6535")&&checker.includes("assert len(archived_extra_raw) == 6517")&&
  checker.includes('assert ledger == {**original_ledger, **new_keys}')&&
  source.includes("Final ledger is not genuine6535 plus exactly thirteen FIRST keys"));
 check("canonical stdout remains compact but complete acceptance is written",
  checker.includes('.write_text(json.dumps(result, indent=2) + "\\n")')&&
  checker.includes('assert len(compact_stdout.encode("utf-8")) < 200000')&&
  !checker.includes("print(json.dumps(result"));
 const compact=checker.slice(checker.indexOf("compact_acceptance = {"));
 check("compact output omits full histories/types/maps",!compact.includes('"original_producer_histories":')&&!compact.includes('"complete_source_public_types":')&&!compact.includes('"original_product_records":'));
 check("all current raw continuation receipts have collector paths and printed identities",
  ["compiled-prefix-intake.json","compiled-prefix-after.json","original194-download.json","original194-artifact-metadata.json"].every(s=>collector.includes(s))&&
  collector.includes('"computed_git_blob": hashlib.sha1('));
 check("single complete original tree is retained with all18305 bound payloads",
  collector.includes('prefix = "original/compiled194/"')&&
  collector.includes("if len(original_files) != 18305:")&&
  collector.includes('for name in sorted(set(original_files) | {"artifact-bindings.json"}):'));
 check("exact four accepted donor views are nested under the one original194 archive",
  ["original/compiled194/original/centralone/","original/compiled194/original/centralone/original/uniform/","original/compiled194/original/centralone/original/history/","original/compiled194/original/actual1359/"].every(p=>collector.includes(p))&&
  checker.includes('centralone_directory = compiled194_directory / "original" / "centralone"')&&
  checker.includes('actual1359_directory = compiled194_directory / "original" / "actual1359"'));
 check("complete failures retain the exact original ZIP without another acquisition",
  collector.includes('if not complete_extraction:')&&
  collector.includes('zip_name = "original/compiled194.zip"')&&
  collector.includes('os.link(zip_source, destination)')&&
  collector.includes('count == before_zip.st_size == raw_zip_custody["expected_bytes"]')&&
  collector.includes('digest.hexdigest() == raw_zip_custody["expected_sha256"]'));
 check("ZIP failure evidence is streamed, source-qualified, and never acceptance",
  collector.includes('for chunk in iter(lambda: stream.read(1024 * 1024), b""):')&&
  collector.includes('"accepted_result_claimed": False')&&
  collector.includes('"EXACT_ORIGINAL194_ZIP_PRESERVED_AFTER_INCOMPLETE_EXTRACTION"')&&
  !collector.includes("zip_source.read_bytes()"));
 check("successful extraction does not duplicate the ZIP",
  collector.includes('"NOT_DUPLICATED_AFTER_COMPLETE_EXTRACTION" if complete_extraction')&&
  collector.indexOf('os.link(zip_source, destination)')<collector.indexOf("if complete_extraction:\n    binding_path"));
 check("partial extraction is only diagnostic; aliases are never synthesized",
  collector.includes('"diagnostics/original194-partial/" + name')&&
  collector.includes('"original194_partial_directory_diagnostics": partial_original_files')&&
  collector.includes('"case_aliases_synthesized": 0')&&
  fetch.includes("no missing case alias is manufactured"));
 const fetchOriginal=JSON.parse(fetch.split("ORIGINAL = ")[1].split("\nBINDING_PIN = ")[0]);
 const fetchBinding=JSON.parse(fetch.split("BINDING_PIN = ")[1].split("\nEXPECTED_PAYLOADS")[0]);
 check("download constants are exact immutable original194 authority",
  identical(fetchOriginal,{source_commit:spec.source_commit,run_id:spec.run_id,job_id:spec.job_id,run_attempt:spec.run_attempt,artifact:spec.artifact})&&
  identical(fetchBinding,spec.raw_receipt_pins["artifact-bindings.json"]));
 check("exact ZIP metadata/bytes/SHA precede extraction",
  fetch.includes('metadata["digest"] == "sha256:" + artifact["sha256"]')&&
  fetch.includes('metadata["workflow_run"]["head_sha"] == ORIGINAL["source_commit"]')&&
  fetch.includes('byte_count == artifact["bytes"] and digest.hexdigest() == artifact["sha256"]')&&
  fetch.indexOf('state["status"] = "EXACT_ORIGINAL194_ZIP_VERIFIED"')<fetch.indexOf("directory.mkdir()"));
 check("only one archive request; credential is not forwarded to storage",
  (fetch.match(/api \+ "\/zip"/g)||[]).length===1&&
  fetch.includes('urllib.request.Request(location), timeout=remaining()')&&
  !fetch.includes("Request(location, headers="));
 check("complete ZIP inventory and every bound member are authenticated",
  fetch.includes('set(entries) == set(files) | {"artifact-bindings.json"}')&&
  fetch.includes('record(binding_raw) == BINDING_PIN')&&
  fetch.includes('count == identity["bytes"] and digest.hexdigest() == identity["sha256"]')&&
  fetch.includes('actual == set(entries)'));
 check("ZIP traversal/duplicate/symlink/encryption guards remain strict",
  ['"Duplicate ZIP member path: "','path.as_posix() == name','part not in ("", ".", "..")','"Special or symlink ZIP member: "','not (info.flag_bits & 1)','"File/directory ZIP path collision"'].every(s=>fetch.includes(s)));
 const known=["artifact-bindings.json","TARGET_CONSTANTS.py","target_constants.py","original/centralone/controls.py"];
 const inventoryOk=arr=>new Set(arr).size===arr.length&&arr.length===known.length&&known.every(n=>arr.includes(n));
 const inventoryFixtures=[
  {name:"exact case-sensitive set",members:known,expected:true},
  {name:"missing lowercase alias",members:known.filter(n=>n!=="target_constants.py"),expected:false},
  {name:"duplicated uppercase alias",members:known.map(n=>n==="target_constants.py"?"TARGET_CONSTANTS.py":n),expected:false},
  {name:"extra unbound member",members:[...known,"extra"],expected:false},
  {name:"case-renamed control",members:known.map(n=>n==="original/centralone/controls.py"?"original/centralone/Controls.py":n),expected:false}
 ].map(r=>({...r,actual:inventoryOk(r.members)}));
 check("synthetic exact-inventory negative fixtures fail closed",inventoryFixtures.every(r=>r.actual===r.expected),inventoryFixtures);
 const replayOk=r=>r.modules===13&&r.requested===13&&r.unchanged===0&&r.incomplete===0&&r.audits===20&&r.source===r.expected&&r.source!==spec.source_commit;
 const replayBase={modules:13,requested:13,unchanged:0,incomplete:0,audits:20,source:"f".repeat(40),expected:"f".repeat(40)};
 const replayFixtures=[
  {name:"all13 firsts",input:replayBase,expected:true},
  {name:"incorrect9 firsts plus4 unchanged",input:{...replayBase,requested:9,unchanged:4},expected:false},
  {name:"incomplete first replay",input:{...replayBase,incomplete:1},expected:false},
  {name:"only19 source audits",input:{...replayBase,audits:19},expected:false},
  {name:"historical source reused as current",input:{...replayBase,source:spec.source_commit,expected:spec.source_commit},expected:false},
  {name:"current source mismatch",input:{...replayBase,source:"e".repeat(40)},expected:false}
 ].map(r=>({...r,actual:replayOk(r.input)}));
 check("synthetic replay/source epoch negative fixtures fail closed",replayFixtures.every(r=>r.actual===r.expected),replayFixtures);
 const preserveZip=x=>!x.complete&&x.stable&&x.bytes===spec.artifact.bytes&&x.sha===spec.artifact.sha256;
 const zipBase={complete:false,stable:true,bytes:spec.artifact.bytes,sha:spec.artifact.sha256};
 const zipFixtures=[
  {name:"failed extraction with exact ZIP",input:zipBase,expected:true},
  {name:"success avoids duplicate ZIP",input:{...zipBase,complete:true},expected:false},
  {name:"truncated ZIP",input:{...zipBase,bytes:zipBase.bytes-1},expected:false},
  {name:"wrong ZIP digest",input:{...zipBase,sha:"0".repeat(64)},expected:false},
  {name:"ZIP mutated during hash",input:{...zipBase,stable:false},expected:false}
 ].map(r=>({...r,actual:preserveZip(r.input)}));
 check("synthetic failure-ZIP custody fixtures distinguish preservation",zipFixtures.every(r=>r.actual===r.expected),zipFixtures);
 const stageNames=[...workflow.matchAll(/^      - name: (.+)$/gm)].map(m=>m[1]);
 const ordered=["Authenticate and extract","Restore266","Admit28","Run unchanged canonical","Compile twenty","Require294","Bind13","Preserve complete"];
 let at=-1;
 for(const prefix of ordered){const next=stageNames.findIndex((s,i)=>i>at&&s.startsWith(prefix));check("workflow sequence: "+prefix,next>at);at=next;}
 check("workflow never downloads the prior nested donors separately",
  !workflow.includes("actions/download-artifact")&&
  (workflow.match(/\/fetch_original194\.py/g)||[]).length===1);
 check("all four restore arguments use actual original194 nested paths",
  ["compiled194-donor/original/centralone/original/uniform","compiled194-donor/original/centralone/original/history","compiled194-donor/original/centralone\"","compiled194-donor/original/actual1359"].every(p=>workflow.includes(p)));
 const nativeCommand=body("base_workflow").split('          timeout 1800 python3 -B tools/verify.py')[1].split("\n")[0];
 check("unchanged canonical native command and1800 budget",workflow.includes('          timeout 1800 python3 -B tools/verify.py'+nativeCommand)&&manifest.resource_limits.native_wall_seconds===1800&&manifest.resource_limits.native_cpu_seconds===1800);
 check("all resource ceilings stay unchanged or tighten read-only stages",
  workflow.includes("timeout-minutes: 60")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&
  workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&workflow.includes('KERNEL_REPLAY_BATCH_SIZE: "1"')&&
  manifest.resource_limits.virtual_memory_kib===8388608&&manifest.resource_limits.restore_wall_seconds===300&&
  manifest.resource_limits.imported_audit_wall_seconds===900&&manifest.resource_limits.audit_file_wall_seconds===60&&
  !/\b(?:ulimit -[vt]|timeout) (?:[2-9]\d{3,}|9\d{6,})\b/.test(workflow.replaceAll("ulimit -v 8388608","")));
 check("preflight keeps the exact14 fresh canonical additions and base absence guards",
  preflight.includes('active == expected')&&preflight.includes('base + ":" + name')&&
  preflight.includes('returncode != 0, name')&&preflight.includes('split("\\t", 1)[0] == "A"'));
 check("explicit retirement base requirement is recorded, not bypassed",
  input.future_base.status==="UNBOUND_EXPLICIT_RETIREMENT_REQUIRED"&&input.future_base.current_live_unaccepted_roots===13&&
  input.future_base.preflight_addition_absence_guard_unchanged===true&&input.future_base.base_commit===null);
 check("historical AGENTS omission remains the exact helper rule",
  spec.historical_instruction.computed_git_blob==="08af4a0f492127612e865341a43a1f9a8dc9037f"&&
  identical(spec.historical_instruction.allowed_omitted_protected_paths,["AGENTS.md"])&&
  source.includes("EXACT_HISTORICAL_GIT_AND_AUTHENTICATED_INTAKE_NOT_ARCHIVE_RECONSTRUCTION"));
 check("no native/provider/ref work is claimed",input.work.performed_python===false&&input.work.performed_lean===false&&input.work.provider_acquisitions===0&&input.work.ref_mutations===0);
 return {
  schema:"p196-original194-complete-host-author-static-checks-v1",
  status:"AUTHOR_STATIC_PASS_NATIVE_AND_INDEPENDENT_GATE_PEER_PENDING",
  check_count:checks.length,checks,inverses:inverse,python_lexical_only:lexical,
  resolved_wrapper_apis:refsFound,resolved_admission_apis:admissionRefs,
  scope:spec.scope,product_path_coverage:productCoverage,
  fixtures:{kind:"SYNTHETIC_CONTRACT_REGRESSIONS_NOT_RUNTIME_EVIDENCE",inventory:inventoryFixtures,replay:replayFixtures,zip_failure_custody:zipFixtures},
  preserved_original_selected_modules:spec.selected_modules,
  current_source_repairs:spec.source_repairs,
  native_protocol:{reused_compiles:4,new_builds:9,first_replays:13,source_audits:20,imported_files:13,imported_examples:20,explicit_arguments:373},
  future_base:input.future_base,
  limitations:{python_ast_or_controller_execution:false,lean_or_kernel_execution:false,original_archive_acquired:false,
   actual_case_sensitive_inventory_confirmed:false,actual_original_product_records:null,actual_original_pending_keys:null,
   native_fit_claimed:false,source_or_ref_mutations:false}
 };
}

