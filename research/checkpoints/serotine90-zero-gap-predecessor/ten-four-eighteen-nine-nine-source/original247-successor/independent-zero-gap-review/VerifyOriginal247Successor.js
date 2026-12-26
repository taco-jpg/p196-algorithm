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



function verify247(input) {
 const a=JSON.parse(input.author_input.text), checks=[];
 function check(name,ok,detail=null){checks.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error("FAIL: "+name);}
 function same(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return JSON.stringify(ka)===JSON.stringify(kb)&&ka.every(k=>same(a[k],b[k]));}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function count(s,x){return x===""?(s===""?1:0):s.split(x).length-1;}
 function jsonLiteral(src,name){const m=src.match(new RegExp(name+" = json\\.loads\\(r'''([\\s\\S]*?)'''\\)"));if(!m)throw Error("JSON literal absent: "+name);return JSON.parse(m[1]);}
 function fn(src,name){const ls=src.split("\n"),start=ls.findIndex(x=>x.startsWith("def "+name+"("));if(start<0)throw Error("Function absent: "+name);let end=start+1;while(end<ls.length&&(!/^\S/.test(ls[end])||ls[end].startsWith("#")))end++;return ls.slice(start,end).join("\n");}
 function all(src,items){return items.every(x=>src.includes(x));}
 const selected=a.selected,source=n=>selected[n].text;
 const core=source("restore_inputs.py"),reader=source("original239_authority.py"),fetch=source("fetch_original247.py"),collector=source("collect_evidence.py"),workflow=source("native9-workflow.yml"),preflight=source("preflight.py");
 const m=JSON.parse(source("candidate-inputs.json")),spec=JSON.parse(source("original247-spec.json")),parent=JSON.parse(source("original239-spec.json")),c=jsonLiteral(source("target_constants.py"),"_CONSTANTS"),helpers=jsonLiteral(core,"HELPER_BLOBS");
 const j=a.complete_inverse.body;
 check("author fixture exact immutable identity",gitBlob(input.author_input.text)===input.author_input.git_blob);
 check("author verifier exact immutable identity",gitBlob(input.author_verifier.text)===input.author_verifier.git_blob);
 check("author result exact immutable identity",gitBlob(input.author_result.text)===input.author_result.git_blob);
 check("independent known-byte SHA256 vectors",sha256Text("")==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"&&sha256Text("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 check("complete root inverse exact immutable identity",gitBlob(input.inverse.text)===input.inverse.git_blob&&same(JSON.parse(input.inverse.text),j));
 check("independent held selected identities",Object.entries(input.expected_selected).every(([n,p])=>selected[n]&&selected[n].git_blob===p));
 for(const [n,row] of Object.entries(selected))check(n+" full selected byte identity",gitBlob(row.text)===row.git_blob&&utf8(row.text).length===row.bytes);
 for(const [n,row] of Object.entries(a.baseline))check(n+" historical baseline byte identity",gitBlob(row.text)===row.git_blob&&utf8(row.text).length===row.bytes);
 check("unchanged historical spec and six runtime dependencies",["target_constants.py","native9_inputs.py","original239-spec.json","original423_inputs.py","check.py","run_imported_audits.py"].every(n=>source(n)===a.baseline[n].text));
 const derived=[];let stages=0,positions=0;
 check("eight complete file inverses",j.files.length===8&&j.total_files===8);
 for(const file of j.files){
  const key=file.path.endsWith(".yml")?"native9-workflow.yml":file.path;
  check(key+" matches independently selected full body",file.after===source(key)&&gitBlob(file.after)===file.selected_blob);
  check(key+" full baseline integrity",file.baseline_blob===null?file.before==="":gitBlob(file.before)===file.baseline_blob);
  let x=file.before;const psAll=[];
  for(let i=0;i<file.stages.length;i++){
   const s=file.stages[i],ps=[];
   if(s.old===""){if(x!=="")throw Error("nonempty creation");ps.push(0);}else{for(let off=0;;){const p=x.indexOf(s.old,off);if(p<0)break;ps.push(p);off=p+s.old.length;}}
   if(ps.length!==s.occurrences||!eq(ps,s.positions))throw Error("literal position "+key+" "+i);
   const oldHash=gitBlob(x);x=s.old===""?s.new:x.split(s.old).join(s.new);
   psAll.push({ordinal:i,label:s.label,positions:ps,before:oldHash,after:gitBlob(x)});stages++;positions+=ps.length;
  }
  check(key+" complete forward",x===file.after);
  for(let i=file.stages.length-1;i>=0;i--){const s=file.stages[i];for(const p of [...s.positions].reverse()){if(x.slice(p,p+s.new.length)!==s.new)throw Error("inverse span");x=x.slice(0,p)+s.old+x.slice(p+s.new.length);}}
  check(key+" complete reverse",x===file.before);
  derived.push({file:file.path,baseline:file.baseline_blob,selected:file.selected_blob,stages:psAll});
 }
 check("67 complete stages and 69 positions",stages===67&&positions===69&&j.total_stages===67&&j.total_positions===69);
 const log=a.original247_log.text,summary=[...log.matchAll(/\{[^\n]*"copied_files": 22818[^\n]*\}/g)];
 check("saved actual247 whole log identities",gitBlob(log)==="c8ae1043786cebd2215622ac6ca1b7c67bfc2c2b"&&utf8(log).length===102290&&same(spec.whole_log,{bytes:102290,computed_git_blob:gitBlob(log),sha256:sha256Text(log)}));
 check("one actual247 collector observation",summary.length===1);
 const observed=JSON.parse(summary[0][0]);
 check("exact observed payloads binding and missing inventory",observed.copied_files===22818&&same(observed.binding,spec.binding)&&eq(observed.missing,spec.expected_missing)&&observed.missing.length===518&&same(observed.custody_errors,[]));
 check("failed current247 has complete retained239 but no acceptance",observed.original239_complete===true&&observed.verified_zip_fallback===null&&observed.acceptance_claimed===false&&spec.original247_native_acceptance===false&&spec.original247_lean_executed===false);
 check("actual failure is missing historical central registry",all(log,["authenticate_parent_directory","FileNotFoundError: [Errno 2] No such file or directory: '/home/runner/work/_temp/serotine90-ten-four-eighteen-nine-nine-source-original239-donor/lean/registry.json'"]));
 check("actual239 acquisition completed before247 failure",all(log,['"status": "EXACT_ORIGINAL239_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"','"artifact_id": 17908720690','"bound_payloads": 22642']));
 check("actual247 uploaded artifact identity",log.includes("Final size is "+spec.original247.artifact.bytes+" bytes. Artifact ID is "+spec.original247.artifact.id)&&log.includes(spec.original247.artifact.sha256)&&spec.original247.artifact.id===17912231020);
 check("actual247 source run job and attempt",spec.original247.source_commit==="d3a1649978f0afca30ead04b031c5ae56405f620"&&spec.original247.run_id===51946904331&&spec.original247.job_id===160609809412&&spec.original247.run_attempt===1);
 const allProducts=[...c.PLANNED_RETAINED_PRODUCT_PATHS_IF_ORIGINAL239_SUCCEEDS,...c.APPLICATION_FRESH_PRODUCT_PATHS];
 check("all511 current product paths absent in failed247",allProducts.length===511&&new Set(allProducts).size===511&&allProducts.every(x=>spec.expected_missing.includes(x)));
 const missingOther=spec.expected_missing.filter(x=>!allProducts.includes(x));
 check("remaining absence is ledger plus six current receipts",eq(missingOther,["lean/.lake/kernel-replay-ok.json",c.APPLICATION_RUNTIME+"-acceptance.json",c.APPLICATION_RUNTIME+"-after.json",c.APPLICATION_RUNTIME+"-full-imported-audits.json",c.APPLICATION_RUNTIME+"-intake.json",c.APPLICATION_RUNTIME+"-verification.json",c.APPLICATION_RUNTIME+"-verification.log"]));
 check("same complete original239 descriptor",same(spec.original239,{source_commit:parent.source_commit,run_id:parent.run_id,job_id:parent.job_id,run_attempt:parent.run_attempt,artifact:parent.artifact})&&spec.original239_files===22643&&spec.original239_files===parent.expected_total_files&&same(spec.original239_binding,parent.raw_receipt_pins["artifact-bindings.json"]));
 check("exact carrier and nested view counts",spec.expected_payloads===22818&&spec.expected_total_files===22819&&spec.original239_prefix==="original/original239/"&&spec.output_prefix==="original/original247/");
 check("new sole247 acquisition and no repeated239 or423",spec.current247_acquisitions===1&&spec.original239_acquisitions===0&&spec.original423_provider_acquisitions===0&&spec.original423_git_blob_acquisitions===0&&spec.original_proof_reexecutions===0);
 check("future runtime metadata remains unbound",["current_runtime_base","current_runtime_source","current_runtime_run","current_runtime_job","current_runtime_acceptance"].every(k=>spec[k]===null));


 const pathDelta=JSON.parse(input.path_inverse.text);
 check("exact nested-path inverse raw identity",gitBlob(input.path_inverse.text)===input.path_inverse.git_blob&&input.path_inverse.git_blob==="e013ab29c862a71190bdea8cbbb2b9a27a23f043");
 const fa77=reader.replace(pathDelta.after,pathDelta.before),oldReader=a.baseline["original239_authority.py"].text,reg=j.root_registry_repair;
 check("one-span path delta preserves fa77",count(reader,pathDelta.after)===1&&gitBlob(fa77)==="fa77ebac5029ca56897663c024922f3110ee8149"&&gitBlob(reader)===pathDelta.selected&&fa77.replace(pathDelta.before,pathDelta.after)===reader);
 check("exact nested-path source position",eq([fa77.indexOf(pathDelta.before)],pathDelta.positions)&&pathDelta.occurrences===1);
 check("owned runner root and three literal path components",all(pathDelta.after,['Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)','("serotine90-ten-four-eighteen-nine-nine-source-original247-donor",\n                 "original", "original239")']));
 check("all three nested components nonsymlink directories",all(pathDelta.after,["expected_view = expected_view / part","expected_view.is_dir() and not expected_view.is_symlink()"]));
 check("exact equality replaces old basename allowance",pathDelta.after.includes("require(directory == expected_view,")&&!pathDelta.after.includes(".endswith(")&&!fn(reader,"authenticate_parent_directory").includes('directory.name == SPEC["directory_name"]'));
 check("fa77 central registry provenance correction literal",oldReader.replace(reg.before,reg.after)===fa77&&reg.selected==="fa77ebac5029ca56897663c024922f3110ee8149");
 check("central registry current source check preserves exact pin",all(reg.after,['raw = c.regular_bytes(checkout, registry["path"])','c.git_blob(raw) == registry["git_blob"]'])&&!reg.after.includes("c.regular_bytes(directory"));
 check("historical25 archive/current owner checks unchanged",reader.includes('raw = c.regular_bytes(directory, name)\n        require(c.git_blob(raw) == pin and c.regular_bytes(checkout, name) == raw,\n                "Original239 current/archived owner differs: " + name)')&&Object.keys(parent.owner_pins).length===25);
 check("independent central registry full bytes",gitBlob(input.central_registry.text)===input.central_registry.git_blob&&input.central_registry.git_blob===parent.central_registry.git_blob);
 const central=JSON.parse(input.central_registry.text),owner=parent.central_registry;
 check("current central owner retains existing423 roots and modules",central.projects[owner.supplier_project].modules.includes(owner.supplier_module)&&central.projects[owner.supplier_project].roots.includes(owner.supplier_module));
 const rNames=[...oldReader.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
 check("all other historical reader functions literal",rNames.filter(n=>n!=="authenticate_parent_directory").every(n=>fn(oldReader,n)===fn(reader,n)),rNames.filter(n=>n!=="authenticate_parent_directory"));
 check("historical parent source and key scopes remain63 and18",parent.all_parent_modules.length===63&&Object.keys(parent.all_parent_keys).length===63&&Object.keys(parent.new_original_eighteen_keys).length===18);
 check("full original239 acceptance stays separately byte-pinned",parent.full_acceptance_bytes===46854685&&parent.full_acceptance_raw_readback_before_runtime===false&&reader.includes('c.check_record(raw, expected, "Complete original239 raw receipt " + name)'));
 const oldCore=a.baseline["restore_inputs.py"].text,cNames=[...oldCore.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
 const changed=new Set(["expected_manifest","runtime_paths","validate_acquisition","prepare_restore_admit","validate_intake","finish_after_and_check"]);
 check("all non-adapted current CORE functions literal",cNames.filter(n=>!changed.has(n)).every(n=>fn(oldCore,n)===fn(core,n)),cNames.filter(n=>!changed.has(n)));
 check("all original mathematical and imported result guards literal",fn(oldCore,"require_application_target_pins")===fn(core,"require_application_target_pins")&&fn(oldCore,"validate_current_canonical")===fn(core,"validate_current_canonical")&&fn(oldCore,"validate_full_imported")===fn(core,"validate_full_imported"));
 check("new helper import never calls downloader main",core.includes('f = _load_local("fetch_original247.py", CARRIER_READER_BLOB, "original247_views")')&&core.includes("CARRIER = copy.deepcopy(f.SPEC)")&&!core.includes("f.main("));
 check("live runtime donor and423 paths are actual nested members",all(fn(core,"runtime_paths"),['outer = tmp / CARRIER["directory_name"]','donor = outer.joinpath(*c._relative(CARRIER["original239_prefix"].rstrip("/")))','supplier = outer.joinpath(*c._relative(CARRIER["original423_zip_member"]))']));
 check("current acquisition checks source and sole recorded attempt",all(fn(core,"validate_acquisition"),['state["source_commit"] == os.environ["GITHUB_SHA"]','state["original"] == CARRIER["original247"]','state["archive_acquisitions"] == state["current247_acquisitions"] == 1','state["original239_acquisitions"] == state["original423_provider_acquisitions"]','== state["original423_git_blob_acquisitions"] == 0']));
 check("acquisition rechecks SAME verified ZIP full stat identity",all(fn(core,"validate_acquisition"),['state["verified_zip_stat"] == {','"dev": st.st_dev, "ino": st.st_ino, "mode": st.st_mode, "size": st.st_size,','"mtime_ns": st.st_mtime_ns, "ctime_ns": st.st_ctime_ns']));
 check("acquisition checks complete current247 directory and retained views",all(fn(core,"validate_acquisition"),['c.check_record(binding_raw, CARRIER["binding"]','actual == set(binding["files"]) | {"artifact-bindings.json"}','retained = f.validate_retained_inputs(outer, binding, remaining)','state["original239"] == retained["original239"]','state["original423"] == retained["original423"]']));
 const prep=fn(core,"prepare_restore_admit");
 check("authenticate all original authority before any installation",prep.indexOf("parent = p.authenticate_original239(donor, root)")<prep.indexOf("legacy.install_exact(")&&prep.indexOf("supplier_inputs = validate_supplier_before_install")<prep.indexOf("legacy.install_exact("));
 check("prepare restores441 plus actual423 seven then protects448",all(prep,['len(parent["products"]) == 441 and len(parent["ledger_raw"]) == 10148','len(install) == 442 and len(supplier_inputs["products"]) == 7','len(all_bytes) == 448','len(fingerprints) == 448']));
 check("genuine10148-byte ledger unchanged during restoration",all(prep,['regular_bytes(root, LEDGER) == parent["ledger_raw"]','"ledger_entries_synthesized": 0','c.require_fresh_products_absent(root)']));
 check("after does fresh historical validation before canonical acceptance",fn(core,"finish_after_and_check").indexOf("parent = p.authenticate_original239(donor, root)")<fn(core,"finish_after_and_check").indexOf("canonical = validate_current_canonical"));
 check("intake validates live current paths and all448 original fingerprints",all(fn(core,"validate_intake"),['current_root, current_tmp, donor, supplier = runtime_paths()','validate_acquisition(tmp, donor, supplier)','intake["installed_dependency_fingerprints"] ==','fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)']));
 check("ledger after is exactly original239 plus nine actual keys",all(fn(core,"validate_current_canonical"),['ledger == {**parent["ledger"], **keys}','replay["accepted_module_keys"] == keys','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','"An old absent accepted key was synthesized"']));


 check("source and full imported statements stay9/11/120",c.APPLICATION_MODULES.length===9&&c.APPLICATION_AUDITS.length===11&&eq(Object.values(c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),[8,0,10,10,23,9,9,9,9,24,9])&&Object.values(c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((x,y)=>x+y,0)===120);
 check("full result map keys retain exact eleven public endpoints",same(Object.keys(c.APPLICATION_PUBLIC_TYPES).sort(),[...c.APPLICATION_AUDITS].sort())&&same(Object.keys(c.APPLICATION_RESULT_TYPES).sort(),[...c.APPLICATION_AUDITS].sort()));
 check("all nine full audit files preserve endpoint order and arguments",eq(c.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.endpoints),c.APPLICATION_AUDITS)&&eq(c.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.explicit_arguments),Object.values(c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)));
 const expectedHelpers={...JSON.parse(a.baseline_manifest.text).helper_blobs};
 delete expectedHelpers["fetch_original239.py"];
 for(const n of ["original239_authority.py","fetch_original247.py","original247-spec.json","collect_evidence.py","preflight.py"])expectedHelpers[n]=selected[n].git_blob;
 check("all16 helper pins exactly rebound with no historical drift",same(helpers,expectedHelpers)&&same(m.helper_blobs,helpers)&&Object.keys(helpers).length===16);
 let expected={...JSON.parse(a.baseline_manifest.text)};
 Object.assign(expected,{base_commit:null,restorer_source_git_blob:selected["restore_inputs.py"].git_blob,helper_blobs:expectedHelpers,original247:spec,original239_acquisitions:0,current247_acquisitions:1,original423_provider_acquisitions:0,original423_git_blob_acquisitions:0});
 check("complete64-field NULL manifest exact projection",Object.keys(m).length===64&&same(expected,m));
 const bindings={packet:c.APPLICATION_PACKET,runtime:c.APPLICATION_RUNTIME,registry_key:c.APPLICATION_PROJECT,workflow_path:c.APPLICATION_WORKFLOW,targets:c.APPLICATION_SOURCE_INPUTS,endpoints:c.APPLICATION_AUDITS,imported_audit_inputs:c.APPLICATION_IMPORTED_AUDIT_INPUTS,audit_explicit_argument_counts:c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:c.APPLICATION_PUBLIC_TYPES,audit_result_types:c.APPLICATION_RESULT_TYPES,source_audit_declarations:c.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:c.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:c.APPLICATION_FRESH_DEPENDENCIES,source_graph:c.APPLICATION_SOURCE_GRAPH,full_support_literals:c.APPLICATION_SUPPORT_LITERALS,original239:parent,original423:c.ORIGINAL423,required_foundation_match:c.REQUIRED_FOUNDATION_MATCH,owner_pins:parent.owner_pins,supplier_central_owner:parent.central_registry,source_annex_index:c.SOURCE_ANNEX_INDEX,source_annex_peer:c.SOURCE_ANNEX_PEER,canonical_verifier:c.CANONICAL_VERIFIER,source_validator:c.SOURCE_VALIDATOR,resource_limits:c.RESOURCE_LIMITS};
 check("all25 direct independent manifest/source mappings",Object.entries(bindings).every(([k,v])=>same(m[k],v)),Object.keys(bindings));
 check("full historical source/owner maps preserved",same(m.retained_modules,c.PLANNED_RETAINED_MODULES_IF_ORIGINAL239_SUCCEEDS)&&m.retained_modules.length===64&&Object.keys(m.retained_accepted_keys).length===64&&Object.keys(m.owner_pins).length===25);
 check("original239 key map plus SAME423 key only",same(m.retained_accepted_keys,{...parent.all_parent_keys,[c.ORIGINAL423.module]:c.ORIGINAL423.historical_authority.original_accepted_module_key}));
 check("twelve imported keys and52 retained-only order exact",same(m.imported_module_keys,Object.fromEntries(c.APPLICATION_IMPORTED_MODULES.map(x=>[x,m.retained_accepted_keys[x]])))&&eq(m.retained_not_imported_modules,m.retained_modules.filter(x=>!c.APPLICATION_IMPORTED_MODULES.includes(x)))&&m.expected_imported_modules===12&&m.expected_retained_unimported_modules===52);
 check("current scope64/448/449 to73/511 unchanged",m.expected_retained_modules===64&&m.expected_retained_products===448&&m.expected_installed_files_including_genuine_ledger===449&&m.expected_fresh_products===63&&m.expected_final_products===511&&m.expected_parent_products===441&&m.expected_supplier_products===7);
 check("unbound current acceptance and no proof replay permission",m.base_commit===null&&m.current_runtime_authority.ready===false&&Object.entries(m.current_runtime_authority).filter(([k])=>k!=="ready").every(([,v])=>v===null)&&m.original_proof_reexecution_allowed===false);
 const fetchMain=fn(fetch,"main"),retained=fn(fetch,"validate_retained_inputs");
 check("one guarded original247 endpoint acquisition",count(fetchMain,'api + "/zip"')===1&&fetchMain.includes('ORIGINAL["artifact"]["id"]')&&fetchMain.indexOf('state["current247_acquisitions"] = 1')<fetchMain.indexOf('api + "/zip"'));
 check("fetch fixed source spec authenticated before network",all(fetch,['record(_SPEC_RAW)["computed_git_blob"] == CARRIER_SPEC_BLOB','ORIGINAL = SPEC["original247"]']));
 check("single fresh hosted Linux temp download destination",all(fetchMain,['os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"','os.environ.get("RUNNER_OS") == "Linux"','all(not p.exists() and not p.is_symlink()','for p in (receipt_path, metadata_path, zip_path, directory)']));
 check("fetch exact provider and ZIP byte/SHA pins",all(fetchMain,['metadata["workflow_run"]["head_sha"] == ORIGINAL["source_commit"]','metadata["digest"] == "sha256:" + artifact["sha256"]','byte_count == artifact["bytes"] and digest.hexdigest() == artifact["sha256"]']));
 check("fetch authenticates all22818 payloads and original binding",all(fetchMain,['record(binding_raw) == BINDING_PIN','set(entries) == set(files) | {"artifact-bindings.json"}','count == identity["bytes"] and digest.hexdigest() == identity["sha256"]','actual == set(entries)']));
 check("ZIP extraction rejects path alias link encryption and collision",all(fetch,["path.as_posix() == name",'all(part not in ("", ".", "..") and ":" not in part','info.filename == info.orig_filename','spelling not in all_names','kind in (0, stat.S_IFDIR if info.is_dir() else stat.S_IFREG)','not (info.flag_bits & 1)','"File/directory ZIP path collision"']));
 check("nested239 map equality includes exact original binding once",all(retained,['record(parent_raw) == SPEC["original239_binding"]','nested == expected_nested and len(nested) == SPEC["original239_files"]','binding["original239_complete"] is True','binding["original239_verified_zip_fallback"] is None']));
 check("current247 absence and thirteen fixed historical sources enforced",all(retained,['not set(SPEC["expected_missing"]) & set(files)','for name, expected in SPEC["original247_fixed_source_files"].items():','record(raw)["computed_git_blob"] == expected'])&&Object.keys(spec.original247_fixed_source_files).length===13);
 check("exact423 ZIP and original base64 metadata are SAME bytes",all(retained,['record(raw_zip) == expected_zip','base64.b64decode(encoded, validate=True)','base64.b64encode(decoded).decode("ascii") == encoded and decoded == raw_zip']));
 check("423 view validation contains no acquisition or installation",!/urllib|urlopen|install_exact|subprocess|shutil\.(copy|move)/.test(retained));
 check("all original proof/library execution entrypoints remain unused",!core.includes("legacy.main(")&&!reader.includes('parent.main(')&&!reader.includes('old.main(')&&!fetch.includes("lake")&&!fetch.includes("tools/verify.py --"));
 check("fetch bounds unchanged 290 seconds and16GiB expansion",fetch.includes("MAX_SECONDS = 290")&&fetch.includes("MAX_EXPANDED_BYTES = 16 * 1024 ** 3"));


 const colMain=fn(collector,"main"),fallback=fn(collector,"early_original_zip_fallback"),preserve=fn(collector,"preserve_original");
 check("collector creates verified ZIP fallback before expensive traversal",colMain.indexOf("early_original_zip_fallback()")<colMain.indexOf("preserve_current()")&&colMain.indexOf("preserve_current()")<colMain.indexOf("preserve_original()"));
 check("ZIP fallback binds actual downloader identity and full stat",all(fallback,['state.get("archive_hash_verified")','state["source_commit"] == os.environ["GITHUB_SHA"]','state["archive_acquisitions"] == state["current247_acquisitions"] == 1','"ctime_ns": actual.st_ctime_ns','os.link(archive, output, follow_symlinks=False)']));
 check("actual acquisition counter observed independently of download success",all(fallback,['CURRENT247_ACQUISITIONS = observed["current247_acquisitions"]','type(observed["current247_acquisitions"]) is int','observed["current247_acquisitions"] in (0, 1)']));
 check("one complete outer247 tree preserved exactly once",all(preserve,['prefix == "original/original247/"','for name, pin in sorted(files.items()):','copy_exact(directory, name, prefix + name, pin)','copy_exact(directory, "artifact-bindings.json", prefix + "artifact-bindings.json")']));
 check("nested239 and423 only derived as views",all(preserve,['"original239": prefix + CARRIER["original239_prefix"]','"original423_published_zip": prefix + CARRIER["original423_zip_member"]','views["original247_" + key] = prefix + value']));
 check("ZIP fallback removed only after all original files linked",preserve.indexOf("ORIGINAL_LINKED = True")>preserve.indexOf('copy_exact(directory, "artifact-bindings.json"')&&preserve.indexOf("(OUTPUT / ZIP_FALLBACK).unlink()")>preserve.indexOf("ORIGINAL_LINKED = True"));
 check("original member rehash and exact inventory guard",all(preserve,['actual == set(files) | {"artifact-bindings.json"}','retained = f.validate_retained_inputs(directory, binding, remaining)','binding["missing"] == CARRIER["expected_missing"]','binding["custody_errors"] == []']));
 check("no second423 donor ZIP copy or second239 tree",!fn(collector,"preserve_current").includes('copy_exact(TMP, published.name')&&!collector.includes('"original/original239/"')&&!collector.includes('original239-donor'));
 check("source-only collector has no network or compiler invocation",!/urllib|requests\.|subprocess|Popen|urlopen/.test(collector));
 check("bounded cleanup remains usable after member deadline",!fn(collector,"retain_small_failure_sources").includes("remaining()")&&fn(collector,"retain_small_failure_sources").includes("512 * 1024")&&collector.includes("FALLBACK_BYTES <= 2 * 1024 * 1024"));
 check("failure receipt and observed custody remain honest",all(colMain,['"original247_complete": ORIGINAL_LINKED','"original247_verified_zip_fallback": ZIP_FALLBACK','"current247_acquisitions": CURRENT247_ACQUISITIONS','"native_acceptance_claimed_by_collector": False','if ERRORS:','raise SystemExit(1)']));
 check("actual current receipts preserved then exported without reserialization",all(collector,['"-verification.json", "-verification.log", "-full-imported-audits.json"','"-after.json", "-acceptance.json", "-check-failure.json"','raw = c.regular_bytes(OUTPUT, name, max_bytes=MAX_RAW_FILE)','"json_reserialized": False']));
 check("raw current receipt visibility limits unchanged",all(collector,["MAX_RAW_FILE = 32 * 1024 * 1024","MAX_RAW_TOTAL = 64 * 1024 * 1024","RAW_CHUNK = 49152",'"ARTIFACT_ONLY_EXPLICIT_RAW_BOUND"','"original239_large_acceptance_exported": False']));
 check("collector complete final inventory covers actual files",all(colMain,['actual == set(FILES) | {"artifact-bindings.json"}','all(not path.is_symlink() for path in OUTPUT.rglob("*"))']));
 const oldWorkflow=a.baseline_workflow.text;
 const sparse=s=>s.split("          sparse-checkout: |\n")[1].split("      - name:")[0].split("\n").map(x=>x.trim()).filter(Boolean);
 const patterns=sparse(workflow);
 check("all24 sparse patterns unchanged",patterns.length===24&&eq(patterns,sparse(oldWorkflow)));
 const paths=new Set([m.packet+"/candidate-inputs.json",m.packet+"/restore_inputs.py",m.packet+"/Registry.json",m.packet+"/native9-workflow.yml",m.workflow_path,m.registry_path,"lean/registry.json","AGENTS.md",".github/workflows/verify.yml",
 ...Object.keys(m.helper_blobs).map(n=>m.packet+"/"+n),...Object.keys(m.protected_source_pins),...Object.keys(m.protected_control_sha256),...m.protected_control_paths,...Object.keys(m.owner_pins),...m.source_graph.map(r=>r.path),...m.targets.map(r=>r.path),...m.imported_audit_inputs.map(r=>r.path),...m.retained_modules.map(n=>"lean/"+n.replace(/\./g,"/")+".lean")]);
 function covered(path){return patterns.some(p=>p==="**/AGENTS.md"?(path==="AGENTS.md"||path.endsWith("/AGENTS.md")):p.endsWith("/")?path.startsWith(p.slice(1)):path===p.slice(1));}
 const authorityPaths=[...paths].sort(),listed=a.path_closure.paths;
 check("independent full170 current-source closure",authorityPaths.length===170&&authorityPaths.every(covered));
 const omissions=authorityPaths.filter(x=>!listed.includes(x));
 check("historical169 inventory has only identified central-registry omission",eq(omissions,["lean/registry.json"])&&listed.every(x=>paths.has(x))&&listed.length===169);
 check("all22 optional instruction routes remain covered",a.path_closure.ancestor_instruction_paths.length===22&&a.path_closure.ancestor_instruction_paths.every(covered));
 check("both staged and canonical target/audit paths covered",m.targets.every(r=>covered(r.path)&&covered(r.canonical_path))&&m.imported_audit_inputs.every(r=>covered(r.path)));
 const pinsMatch=workflow.match(/          pins = (\{[\s\S]*?\n          \})/);
 check("workflow full pin dictionary exists",!!pinsMatch);
 const workflowPins=JSON.parse(pinsMatch[1]);
 check("workflow exactly binds17 current CORE/helpers",same(workflowPins,{"restore_inputs.py":selected["restore_inputs.py"].git_blob,...helpers})&&Object.keys(workflowPins).length===17);
 check("workflow downloads only current247 once",workflow.includes("/fetch_original247.py")&&!workflow.includes("/fetch_original239.py")&&count(workflow,"timeout 300 python3 -B "+m.packet+"/fetch_original247.py")===1);
 check("workflow single live preparation and fresh checker",count(workflow,"/restore_inputs.py prepare_restore_admit")===1&&count(workflow,m.packet+"/check.py")===1);
 check("workflow resource limits remain300/1800/900/60/8GiB/serial1",same(m.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1})&&all(workflow,['timeout-minutes: 60','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','ulimit -v 8388608','timeout 1800 python3 -B tools/verify.py --changed','timeout 900 python3 -B']));
 check("workflow read-only permissions exact parent depth and noncancellation",all(workflow,['contents: read','actions: read','fetch-depth: 2','sparse-checkout-cone-mode: false','cancel-in-progress: false']));
 check("whole-evidence collection and upload always run",count(workflow,"if: always()")===2&&workflow.includes("include-hidden-files: true")&&workflow.includes("retention-days: 30"));
 check("preflight exact12-path activation and clean target base",all(preflight,['len(exact_paths) == 12','changed == exact_paths','len(fresh_paths) == 10','old_manifest == comparison and old_manifest["base_commit"] is None']));
 check("full source and imported header boundaries unchanged",all(preflight,['t.APPLICATION_PUBLIC_TYPES[endpoint] + " := by"','source.count(header + " := by") == 1'])&&source("run_imported_audits.py")===a.baseline["run_imported_audits.py"].text);
 check("imported audits protect all511 products and ledger",all(source("run_imported_audits.py"),['len(products) == len(set(products)) == 511','after == before and ledger_after == ledger_before','"ALL_ELEVEN_FULL_IMPORTED_EXAMPLES_PASSED"','["lake", "env", "lean", str(local)]']));
 check("reviewed source actions contain no child runtime or provider activity",Object.values(a.actions).every(x=>x===0||x===false));
 const reproduced=Function(input.author_verifier.text+";return verifyNativeNine247;")()(a);
 check("author515 result reproduced byte exactly",reproduced.passed===515&&JSON.stringify(reproduced,null,2)+"\n"===input.author_result.text);
 return {schema:"p196-original247-successor-independent-result-v1",status:"PASS_SOURCE_ONLY_RUNTIME_PENDING_WITH_PATH_METADATA_ADDENDUM",passed:checks.length,failed:0,checks,
   full_inverse:{files:8,stages,positions,derived},
   source_scope:{fresh_modules:9,first_replays:9,full_endpoints:11,explicit_arguments:120,retained_modules:64,retained_products:448,final_products:511},
   actual247:{payloads:22818,total_files:22819,nested239_files:22643,missing_products:511,missing_other:missingOther,acceptance:false},
   current_paths:{independent:authorityPaths,required_count:authorityPaths.length,legacy_inventory_omissions:omissions,all_covered:true,optional_ancestor_count:22,patterns},
   author_reproduced:515,
   limitations:["Original247 archive and nested raw239 receipts remain unacquired by the reviewer.","The actual247 missing registry failure is observed; the nested path repair is a source-only transport correction.","Runtime and source compilation remain pending; no mathematical acceptance is claimed.","The original169-path author inventory omits the covered current lean/registry.json; the independent170-path inventory records it explicitly."],
   actions:{python:false,lean:false,provider:false,archive:false,ref:false,source_mutation:false}};
}
if(typeof module!=="undefined")module.exports={verify247};
