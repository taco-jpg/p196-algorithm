"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}



function verifyOriginal220DataPeer(input) {
  const checks=[], evidence={};
  const ok=(name,condition,details)=>checks.push({name,pass:!!condition,details:details===undefined?null:details});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), sorted=a=>[...a].sort();
  const F=input.files,textOf=k=>F[k].text;
  const fetch=textOf("downloader"),collect=textOf("collector"),workflow=textOf("workflow");
  const spec=JSON.parse(textOf("spec")),manifest=JSON.parse(textOf("manifest"));
  const has=(text,strings)=>strings.every(s=>text.includes(s));
  const lacks=(text,strings)=>strings.every(s=>!text.includes(s));
  const ordered=(text,strings)=>{let at=0;for(const s of strings){const n=text.indexOf(s,at);if(n<0)return false;at=n+s.length;}return true;};
  const line=(text,s)=>text.slice(0,text.indexOf(s)).split("\n").length;
  const getFunction=(text,name)=>{const m=new RegExp("^def "+name+"\\(","m").exec(text);if(!m)throw Error("Missing function "+name);const rest=text.slice(m.index);const end=rest.slice(1).search(/\n(?=def |class |if __name__)/);return end<0?rest:rest.slice(0,end+1);};
  const scoped=(text,start,end)=>{const a=text.indexOf(start);if(a<0)throw Error(start);const b=text.indexOf(end,a+start.length);if(b<0)throw Error(end);return text.slice(a,b);};
  const identities=Object.entries(F).map(([name,f])=>({name,git_blob:f.git_blob,actual_git_blob:git(f.text),bytes:utf8(f.text).length,sha256:sha256Text(f.text)}));
  ok("All complete input texts match their pinned Git blobs",identities.every(x=>x.git_blob===x.actual_git_blob),identities);
  const modules=literalAssignment(textOf("originalTargets"),"APPLICATION_MODULES"),blobs=literalAssignment(textOf("originalTargets"),"APPLICATION_BLOBS");
  ok("Original thirteen source bindings equal retained target constants",same(spec.source_blobs,blobs)&&modules.length===13&&same(sorted(Object.keys(blobs)),sorted(modules)),{target_constants:F.originalTargets.git_blob,count:modules.length});
  ok("Five selected and eight missing modules partition original thirteen",spec.selected_modules.length===5&&spec.missing_modules.length===8&&new Set([...spec.selected_modules,...spec.missing_modules]).size===13&&same(sorted([...spec.selected_modules,...spec.missing_modules]),sorted(modules)));
  function products(m){const p=m.replaceAll(".","/");return [".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(s=>"lean/.lake/build/lib/lean/"+p+s).concat([".c",".c.hash"].map(s=>"lean/.lake/build/ir/"+p+s));}
  const chosen=spec.selected_modules.flatMap(m=>spec.selected_product_paths[m]);
  ok("All thirty-five selected paths are the seven ordinary products for each selected module",chosen.length===35&&new Set(chosen).size===35&&spec.selected_modules.every(m=>same(sorted(products(m)),sorted(spec.selected_product_paths[m])))&&spec.selected_modules.every(m=>spec.selected_source_paths[m]==="lean/"+m.replaceAll(".","/")+".lean"));
  ok("Fifty-six missing product paths cover the other eight modules",same(sorted(spec.missing_modules.flatMap(products)),sorted(spec.missing_product_paths))&&spec.missing_product_paths.length===56&&spec.exact_missing.length===59&&spec.missing_product_paths.every(x=>spec.exact_missing.includes(x)));
  const expectedSources=["cdc48d052b4be0e6fb5536ba6f4be95ac78b4889","ea4012b96675e27403b6cdb61553cc9f2f7bcc42","feb16ddf6b8e450faddb664f55e033895ee58117","76ef6652cc6f6a71e9bd8000e73cde0c3d58c9a0","dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338"];
  ok("Selected source identities retain four original194 sets and original220 DoubleGrowth",same(spec.selected_modules.map(m=>spec.source_blobs[m]),expectedSources)&&Object.values(spec.selected_classification).filter(x=>x==="ORIGINAL194_COMPLETE_SET_RETAINED_IN220").length===4&&Object.values(spec.selected_classification).filter(x=>x==="NEW_COMPLETE_DOUBLE_GROWTH_CERTIFICATE_SET_IN220").length===1);
  const logRows=textOf("originalLog").split("\n").flatMap((s,i)=>{const n=s.indexOf("{");if(n<0)return [];try{return [{line:i+1,data:JSON.parse(s.slice(n))}];}catch{return [];}});
  const bindingRow=logRows.find(r=>r.data.copied_files===19494),pinsRow=logRows.find(r=>r.data.status==="ORIGINAL_RECEIPT_IDENTITIES"),selectedPins=pinsRow?.data.pins;
  ok("Saved original log supplies payload count, exact missing list and no custody errors",!!bindingRow&&same(bindingRow.data.missing,spec.exact_missing)&&same(bindingRow.data.custody_errors,[])&&spec.expected_bound_payloads===19494,{saved_log:F.originalLog.git_blob,line:bindingRow?.line});
  ok("All eight raw receipt pins equal saved original log",!!selectedPins&&same(selectedPins,spec.raw_receipt_pins)&&Object.keys(selectedPins).length===8,{line:pinsRow?.line});
  ok("Original source/run/job/attempt, binding and artifact metadata are fixed",spec.original.source_commit==="dfb0737b9de08046b7ede574e583a49145d4a5a5"&&spec.original.run_id===51911546745&&spec.original.job_id===160497765444&&spec.original.run_attempt===1&&spec.original.artifact.id===17898324247&&spec.original.artifact.bytes===1593955067&&spec.original.artifact.sha256==="8e64fa387d765da0d901e6e8daf843b9daf57f67431522d4c788bfbb90784e25"&&spec.binding_pin.computed_git_blob==="42c7c53c1d07562c129a2df6572bba5723fc3caf",spec.original);
  const rawPins=spec.export_members.map(n=>spec.raw_receipt_pins[n]);
  ok("Only report and progress raw bytes are exported in eighteen bounded chunks",rawPins.length===2&&same(rawPins.map(x=>x.bytes),[822818,3381])&&spec.export_chunk_bytes===49152&&rawPins.reduce((n,p)=>n+p.bytes,0)===826199&&rawPins.reduce((n,p)=>n+Math.ceil(p.bytes/spec.export_chunk_bytes),0)===18&&spec.expected_export_chunk_count===18&&spec.expected_export_total_bytes===826199,rawPins);
  ok("Resources and inactive base retain original limits",spec.base_commit===null&&manifest.base_commit===null&&same(spec.resources,manifest.resources)&&same(spec.resources,{download_wall_seconds:300,download_internal_seconds:290,collection_wall_seconds:300,memory_kib:8388608,job_minutes:20,max_expanded_bytes:17179869184,pre_download_free_bytes:8589934592}));
  const embedded=/expected=json\.loads\(r'''([\s\S]*?)'''\)/.exec(workflow);
  ok("Embedded workflow expected manifest equals all twenty selected NULL fields",!!embedded&&same(JSON.parse(embedded[1]),manifest)&&Object.keys(manifest).length===20);
  ok("Current helper/spec pins agree across manifest and source",manifest.helper_blobs["fetch_original220.py"]===F.downloader.git_blob&&manifest.helper_blobs["collect_original220.py"]===F.collector.git_blob&&manifest.specification_blob===F.spec.git_blob&&fetch.includes('SPEC_BLOB = "'+F.spec.git_blob+'"')&&collect.includes('FETCH_BLOB = "'+F.downloader.git_blob+'"'));
  const initialManifest=JSON.parse(textOf("initialManifest"));
  ok("Manifest repair changes only two helper pins",same({...initialManifest,helper_blobs:{...initialManifest.helper_blobs,"fetch_original220.py":F.downloader.git_blob,"collect_original220.py":F.collector.git_blob}},manifest));
  ok("Four baseline downloader functions and redirect class remain exact",["require","record","unique_object","canonical_name"].every(n=>getFunction(fetch,n)===getFunction(textOf("baselineDownloader"),n))&&scoped(fetch,"class NoRedirect","def main")===scoped(textOf("baselineDownloader"),"class NoRedirect","def main"));
  ok("Downloader pins spec before parsing and imports no proof/controller",ordered(fetch,['_SPEC_RAW =','if hashlib.sha1','SPEC = json.loads'])&&lacks(fetch,["import subprocess","import importlib","lake build","lean4checker","tools/verify.py","workflow_dispatch"]));
  ok("Acquisition uses isolated Linux storage, fresh destinations and unchanged deadline",has(fetch,['os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"','os.environ.get("RUNNER_OS") == "Linux"','shutil.disk_usage(tmp).free >= SPEC["resources"]["pre_download_free_bytes"]','all(not p.exists() and not p.is_symlink()','deadline = time.monotonic() + MAX_SECONDS','MAX_SECONDS = 290']));
  ok("Exact artifact metadata precedes the single authenticated ZIP request",ordered(fetch,['metadata["id"] == artifact["id"]','metadata_path.write_bytes(metadata_raw)','state["archive_acquisitions"] = 1','api + "/zip"'])&&has(fetch,['metadata["digest"] == "sha256:" + artifact["sha256"]','metadata["expired"] is False','metadata["workflow_run"]["id"] == ORIGINAL["run_id"]','metadata["workflow_run"]["head_sha"] == ORIGINAL["source_commit"]'])&&(fetch.match(/api \+ "\/zip"/g)||[]).length===1);
  ok("Signed HTTPS request does not forward API authorization",has(fetch,['signed.scheme == "https"','signed.username is None and signed.password is None','urllib.request.Request(location), timeout=remaining()'])&&!fetch.includes('Request(location, headers='));
  ok("Actual streamed ZIP hash and count precede stat fingerprint receipt",ordered(fetch,['digest.update(chunk)','require(byte_count == artifact["bytes"] and digest.hexdigest() == artifact["sha256"]','zip_stat = zip_path.stat()','state["archive"] =','state["status"] = "EXACT_ORIGINAL220_ZIP_VERIFIED"'])&&has(fetch,['"fingerprint": {"device": zip_stat.st_dev','"mtime_ns": zip_stat.st_mtime_ns','"ctime_ns": zip_stat.st_ctime_ns']));


  ok("ZIP path, duplicate, special-file, encryption and ancestor-collision checks remain",has(fetch,['info.filename == info.orig_filename','spelling not in all_names','stat.S_IFDIR if info.is_dir() else stat.S_IFREG','not (info.flag_bits & 1)','parent.as_posix() in entries','"Noncanonical ZIP member path: "'])&&fetch.includes('"\\0" not in name'));
  ok("Complete archive count, expanded bound and free-space checks remain",has(fetch,['len(entries) == EXPECTED_PAYLOADS + 1','total <= MAX_EXPANDED_BYTES','shutil.disk_usage(tmp).free >= total + 512 * 1024 ** 2']));
  ok("Binding identity and source/run/attempt/missing predicates remain exact",has(fetch,['record(binding_raw) == BINDING_PIN','set(entries) == set(files) | {"artifact-bindings.json"}','binding["source_commit"] == ORIGINAL["source_commit"]','str(binding["run_attempt"]) == str(ORIGINAL["run_attempt"])','binding.get("custody_errors") == []','binding.get("missing") == EXPECTED_MISSING']));
  ok("Every bound member is streamed and checked before download success",ordered(fetch,['for name, identity in sorted(files.items()):','digest.hexdigest() == identity["sha256"]','actual == set(entries)','"EXACT_ORIGINAL220_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"'])&&has(fetch,['destination.open("xb")','archive.open(entries[name])','count <= identity["bytes"]']));
  ok("Collector imports only pinned current downloader and makes no network/native calls",ordered(collect,['record(fetch_path.read_bytes())["computed_git_blob"] == FETCH_BLOB','module_spec.loader.exec_module(authority)','spec = authority.SPEC'])&&lacks(collect,["import subprocess","urllib.","lake build","lean4checker","tools/verify.py"]));
  ok("Collector uses exact isolated paths and fresh output directory",has(collect,['tmp / (RUNTIME + "-original220-donor")','tmp / (RUNTIME + "-original220.zip")','tmp / (RUNTIME + "-evidence")','not out.exists() and not out.is_symlink()','deadline = time.monotonic() + MAX_SECONDS']));
  ok("Member verification checks file identity across every stream read",has(collect,['initial.st_dev, initial.st_ino, initial.st_mtime_ns, initial.st_ctime_ns','final.st_dev, final.st_ino, final.st_mtime_ns, final.st_ctime_ns','size == initial.st_size == final.st_size','sha.update(chunk)','git.update(chunk)']));
  ok("Repaired fallback binds actual acquisition receipt and full pre-link stat identity",has(collect,['download["source_commit"] == os.environ["GITHUB_SHA"]','download["archive_acquisitions"] == 1','set(archive) == {"path", "bytes", "sha256", "fingerprint"}','actual == archive["fingerprint"]','archive["bytes"] == original["artifact"]["bytes"]','archive["sha256"] == original["artifact"]["sha256"]']));
  const fallback=scoped(collect,"    def retain_verified_zip","    def retain_verified_original");
  ok("ZIP hardlink is SAME object; post-link comparison permits expected ctime change",has(fallback,['os.link(zip_path, destination)','os.path.samefile(zip_path, destination)','(initial.st_dev, initial.st_ino, initial.st_mode, initial.st_size, initial.st_mtime_ns)','(final.st_dev, final.st_ino, final.st_mode, final.st_size, final.st_mtime_ns)'])&&!fallback.includes("final.st_ctime_ns"));
  ok("Fallback and explicit incomplete checkpoint precede full-member validation",ordered(collect,['        retain_verified_zip(download)','        require(download["status"] == "EXACT_ORIGINAL220_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"','        require(inventory(directory, remaining)','        for name, expected in sorted(files.items()):'])&&has(fallback,['"EXACT_ZIP_RETAINED_FULL_DATA_CHECKS_PENDING"','"INCOMPLETE_DATA_ONLY_ZIP_FALLBACK"','"original_tree_link_complete": False','"mathematical_acceptance_claim": False']));
  ok("Fallback is independent of expired work deadline and does not reread the large ZIP",!fallback.includes("remaining(")&&!fallback.includes("file_record(")&&fallback.includes('if zip_retained:')&&fallback.includes('os.path.samefile(zip_path, destination)'));
  const retain=scoped(collect,"    def retain_verified_original","    try:");
  ok("ZIP retirement follows successful linking of all verified originals",ordered(retain,['for name, identity in sorted(verified_files.items()):','link_original=True)','original_linked = True','(out / "transport/original220.zip").unlink()'])&&retain.includes('require(original_verified'));
  ok("Failure fallback depends on complete linking and does not restart an expired full-tree pass",has(collect,['if not original_linked:\n            try:\n                retain_verified_zip(download)','state["complete_original_tree_retained"] = original_linked'])&&!collect.includes("if original_verified and not original_linked")&&!collect.includes("if not original_verified and zip_path"));
  const cleanup=scoped(collect,"        else:\n            require(not link_original and identity is None","        authority.canonical_name(name)");
  ok("Deadline-independent cleanup is restricted to two MiB of current small records",has(cleanup,['not link_original and identity is None','cleanup_bytes += source.stat().st_size','cleanup_bytes <= 2 * 1024 * 1024','guard = lambda: None'])&&(collect.match(/check_deadline=False/g)||[]).length===3);
  ok("Cleanup still checks source and copied-byte identities",has(collect,['identity = file_record(source, guard)','require(file_record(destination, guard) == identity','shutil.copyfile(source, destination)']));
  ok("Complete extracted inventory and all19494 bound members are reverified",ordered(collect,['binding.get("custody_errors") == []','inventory(directory, remaining) == set(files) | {"artifact-bindings.json"}','for name, expected in sorted(files.items()):','actual["sha256"]} == expected','original_verified = True']));
  ok("All raw receipts, thirteen sources and authority files match actual member identities",has(collect,['for name, expected in spec["raw_receipt_pins"].items():','verified_files[name] == expected','for module, source_pin in spec["source_blobs"].items():','verified_files[name]["computed_git_blob"] == source_pin','for row in spec["saved_source_authorities"].values():']));
  ok("Five metadata records require all35 products and retain no acceptance/key claim",has(collect,['len(product_paths) == 7 and len(set(product_paths)) == 7','name in verified_files and name not in spec["exact_missing"]','len(selected) == 5 and sum(len(row["products"]) for row in selected) == 35','"pending_keys_created": 0','"official_replay_or_mathematical_acceptance_claim": False']));
  ok("All56 missing products must be absent from actual verified members",has(collect,['len(spec["missing_product_paths"]) == 56','name in binding["missing"] and name not in verified_files']));
  ok("Raw exports check whole identities, bounded bytes and lossless base64",has(collect,['record(raw) == pin and len(raw) <= 1024 * 1024','base64.b64decode(encoded, validate=True) == chunk','chunk_pin = record(chunk)','transport_pin = write(name_out, encoded)','"offset": offset','len(line.encode("utf-8")) <= 70000']));
  ok("Both raw members and exact826199 bytes /18 chunks must complete",has(collect,['len(export_files) == 2','chunk_count == spec["expected_export_chunk_count"] == 18','total_bytes == spec["expected_export_total_bytes"] == 826199']));
  ok("Original JSON raw export is not parsed/reserialized or interpreted as compiler progress",lacks(scoped(collect,'        export_files, chunk_count, total_bytes','        retain_verified_original()'),["json.loads(raw","raw.decode("])&&has(collect,['"json_reserialization": False','"report_fields_assumed": []','"compiler_error_or_active_module_inference": False']));
  ok("Complete original carrier is retained once; original_view requires complete links",has(collect,['"original/original220/" + name','"original_view": "original/original220/" if original_linked else None','"mathematical_acceptance_claim": False'])&&!collect.includes('copy(zip_path, "transport/original220.zip"'));
  ok("Final artifact retains bounded current receipts, source controls, workflow and instructions",has(collect,['"run/original220-download.json"','"run/original220-artifact-metadata.json"','"run/original220-download.log"','"original220-data-spec.json", "candidate-inputs.json", "workflow.yml"','for name in ("AGENTS.md", WORKFLOW):','"original220-data-receipt.json"','out / "artifact-bindings.json"']));
  ok("Failures and custody errors cannot return success or mathematical acceptance",has(collect,['if custody_errors or missing:\n            state["status"] = "FAILED_CLOSED_DATA_ONLY"','require(state["status"] == "ORIGINAL220_DATA_ONLY_VERIFIED_EXPORTED_AND_RETAINED"','"ledger_writes": 0, "accepted_keys_created": 0','"lean_invocations": 0, "kernel_replays": 0, "source_axiom_audits": 0']));


  ok("Workflow binds owned branch and immediate clean parent with only two activation paths",has(workflow,["branches: [research/serotine90-zero-gap-predecessor-20261224]","git('rev-parse','HEAD^')==base","set(git('diff','--name-only',base,'HEAD').splitlines())=={current_input,workflow}","base+':'+workflow","expected['base_commit']=None","assert baseline==expected"]));
  ok("Five inert packet files are staged unchanged before activation",has(workflow,["fixed=['fetch_original220.py','collect_original220.py','original220-data-spec.json','workflow.yml']","base+':'+relative],cwd=root)==(packet/name).read_bytes()","(root/workflow).read_bytes()==(packet/'workflow.yml').read_bytes()"])&&manifest.base_commit===null);
  ok("Source hashes and AST preflight precede acquisition; old proof files are unchanged",ordered(workflow,["ast.parse(raw.decode('utf-8'),filename=name)","Require isolated storage before any original acquisition","Acquire and authenticate exactly one original220 archive"])&&has(workflow,["'lean','tools','AGENTS.md','.github/workflows/verify.yml'"]));
  ok("One downloader and one always-run collector retain300-second/8GiB caps", (workflow.match(/timeout 300 python3 -B/g)||[]).length===2&&(workflow.match(/ulimit -v 8388608/g)||[]).length===2&&(workflow.match(/ulimit -t 300/g)||[]).length===2&&(workflow.match(/\/fetch_original220\.py /g)||[]).length===1&&has(workflow,["timeout-minutes: 20","if: always()","include-hidden-files: true","if-no-files-found: error"]));
  ok("Workflow uses read-only DATA permissions without proof/ref commands",has(workflow,["contents: read","actions: read","cancel-in-progress: false"])&&lacks(workflow,["contents: write","git push","lake build","lean4checker","workflow_dispatch","elan"]));
  ok("Nested original213/194 are preserved as members without separate acquisition",!fetch.includes('actions/artifacts/178')&&!workflow.includes("fetch_original213.py")&&!workflow.includes("fetch_original194.py")&&spec.retention.nested_original213_and194==="PRESERVE_AS_EXISTING_MEMBERS_ONLY_NO_SEPARATE_ACQUISITION");
  function pos(t,s){const a=[];for(let n=t.indexOf(s);n>=0;n=t.indexOf(s,n+s.length))a.push(n);return a;}
  function replace(t,positions,from,to){for(let k=positions.length-1;k>=0;k--){const n=positions[k];if(t.slice(n,n+from.length)!==from)throw Error("Literal position mismatch");t=t.slice(0,n)+to+t.slice(n+from.length);}return t;}
  const inverse=JSON.parse(textOf("custodyRepairInverse"));const totals={files:0,stages:0,positions:0},inverseRows=[];
  for(const f of inverse.files){let s=f.baseline;const rs=[];if(git(s)!==f.before_git_blob)throw Error("Before identity");for(const h of f.stages){const ps=pos(s,h.old);if(git(s)!==h.before_git_blob||!same(ps,h.positions)||ps.length!==h.occurrences)throw Error("Stage precondition");const next=replace(s,ps,h.old,h.new);if(git(next)!==h.after_git_blob)throw Error("After identity");const reversePositions=ps.map((v,i)=>v+i*(h.new.length-h.old.length));if(replace(next,reversePositions,h.new,h.old)!==s)throw Error("Local inverse");rs.push({h,reversePositions});s=next;totals.stages++;totals.positions+=ps.length;}const key={"fetch_original220.py":"downloader","collect_original220.py":"collector","candidate-inputs.json":"manifest","workflow.yml":"workflow"}[f.name];if(s!==f.selected||s!==textOf(key)||git(s)!==f.after_git_blob)throw Error("Whole selected");for(const r of rs.reverse())s=replace(s,r.reversePositions,r.h.new,r.h.old);if(s!==f.baseline)throw Error("Whole inverse");totals.files++;inverseRows.push({name:f.name,before:f.before_git_blob,after:f.after_git_blob,stages:f.stages.length,whole_forward:true,whole_inverse:true});}
  ok("All18 custody repair stages and four complete forward/inverses are exact",totals.files===4&&totals.stages===18&&totals.positions===18,inverseRows);

  const full=JSON.parse(textOf("fullInverse")),fullTotals={files:0,stages:0,positions:0},fullRows=[];
  const keyMap={"fetch_original220.py":"downloader","collect_original220.py":"collector","original220-data-spec.json":"spec","candidate-inputs.json":"manifest","workflow.yml":"workflow"};
  for(const f of full.files){let s=f.baseline;const rs=[];
    if(git(s)!==f.before_git_blob||utf8(s).length!==f.before_utf8_bytes)throw Error("Full baseline");
    for(const h of f.stages){const ps=h.old===""?(s===""?[0]:[]):pos(s,h.old);
      if(git(s)!==h.before_git_blob||!same(ps,h.positions)||ps.length!==h.occurrences)throw Error("Full stage precondition");
      const next=replace(s,ps,h.old,h.new),rev=ps.map((v,i)=>v+i*(h.new.length-h.old.length));
      if(git(next)!==h.after_git_blob||replace(next,rev,h.new,h.old)!==s)throw Error("Full local inverse");
      rs.push({h,rev});s=next;fullTotals.stages++;fullTotals.positions+=ps.length;
    }
    if(s!==f.selected||s!==textOf(keyMap[f.name])||git(s)!==f.after_git_blob||utf8(s).length!==f.after_utf8_bytes)throw Error("Full selected");
    for(const {h,rev}of rs.reverse())s=replace(s,rev,h.new,h.old);
    if(s!==f.baseline)throw Error("Full inverse");
    fullTotals.files++;fullRows.push({name:f.name,before:f.before_git_blob,after:f.after_git_blob,stages:f.stages.length,positions:f.stages.reduce((a,h)=>a+h.occurrences,0),whole_forward:true,whole_inverse:true});
  }
  ok("All five complete derivations and full32-stage43-position inverses are exact",fullTotals.files===5&&fullTotals.stages===32&&fullTotals.positions===43,fullRows);
  evidence.complete_inverse=fullTotals;

  evidence.lines={early_zip_before_members:line(collect,'        retain_verified_zip(download)'),full_member_pass:line(collect,'        for name, expected in sorted(files.items()):'),complete_link:line(collect,'        original_linked = True'),fallback_unlink:line(collect,'            (out / "transport/original220.zip").unlink()'),failure_complete_link_condition:line(collect,'        if not original_linked:'),cleanup_byte_bound:line(collect,'            require(cleanup_bytes <= 2 * 1024 * 1024')};
  evidence.inverse_totals=totals;evidence.saved_log_lines={inventory:bindingRow?.line,raw_pins:pinsRow?.line};
  evidence.execution={python:false,lean:false,controller:false,provider:false,archive:false,ref_mutation:false,original_report_body:false,original_product_bytes:false};
  return {schema:"p196-original220-data-independent-mechanical-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),results:checks,evidence};
}
