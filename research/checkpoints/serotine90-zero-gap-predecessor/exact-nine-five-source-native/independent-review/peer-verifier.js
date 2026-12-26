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


function reviewOriginal267InputLayer(input) {
 const checks=[], same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,ok,detail){if(!ok)throw Error(name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
 const identity=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
 function pin(s,p){const x=identity(s);return x.computed_git_blob===(p.git_blob||p.computed_git_blob)&&(p.bytes===undefined||p.bytes===x.bytes)&&(p.sha256===undefined||p.sha256===x.sha256);}
 function fn(s,n){const m=new RegExp("^def "+n+"\\(","m").exec(s);if(!m)throw Error("function absent "+n);const rest=/^(?:def |if __name__)/gm;rest.lastIndex=m.index+1;const end=rest.exec(s);return s.slice(m.index,end?end.index:s.length);}
 function calls(s,owner){return [...new Set([...s.matchAll(new RegExp("\\b"+owner+"\\.([A-Za-z_]\\w*)\\(","g"))].map(m=>m[1]))];}
 function dict(s,name){
  const m=new RegExp("^\\s*"+name+" = \\{","m").exec(s);if(!m)throw Error("dict "+name);
  const start=m.index+m[0].indexOf(name),open=s.indexOf("{",start);let q=null,esc=false,depth=0;
  for(let i=open;i<s.length;i++){const ch=s[i];if(q){if(esc)esc=false;else if(ch==="\\")esc=true;else if(ch===q)q=null;continue;}if(ch==="'"||ch==='"'){q=ch;continue;}if(ch==="{")depth++;if(ch==="}"&&--depth===0)return s.slice(start,i+1);}throw Error("dict close");
 }
 const constantsMarker="json.loads(r'''",rawConstants=input.current.constants.body;
 const t=JSON.parse(rawConstants.slice(rawConstants.indexOf(constantsMarker)+constantsMarker.length,rawConstants.indexOf("''')",rawConstants.indexOf(constantsMarker))));
 const spec=JSON.parse(input.current.spec.body),reader=input.current.reader.body,c=input.current.primitives.body,registry=JSON.parse(input.current.registry.body);
 const old=input.historical.files,oldCore=old["restore_inputs.py"],oldReader=old["original257_authority.py"];
 const oldMarker="json.loads(r'''",rawOld=old["target_constants.py"],ot=JSON.parse(rawOld.slice(rawOld.indexOf(oldMarker)+oldMarker.length,rawOld.indexOf("''')",rawOld.indexOf(oldMarker))));
 check("bounded input-layer source review only",input.schema==="p196-exact-nine-original267-input-layer-peer-input-v1"&&input.observation.current_raw_receipts_read===false&&input.observation.product_bytes_read===false);
 for(const [name,row]of Object.entries(input.current))check("frozen "+name,pin(row.body,row));
 check("selected authority exact4cd",gitBlob(reader)==="4cd0c624a476143bdeb0608ac6b2f59941985d57");
 check("eighteen complete authority functions",[...reader.matchAll(/^def /gm)].length===18);
 check("pinned historical CORE and reader",gitBlob(oldCore)==="7f6997abfc4f4c692673186344b66712c87b5072"&&gitBlob(oldReader)==="388f4fc17b15e0dd8d6a5cbf604e4f13a386039d");
 for(const [path,expected]of Object.entries(spec.historical.helper_pins)){
  const local=path.slice(spec.historical.packet.length+1);
  check("historical helper exact "+local,typeof old[local]==="string"&&gitBlob(old[local])===expected);
 }
 check("all historical helper paths remain under explicit old packet",Object.keys(spec.historical.helper_pins).every(x=>x.startsWith(spec.historical.packet+"/")));
 check("only unchanged historical read code is imported",reader.includes('h = _load_exact(_ROOT, SPEC["historical"]["packet"] + "/restore_inputs.py",')&&reader.includes('SPEC["historical"]["core_git_blob"], "exact_nine_frozen_original267_core"'));
 check("actual267 context comes from accepted204",gitBlob(input.original267_peer_review)==="92e797c3c6091cf1785b5e30534518a2447e6439"&&JSON.parse(input.original267_peer_review).independent_checks===204);
 const parent=JSON.parse(input.original267_peer_review).original;
 check("actual source/base/run/job are retained",spec.parent.source_commit==="33095983e81afc144fb31f8e02edbfb55d9c4154"&&spec.parent.base_commit==="0ae5394ebd99878477ce01c37553e74c34880e78"&&spec.parent.run_id===51973228699&&spec.parent.job_id===160692674355&&spec.parent.run_attempt===1);
 check("only reserved original267 carrier is selected",spec.parent.artifact.id===17922041228&&spec.parent.artifact.bytes===2319119255&&spec.parent.artifact.sha256==="b223f26d4f8bd881f06de58dc951aa29db336739b45a9849c6cc6505467fb9ad");
 check("current raw binding is exact160417",same(spec.parent.binding,{bytes:160417,computed_git_blob:"ce08ed0676191a9ded5baaf32201210c7e2598fa",sha256:"78dd50fb74e7b9db078956d2e7c45301e1f76284f48e8b95809a16e34bba8170"}));
 const observed=JSON.parse(input.original267_peer_review).actual_raw_receipt_pointers;
 for(const [k,suffix]of [["acceptance","acceptance"],["intake","intake"],["after","after"],["canonical_report","verification"],["full_imported_audits","full-imported-audits"]]){
  const p=spec.historical.raw_known_records[ot.APPLICATION_RUNTIME+"-"+suffix+".json"];
  check("exact observed raw pointer "+k,["bytes","computed_git_blob","sha256"].every(x=>p[x]===observed[k][x]));
 }
 check("current267 genuine ledger is retained",same(spec.historical.current_ledger,t.ORIGINAL267_LEDGER)&&t.ORIGINAL267_LEDGER.bytes===11217&&t.ORIGINAL267_LEDGER.computed_git_blob==="be5210a179040ecfaf90095d291ab8bba233b685");
 check("historical257 and239 ledgers remain distinct",t.ORIGINAL257_LEDGER.bytes===10474&&t.ORIGINAL257_LEDGER.computed_git_blob==="cc449b5bd54d248bc7df4c6f8381be1e27768321"&&t.ORIGINAL239_LEDGER.bytes===10148);
 check("future source/base/run fields remain NULL",Object.entries(spec.future_runtime).every(([k,v])=>k==="ready"?v===false:v===null));
 check("532 ZIP entries and531 payloads",spec.parent.payload_files===531&&spec.parent.zip_files===532&&spec.parent.expected_missing.length===0);
 check("resource and bounded member policy unchanged",spec.limits.chunk_bytes===1048576&&spec.limits.individual_small_member_bytes===33554432&&["download_wall_seconds","restore_wall_seconds","after_wall_seconds","collector_wall_seconds"].every(x=>spec.limits[x]===300));
 const archive=fn(reader,"archive_identity"),inspect=fn(reader,"inspect_carrier"),binding=fn(reader,"validate_binding");
 check("archive byte identity is streamed under exact pin",archive.includes('before.st_size == pin["bytes"]')&&archive.includes('sha.hexdigest() == pin["sha256"]')&&archive.includes("os.O_RDONLY | os.O_NOFOLLOW")&&archive.includes("c._stable(path.lstat()) == c._stable(before)"));
 check("all names sizes and raw records are authenticated",inspect.includes('members = a.zip_members(z, 532, remaining)')&&inspect.includes('set(members) == set(binding["files"]) | {"artifact-bindings.json"}')&&inspect.includes('members[name].file_size == pin["bytes"]')&&inspect.includes('a.read_small_member(z, members, name, pin, remaining)'));
 check("all-member binding has measured no omissions or custody errors",binding.includes('b["missing"] == b["custody_errors"] == []')&&binding.includes('b["copied_files"] == len(files) == 531')&&binding.includes('b["unverified_diagnostic_files"] == {}'));
 check("one exact complete263 member is retained",inspect.includes('nested_name = "original/original263.zip"')&&inspect.includes('nested_path = a.current_carrier_paths()["zip_name"]')&&binding.includes('files["original/original263.zip"] == SPEC["historical"]["retained_original263_record"]'));
 check("fresh inspection rehashes both nested ZIP and actual outer member",inspect.includes('a.current_archive_identity(nested_path, remaining)')&&inspect.includes('with z.open(members[nested_name]) as raw_stream:')&&inspect.includes('"computed_git_blob": git.hexdigest()} == nested'));
 check("owned view forbids symlinks extras and omissions",inspect.includes('require(not item.is_symlink()')&&inspect.includes('actual == wanted and len(actual) == 531')&&fn(reader,"runtime_paths").includes('all(path.parent == tmp for path in result.values())'));
 check("recorded acquisition is historical267 input rather than a new263 call",binding.includes('b["current_parent_acquisitions"] == 1')&&binding.includes('b["old_original_provider_acquisitions"] == b["separate_capsule_acquisitions"] == 0'));
 check("no network or native invocation in reader",!/\b(?:urllib|requests|subprocess|curl|Popen)\b/.test(reader)&&!/\b(?:h|a)\.(?:prepare_restore_admit|finish_after_and_check|install_exact|main)\(/.test(reader));
 for(const owner of ["h","a","c"]){
  const body=owner==="h"?oldCore:owner==="a"?oldReader:c;
  const available=new Set([...body.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]));
  check("concrete direct "+owner+" call interface",calls(reader,owner).every(n=>available.has(n)));
 }

 const compiler=fn(reader,"historical_compiler_records"),acquisition=fn(reader,"historical_acquisition"),intake=fn(reader,"historical_intake"),canonical=fn(reader,"historical_canonical"),full=fn(reader,"historical_full_imported"),construct=fn(reader,"reconstruct_original_receipts");
 check("all three historical strict compiler phases are required",compiler.includes('("before-acquisition", "before-installation", "after-native")')&&compiler.includes('row["timeout_seconds"] == 30 and row["returncode"] == 0')&&compiler.includes('stdout.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION'));
 check("historical raw compiler streams are joined to each receipt",compiler.includes('row["stdout"] == {"path": stem + ".stdout", "record": c.record(stdout)}')&&compiler.includes('row["stderr"] == {"path": stem + ".stderr", "record": c.record(stderr)}'));
 check("actual original workspace is checked rather than current extraction path",compiler.includes('row["cwd"] == SPEC["historical"]["original_checkout"] + "/lean"')&&spec.historical.original_checkout==="/home/runner/work/p196-algorithm/p196-algorithm"&&spec.historical.original_runner_temp==="/home/runner/work/_temp");
 check("historical original263 acquisition1 and older0 are explicit",acquisition.includes('download["archive_endpoint_request_count"] == download["archive_transfer_count"]')&&acquisition.includes('== download["current_parent_acquisitions"] == 1')&&acquisition.includes('download["old_provider_acquisitions"] == download["fresh_provider_metadata_request_count"]'));
 check("historical acquisition requires actual selected-view equality",acquisition.includes('require(selection == expected_selection')&&acquisition.includes('download["selection"] == record(selection_raw)')&&acquisition.includes('download["compiler_before_acquisition"] == compiler'));
 check("historical intake retains28 rather than creating a70 epoch",intake.includes('intake["retained_modules"] == 4 and intake["retained_products"] == 28')&&intake.includes('len(install) == 29')&&intake.includes('len(intake["installed_dependency_fingerprints"]) == 28'));
 check("historical snapshots are validated against archived bytes",intake.includes('a.validate_historical_fingerprint(intake["installed_dependency_fingerprints"][name], value, name)')&&!intake.includes("installed_file_fingerprint("));
 check("original installation/source protections are reconstructed completely",intake.includes('parse_json(preparation_raw, "Complete current preparation") == expected_preparation')&&intake.includes('h.protect_sources(view) == intake["protected_sources"]'));
 check("old five full source/type/audit maps are exact",intake.includes('intake["full_public_types"] == APPLICATION_PUBLIC_TYPES')&&intake.includes('intake["full_result_types"] == APPLICATION_RESULT_TYPES')&&intake.includes('intake["explicit_argument_counts"] == APPLICATION_EXPLICIT_ARGUMENT_COUNTS'));
 check("canonical old267 run is a full passed FIRST5",canonical.includes('report["status"] == "passed"')&&canonical.includes('replay["module_count"] == replay["requested_replay_count"] == 5')&&canonical.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0')&&canonical.includes('replay["accepted_module_keys"] == keys'));
 check("old compiler source tree and kernel input identities are checked",canonical.includes('report["source_commit"] == SPEC["parent"]["source_commit"]')&&canonical.includes('report["verification_script_sha256"]')&&canonical.includes('report["source_tree_sha256"] == expected_tree'));
 check("genuine current ledger equals original257 plus five actual keys",canonical.includes('ledger == {**parent["ledger"], **keys}')&&canonical.includes('not set(parent["ledger"]) & set(APPLICATION_MODULES)')&&canonical.includes('FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger'));
 check("prior native2 and Clock keys cannot be lost",canonical.includes('ledger.get(module) == key for module, key in NATIVE2_RETAINED_KEYS.items()')&&canonical.includes('ledger.get(CLOCK) == CLOCK_KEY'));
 check("original267 source axioms retain all five endpoints",canonical.includes('set(report["endpoint_audits"]) == {APPLICATION_PROJECT}')&&canonical.includes('audit["requested"] == APPLICATION_AUDITS')&&canonical.includes('set(value) <= AXIOMS'));
 check("no old accepted build is admitted",canonical.includes('require(unexpected == []')&&canonical.includes('"ALL CHECKS PASSED" in text')&&canonical.includes('5 to re-check'));
 check("all63 old final product identities are checked",canonical.includes('set(final) == wanted and len(final) == 63')&&canonical.includes('a.validate_historical_fingerprint(pin, regular_bytes(view, name), name)'));
 check("full original audits preserve the63-product epoch",full.includes('before == after == canonical["final_fingerprints"] and len(after) == 63')&&full.includes('receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"])'));
 check("full imported original commands retain their absolute RUNNER_TEMP paths",full.includes('str(Path(SPEC["historical"]["original_runner_temp"]) /')&&full.includes('(APPLICATION_RUNTIME + "-full-imported-audits") / ("Audit" + str(ordinal) + ".lean"))]'));
 check("all five imported files full headers and cleanup are checked",full.includes('row["explicit_arguments"] == expected["explicit_arguments"]')&&full.includes('row["source_git_blob"] == expected["git_blob"]')&&full.includes('cleanup["parent_reaped"] is True and cleanup["group_absent"] is True'));
 const normalize=s=>s.split("\n").map(x=>x.trim()).join("\n").replaceAll('os.environ["GITHUB_SHA"]','SPEC["parent"]["source_commit"]');
 for(const name of ["after","result"]){
  const before=dict(fn(oldCore,"finish_after_and_check"),name),after=dict(construct,name);
  check("complete old "+name+" constructor correspondence",normalize(before)===normalize(after));
 }
 check("reconstructed receipts are compared to exact raw originals",construct.includes('"Original267 complete after receipt") == after')&&construct.includes('"Original267 complete acceptance") == result'));
 const sel=fn(reader,"read_five_two_members"),fg=fn(reader,"authenticate_five_two"),orig=fn(reader,"authenticate_original267"),live=fn(reader,"authenticate_inputs"),token=fn(reader,"require_live_authority");
 check("FiveTwoG exact nine members use nested239 mappings",sel.includes('len(names) == len(set(names)) == 9')&&sel.includes('outer["files"][SPEC["five_two"]["original239_prefix"] + name]')&&spec.five_two.original239_prefix==="original/original247/original/original239/");
 check("FiveTwoG selection checks entire local251 name and size inventory",sel.includes('a.zip_members(z, 22994, remaining)')&&sel.includes('set(members) == set(outer["files"]) | {"artifact-bindings.json"}')&&sel.includes('members[name].file_size == pin["bytes"]'));
 check("FiveTwoG exact raw sizes match selection contract",t.FIVE_TWO_PRODUCTS.reduce((x,p)=>x+p.bytes,0)===165282&&165282+t.FIVE_TWO_SOURCE.bytes+utf8(input.five_two_owner).length===175248&&sel.includes('== 175248'));
 check("FiveTwoG source and owner remain current byte-equal",fg.includes('raw == regular_bytes(root, n.FIVE_TWO_SOURCE["path"])')&&fg.includes('owner_raw == regular_bytes(root, n.FIVE_TWO_OWNER["path"])')&&gitBlob(input.five_two_owner)==="70433433d7f306f38dd5ef7f7725d09cbdb7dee2");
 const owner=JSON.parse(input.five_two_owner)[t.FIVE_TWO_OWNER.project];
 check("complete FiveTwoG owner still has seven roots",owner.modules.length===7&&owner.roots.length===7&&owner.modules.includes(t.FIVE_TWO)&&owner.endpoint_modules[t.FIVE_TWO+".growing_five_two_impossible"]===t.FIVE_TWO);
 check("FiveTwoG source imports only exact Foundation",fg.includes('== [n.FOUNDATION]')&&t.FIVE_TWO_SOURCE.git_blob==="25137efc804f29b5b1fdb1571764fd975dac8db3");
 check("FiveTwoG SAME object key is recomputed",fg.includes('n.TOOLCHAIN.encode("utf-8") + products[stem + ".olean"]')&&fg.includes('+ products[stem + ".trace"]'));
 check("FiveTwoG membership is required in both real ledgers",fg.includes('foundation["ledger"].get(n.FIVE_TWO) == key')&&fg.includes('parent["ledger"].get(n.FIVE_TWO) == key'));
 check("FiveTwoG is not relabeled as an original239 FIRST",fg.includes('n.FIVE_TWO not in replay["accepted_module_keys"]')&&fg.includes('"new_original239_first_claimed": False'));
 check("FiveTwoG actual old seven products retain their441 audit epoch",fg.includes('before[name] == after[name]')&&fg.includes('a.validate_historical_fingerprint(before[name], value, name)')&&fg.includes('full["ledger_before"] == full["ledger_after"] == record(foundation["ledger_raw"])'));
 check("same Foundation object bytes underlie FiveTwoG and original267",fg.includes('parent["products"][name] == foundation["products"][name]')&&fg.includes('foundation["key"] == n.FOUNDATION_KEY'));
 check("original267 manifest and nine source pins are exact",orig.includes('manifest == h.expected_manifest(SPEC["historical"]["core_git_blob"],')&&orig.includes('raw == regular_bytes(root, name)')&&orig.includes('canonical["keys"] == SPEC["historical"]["new_module_keys"]'));
 check("original267 all nine owners and SAME-object keys are joined",orig.includes('keys == SPEC["historical"]["accepted_module_keys"]')&&orig.includes('len(products) == 63')&&orig.includes('canonical["ledger"].get(module) == key'));
 check("full preserved current ledger hash gates original267 admission",orig.includes('record(canonical["ledger_raw"]) == n.ORIGINAL267_LEDGER'));
 check("live installation scope is63 plus7 with no overlap",live.includes('not set(parent["products"]) & set(growth["products"])')&&live.includes('len(products) == 70')&&live.includes('len(keys) == 10'));
 check("the real current267 ledger is returned without mutation",live.includes('"ledger_raw": parent["ledger_raw"], "ledger": parent["ledger"]')&&live.includes('not set(parent["ledger"]) & set(n.APPLICATION_MODULES)')&&!live.includes('ledger.update('));
 check("live token cannot be supplied by a serialized receipt",reader.includes('_LIVE_AUTHORITY = object()')&&token.includes('authority.get("_live_authority") is _LIVE_AUTHORITY')&&token.includes('record(authority["ledger_raw"]) == n.ORIGINAL267_LEDGER'));
 check("nested old inputs are local-only and attached",live.includes('old = a.authenticate_current_inputs(root, remaining)')&&orig.includes('old["outer263"]["archive"] == outer["transport"]["retained_original263_archive"]'));

 check("fresh5 full53 scope",t.APPLICATION_MODULES.length===5&&t.APPLICATION_AUDITS.length===5&&same(t.APPLICATION_AUDITS.map(e=>t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),[13,10,12,9,9]));
 check("ten accepted and fifteen final modules are disjoint",t.APPLICATION_ACCEPTED_MODULES.length===10&&new Set([...t.APPLICATION_ACCEPTED_MODULES,...t.APPLICATION_MODULES]).size===15);
 check("only eight retained modules enter compilation imports",t.APPLICATION_IMPORTED_MODULES.length===8&&t.APPLICATION_COMPILE_CLOSURE.length===13&&t.NATIVE2_RETAINED_MODULES.every(m=>!t.APPLICATION_COMPILE_CLOSURE.includes(m)));
 check("all retained63 and added7 keys are independently named",Object.keys(t.APPLICATION_ACCEPTED_KEYS).length===10&&same(t.ORIGINAL267_MODULES,[...ot.APPLICATION_ACCEPTED_MODULES,...ot.APPLICATION_MODULES])&&t.APPLICATION_ACCEPTED_KEYS[t.FIVE_TWO]===t.FIVE_TWO_KEY);
 check("all70 retained and35 fresh paths are exact",t.APPLICATION_RETAINED_PRODUCT_PATHS.length===70&&new Set(t.APPLICATION_RETAINED_PRODUCT_PATHS).size===70&&t.APPLICATION_FRESH_PRODUCT_PATHS.length===35&&new Set([...t.APPLICATION_RETAINED_PRODUCT_PATHS,...t.APPLICATION_FRESH_PRODUCT_PATHS]).size===105);
 const project=registry[t.APPLICATION_PROJECT];
 check("five canonical roots and public endpoint owner map",same(project.roots,t.APPLICATION_MODULES)&&same(project.modules,t.APPLICATION_MODULES)&&same(project.endpoints,t.APPLICATION_AUDITS)&&t.APPLICATION_AUDITS.every(e=>t.APPLICATION_ENDPOINTS[project.endpoint_modules[e]].includes(e)));
 check("only five source-audit declarations are selected",same(t.APPLICATION_MODULES.flatMap(m=>t.APPLICATION_SOURCE_AUDITS[m]),t.APPLICATION_AUDITS));
 check("every complete header/result map is nonempty",Object.keys(t.APPLICATION_PUBLIC_TYPES).length===5&&Object.keys(t.APPLICATION_RESULT_TYPES).length===5&&t.APPLICATION_AUDITS.every(e=>typeof t.APPLICATION_RESULT_TYPES[e]==="string"&&t.APPLICATION_RESULT_TYPES[e].length>0));
 check("R134 term-style delimiter is preserved",same(t.APPLICATION_AUDITS.map(e=>t.APPLICATION_AUDIT_DELIMITERS[e]),[" := by"," := by"," :="," := by"," := by"]));
 const graph=new Map(t.APPLICATION_SOURCE_GRAPH.map(r=>[r.module,r]));
 check("all fifteen source graph records are complete",graph.size===15&&Object.keys(input.sources).length===15);
 for(const row of t.APPLICATION_SOURCE_GRAPH){
  const src=input.sources[row.module];
  check("source/import identity "+row.module,pin(src,row)&&same([...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),row.imports));
 }
 function explicitArgs(header){
  let depth=0,end=-1;
  for(let i=0;i<header.length;i++){if("([{".includes(header[i]))depth++;else if(")]}".includes(header[i]))depth--;else if(header[i]===":"&&depth===0){end=i;break;}}
  if(end<0)throw Error("header result");return [...header.slice(0,end).matchAll(/\(([A-Za-z0-9_\s]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
 }
 for(let i=0;i<t.APPLICATION_MODULES.length;i++){
  const m=t.APPLICATION_MODULES[i],endpoint=t.APPLICATION_AUDITS[i],header=t.APPLICATION_PUBLIC_TYPES[endpoint],r=t.APPLICATION_IMPORTED_AUDIT_INPUTS[i],audit=input.audits[r.path],source=input.sources[m];
  check("full source header "+m,source.split(header+" := by").length===2&&header===header.trimEnd()&&explicitArgs(header).length===t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint]);
  const example=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
  check("full imported audit "+m,pin(audit,r)&&r.full_example_headers[0]===example&&audit.split(example+r.proof_delimiters[0]).length===2);
  check("complete target import predecessor order "+m,graph.get(m).imports.every(dep=>t.APPLICATION_COMPILE_CLOSURE.indexOf(dep)>=0&&t.APPLICATION_COMPILE_CLOSURE.indexOf(dep)<t.APPLICATION_COMPILE_CLOSURE.indexOf(m)));
 }
 check("primitive path reader rejects redirection and races",c.includes('not stat.S_ISLNK(st.st_mode)')&&c.includes('os.O_RDONLY | os.O_NOFOLLOW')&&c.includes('_stable(path.lstat()) == _stable(before)'));
 check("primitive JSON rejects duplicate and nonfinite values",c.includes('require(key not in result')&&c.includes('parse_constant=bad_constant'));
 check("source-only input contract cannot act as runtime authority",c.includes('"runtime_authority": None, "ready": False')&&c.includes('raise RuntimeError("Read-only contract library;'));
 check("all five owner pins remain explicit",t.APPLICATION_OWNER_PINS.length===5&&t.APPLICATION_OWNER_PINS.some(r=>r.git_blob==="70433433d7f306f38dd5ef7f7725d09cbdb7dee2")&&t.APPLICATION_OWNER_PINS.some(r=>r.git_blob==="f3084b243543120b45b4df92bf8bffa17a2ccbee"));
 return {
  schema:"p196-exact-nine-original267-input-layer-peer-result-v1",
  status:"PASS_BOUNDED_INPUT_LAYER_SOURCE_ONLY",
  independent_checks:checks.length,checks,
  selected:{reader:gitBlob(reader),spec:gitBlob(input.current.spec.body),primitives:gitBlob(c),constants:gitBlob(rawConstants),registry:gitBlob(input.current.registry.body)},
  scope:{historical_functions:18,original267_modules:9,original267_products:63,additional_five_two_products:7,retained_modules:10,retained_products:70,new_modules:5,new_full_endpoints:5,new_explicit_arguments:53,final_products:105,compile_imports:8,custody_only_modules:2},
  boundaries:{current267_raw_receipts_read:false,product_bytes_read:false,whole_host_review_complete:false,current_carrier_acquired:false,new_native_execution:false},
  conclusion:"No concrete blocker identified in the complete frozen input-layer bodies. Full host, workflow, inverse and runtime admission remain outside this bounded verdict.",
  operations:{provider_or_archive_acquisitions:0,python_or_lean_execution:0,source_changes:0,ref_writes:0}
 };
}

function exactNinePeerSplit(text, separator) {
 const out=[];let start=0,q=null,escape=false,depth=0;
 for(let i=0;i<text.length;i++){
  const x=text[i];
  if(q){if(escape)escape=false;else if(x==="\\")escape=true;else if(x===q)q=null;continue;}
  if(x==="'"||x==='"'){q=x;continue;}
  if("([{".includes(x))depth++;
  else if(")]}".includes(x))depth--;
  else if(x===separator&&depth===0){out.push(text.slice(start,i).trim());start=i+1;}
 }
 out.push(text.slice(start).trim());return out.filter(Boolean);
}
function exactNinePeerBlock(source,start){
 const open=source.indexOf("{",start);let depth=0,q=null,escape=false;
 for(let i=open;i<source.length;i++){
  const x=source[i];
  if(q){if(escape)escape=false;else if(x==="\\")escape=true;else if(x===q)q=null;continue;}
  if(x==="'"||x==='"'){q=x;continue;}
  if(x==="{")depth++;else if(x==="}"&&--depth===0)return source.slice(open,i+1);
 }
 throw Error("Unclosed literal dictionary");
}
function exactNineManifestProjection(source,constants,spec,oldSpec){
 const helpers=JSON.parse(exactNinePeerBlock(source,source.indexOf("HELPER_BLOBS =")));
 const ctx={...constants,restorer_blob:gitBlob(source),base_commit:null,HELPER_BLOBS:helpers,SPEC:spec,CARRIER:spec};
 function val(s){
  s=s.trim();
  const parts=exactNinePeerSplit(s,"+");
  if(parts.length>1)return parts.map(val).reduce((a,b)=>a+b);
  const c=/^(?:copy\.deepcopy|list)\((.*)\)$/.exec(s);
  if(c)return JSON.parse(JSON.stringify(val(c[1])));
  if(s==="None")return null;if(s==="False")return false;if(s==="True")return true;
  if(/^\d+$/.test(s))return Number(s);
  if(s.startsWith('"'))return JSON.parse(s);
  if(s.startsWith("{")){
   const out={};
   for(const row of exactNinePeerSplit(s.slice(1,-1),",")){
    const pair=exactNinePeerSplit(row,":");if(pair.length!==2)throw Error("field expression "+row);
    const key=JSON.parse(pair[0]);if(key in out)throw Error("duplicate projected key");out[key]=val(pair[1]);
   }
   return out;
  }
  if(s==='a.a.SPEC["compiler_observation"]')return oldSpec.compiler_observation;
  const path=/^([A-Za-z_]\w*)((?:\["[^"]+"\])*)$/.exec(s);
  if(path){if(!(path[1]in ctx))throw Error("Unbound manifest expression "+s);let x=ctx[path[1]];for(const m of path[2].matchAll(/\["([^"]+)"\]/g)){if(!(m[1]in x))throw Error("Unbound manifest path "+s);x=x[m[1]];}return x;}
  throw Error("Unimplemented fixed manifest expression "+s);
 }
 const i=source.indexOf("def expected_manifest("),r=source.indexOf("    return {",i);
 return val(exactNinePeerBlock(source,r));
}
function reviewExactNineHost(input) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
 const same=(a,b)=>eq(canon(a),canon(b));
 function check(name,ok,detail){if(!ok)throw Error(name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
 const identities=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
 function fn(s,name){const m=new RegExp("^def "+name+"\\(","m").exec(s);if(!m)throw Error("Missing function "+name);const tail=s.slice(m.index).split("\n");let end=tail.length;for(let i=1;i<tail.length;i++){if(tail[i].trim()&&!/^\s/.test(tail[i])){end=i;break;}}return tail.slice(0,end).join("\n").trimEnd();}
 const layer=reviewOriginal267InputLayer(input.layer);
 check("complete frozen input-layer147 reproduced",layer.independent_checks===147&&same(layer,input.layer_result));
 const b=input.files,core=b["restore_inputs.py"],pre=b["preflight.py"],imp=b["run_imported_audits.py"],fetch=b["fetch_original267.py"],coll=b["collect_evidence.py"],wf=b["workflow.yml"],reader=b["original267_authority.py"];
 const t=JSON.parse(b["target_constants.py"].split("json.loads(r'''")[1].split("''')")[0]);
 const spec=JSON.parse(b["original267-spec.json"]),manifest=JSON.parse(b["candidate-inputs.json"]),old=input.layer.historical.files;
 check("source-only inactive boundary",input.schema==="p196-exact-nine-complete-host-peer-input-v1"&&input.observations.original267_acquisitions===0&&input.observations.python_lean_execution===0);
 for(const [name,pin]of Object.entries(input.selected)){
  const got=identities(b[name]);check("complete selected body "+name,got.computed_git_blob===pin.git_blob&&got.bytes===pin.bytes&&got.sha256===pin.sha256);
 }
 for(const [name,role]of [["original267_authority.py","reader"],["original267-spec.json","spec"],["exact_nine_inputs.py","primitives"],["target_constants.py","constants"],["Registry.json","registry"]])
  check("same fully reviewed input-layer "+name,b[name]===input.layer.current[role].body);
 const projection=exactNineManifestProjection(core,t,spec,JSON.parse(old["original257-spec.json"]));
 check("complete67-field actual-source manifest projection",Object.keys(projection).length===67&&Object.keys(manifest).length===67&&same(projection,manifest));
 check("source/base/runtime binding remains deliberately inactive",manifest.base_commit===null&&Object.values(manifest.current_runtime_authority).every(x=>x===null||x===false)&&Object.values(spec.future_runtime).every(x=>x===null||x===false));
 const helpers=manifest.helper_blobs;
 check("all thirteen exact current helpers selected",Object.keys(helpers).length===13&&Object.entries(helpers).every(([name,p])=>gitBlob(b[name])===p));
 check("all27 historical helpers remain exact",Object.keys(spec.historical.helper_pins).length===27&&same(spec.historical.helper_pins,manifest.historical_helper_blobs));
 const oldUnchanged=["regular_bytes","current_manifest","validate_checkout_sources","write_receipt","runtime_paths","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules","install_exact"];
 for(const name of oldUnchanged)check("unchanged prior CORE function "+name,fn(core,name)===fn(old["restore_inputs.py"],name));
 check("all25 complete CORE functions present",[...core.matchAll(/^def /gm)].length===25);
 const owned=fn(core,"protect_sources"),ck=fn(core,"validate_checkout_sources"),pack=fn(core,"validate_packet_sources");
 check("all owner modules remain protected",ck.includes('for module in entry["modules"]:')&&ck.includes('pins[source] = record(regular_bytes(root, source))')&&owned.includes('absent_instruction_files'));
 check("all current and historical helpers protected",pack.includes('for name, blob in HELPER_BLOBS.items():')&&pack.includes('for name, blob in SPEC["historical"]["helper_pins"].items():'));
 check("source protection cannot ignore required files",owned.includes('require(name.endswith("AGENTS.md")')&&owned.includes('require(not path.is_symlink()'));
 const install=fn(core,"install_exact"),prep=fn(core,"prepare_restore_admit"),intake=fn(core,"validate_intake");
 check("install requires matching in-memory live authority",install.includes('a.require_live_authority(authority)')&&install.includes('raw == expected')&&install.includes('APPLICATION_RETAINED_PRODUCT_PATHS')&&install.includes('os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW'));
 check("one live preparation auth precedes installation",prep.split('a.authenticate_inputs(root, remaining)').length===2&&prep.indexOf('a.authenticate_inputs(')<prep.indexOf('install_exact(')&&prep.includes('a.require_live_authority(authority)'));
 check("current installation exactly70 plus untouched ledger",prep.includes('len(install) == 71 and len(authority["products"]) == 70')&&prep.includes('regular_bytes(root, LEDGER) == authority["ledger_raw"]')&&prep.includes('len(before) == 70'));
 check("current fresh35 remain absent before native",prep.split('c.require_fresh_products_absent(root)').length===3&&prep.includes('"fresh_builds_pending": 5')&&prep.includes('"explicit_arguments": 53'));
 check("before epoch is newly measured not historical",prep.includes('before = fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)')&&prep.includes('"installed_dependency_fingerprints": before'));
 check("intake actual70 byte-stat preservation",intake.includes('fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)')&&intake.includes('len(intake["installed_dependency_fingerprints"]) == 70')&&intake.includes('regular_bytes(root, name) == data'));
 check("full intake and preparation exact reconstruction",intake.includes('intake["original_authority"] == authority["summary"]')&&intake.includes('intake["accepted_module_keys"] == authority["keys"] == APPLICATION_ACCEPTED_KEYS')&&intake.includes('== expected_preparation'));
 check("intake protects complete source/result statements",intake.includes('intake["full_public_types"] == APPLICATION_PUBLIC_TYPES')&&intake.includes('intake["full_result_types"] == APPLICATION_RESULT_TYPES'));
 check("restoration300 and zero old execution counters retained",prep.includes('time.monotonic() - started <= 300')&&intake.includes('== intake["historical_controller_calls"] == 0')&&intake.includes('0 <= intake["elapsed_seconds"] <= 300'));
 const comp=fn(core,"measured_compiler"),compRecord=fn(core,"compiler_observation_record"),before=fn(core,"check_compiler_before_acquisition");
 check("raw compiler streams durable before exact decision",comp.indexOf('f._owned_file_write(tmp, stdout_name, stdout_raw)')<comp.indexOf('observation["returncode"] == 0')&&comp.indexOf('f._owned_file_write(tmp, stderr_name, stderr_raw)')<comp.indexOf('text == COMPILER_VERSION'));
 check("all three strict compiler phases retained",comp.includes('("before-acquisition", "before-installation", "after-native")')&&comp.includes('timeout=30')&&comp.includes('stdout=subprocess.PIPE, stderr=subprocess.PIPE')&&compRecord.includes('stdout_raw.decode("utf-8", errors="strict").strip() == COMPILER_VERSION'));
 check("pre-intake compiler forbids previous original views",before.includes('for path in [*a.runtime_paths().values(), *a.a.runtime_paths().values(),')&&before.includes('Previous partial intake exists')&&before.indexOf('not path.exists()')<before.indexOf('measured_compiler('));
 const acquisition=fn(core,"validate_acquisition");
 check("current acquisition uses full actual selection dictionary",acquisition.includes('selection == expected_selection')&&acquisition.includes('"five_two_raw_records": authority["five_two_records"]')&&acquisition.includes('a.require_live_authority(authority)'));
 check("current endpoint exactlyone and olderzero",acquisition.includes('== download["current_parent_acquisitions"] == 1')&&acquisition.includes('== download["accepted_input_replays"] == download["ledger_entries_synthesized"] == 0')&&acquisition.includes('0 <= download["elapsed_seconds"] <= 300'));


 const canonical=fn(core,"validate_current_canonical"),full=fn(core,"validate_full_imported"),finish=fn(core,"finish_after_and_check");
 check("unchanged canonical source engine and parser are bound",canonical.includes('report["verification_script_sha256"] ==')&&canonical.includes('regular_bytes(root, "tools/verify.py")')&&canonical.includes('"lean_source.py": hashlib.sha256(regular_bytes(root, "tools/lean_source.py"))'));
 check("five actual new builds with complete source audits",canonical.includes('report["requested_build_modules"] == sorted(APPLICATION_MODULES)')&&canonical.includes('report["phases"]["build"]["selected_module_count"] == 5')&&canonical.includes('report["phases"]["axioms"]["endpoint_entries_checked"] == 5'));
 check("only five actual SAME-object FIRSTs",canonical.includes('replay["module_count"] == replay["requested_replay_count"] == 5')&&canonical.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0')&&canonical.includes('replay["accepted_module_keys"] == keys')&&canonical.includes('keys = {m: module_key(root, m) for m in APPLICATION_MODULES}'));
 check("genuine current267 ledger gains only measured five keys",canonical.includes('ledger == {**parent["ledger"], **keys}')&&canonical.includes('not set(parent["ledger"]) & set(APPLICATION_MODULES)')&&canonical.includes('FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger'));
 check("preexisting FiveTwoG and all other accepted keys retained",canonical.includes('ledger.get(FIVE_TWO) == FIVE_TWO_KEY')&&canonical.includes('for module, key in APPLICATION_ACCEPTED_KEYS.items()')&&canonical.includes('if module != FOUNDATION'));
 check("no hidden accepted-source compilation can be accepted",canonical.includes('require(unexpected == []')&&canonical.includes('for m in APPLICATION_ACCEPTED_MODULES')&&canonical.includes('ALL35_FRESH_PRODUCTS_ABSENT_BEFORE_AND_PRESENT_AFTER_SUCCESSFUL_CANONICAL_BUILD'));
 check("all15 module sources and105 product identities checked",canonical.includes('for module in [*APPLICATION_ACCEPTED_MODULES, *APPLICATION_MODULES]:')&&canonical.includes('len(final) == 105')&&canonical.includes('report["source_tree_sha256"] == expected_tree'));
 check("only complete requested source endpoint axioms",canonical.includes('set(report["endpoint_audits"]) == {APPLICATION_PROJECT}')&&canonical.includes('audit["requested"] == APPLICATION_AUDITS')&&canonical.includes('set(value) <= AXIOMS'));
 check("full imported endpoint5 and105 stat/ledger epoch equality",full.includes('receipt["full_example_count"] == 5')&&full.includes('before == after == canonical["final_fingerprints"] and len(after) == 105')&&full.includes('receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"])'));
 check("all full imported source/command/log/cleanup joins exact",full.includes('row["explicit_arguments"] == expected["explicit_arguments"]')&&full.includes('row["source_git_blob"] == expected["git_blob"]')&&full.includes('row["returncode"] == 0 and row["timeout"] is False')&&full.includes('cleanup["parent_reaped"] is True and cleanup["group_absent"] is True')&&full.includes('cleanup["pgid"] == cleanup["pid"]'));
 check("fresh final authentication uses no serialized authority flag",finish.includes('authority = a.authenticate_inputs(root, remaining)')&&finish.indexOf('authority = a.authenticate_inputs')<finish.indexOf('validate_intake(')&&finish.includes('measured_compiler(root, "after-native")'));
 check("after-native baseline ledger checked through exact delta rather than unchanged bytes",!intake.includes('regular_bytes(root, LEDGER) == authority["ledger_raw"]')&&canonical.includes('ledger == {**parent["ledger"], **keys}'));
 check("final retained70 equals actual current before epoch",finish.includes('old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 70')&&finish.includes('"all105_product_fingerprints_after": canonical["final_fingerprints"]'));
 check("final acceptance preserves full5/53 types and all original custody",finish.includes('"complete_source_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES)')&&finish.includes('"explicit_arguments": 53')&&finish.includes('"complete_parent_archive_retention_required_in_artifact": True')&&finish.includes('"old_source_compilations": 0, "old_kernel_replays": 0, "synthetic_ledger_entries": 0'));
 check("full acceptance only after every check and bounded failure receipt",finish.indexOf('validate_full_imported(')<finish.indexOf('acceptance_pin = write_receipt(')&&finish.includes('"-check-failure.json"')&&finish.includes('"acceptance_claimed": False'));
 check("compact acceptance is explicitly bounded visibility",finish.includes('len(text.encode("utf-8")) < 200000')&&finish.includes('"schema": "COMPACT_EXACT_NINE_ACCEPTANCE_V1"'));
 const fm=fn(fetch,"main"),fr=fn(fetch,"_archive_response"),fp=fn(fetch,"saved_provider_records"),fc=fn(fetch,"require_preacquisition_compiler");
 check("strict raw compiler proof precedes sole network action",fm.indexOf('compiler = require_preacquisition_compiler')<fm.indexOf('_archive_response(token)')&&fc.includes('stdout_raw.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION'));
 check("one exact original267 request only",fr.includes('CARRIER["parent"]["artifact"]["archive_download_url"]')&&fr.includes('Authorization')&&fm.split('_archive_response(token)').length===2&&!fm.includes('urlopen('));
 check("redirect target drops credential and forbids second redirect",fr.includes('urllib.request.Request(location, headers={"User-Agent":')&&fr.includes('parsed.username is None and parsed.password is None')&&fr.includes('parsed.fragment == "" and parsed.port in (None, 443)')&&fr.includes('build_opener(_NoRedirect()).open('));
 const classBlocks=[...fetch.matchAll(/class _NoRedirect\(urllib\.request\.HTTPRedirectHandler\):\n(?:[ \t]+[^\n]*\n|\n)+/g)].map(x=>x[0].trim());
 check("redundant identical redirect declarations have identical semantics",classBlocks.length===2&&classBlocks[0]===classBlocks[1],{declarations:2,behavior:"both return None; no runtime weakening"});
 check("saved original provider is consulted without fresh metadata request",fp.includes('observation["whole_archive_independently_acquired_by_root"] is False')&&fp.includes('job["conclusion"] == "success"')&&fp.includes('artifact["digest"] == "sha256:" + parent["artifact"]["sha256"]')&&fm.includes('"fresh_provider_metadata_request_count": 0'));
 check("compact original acceptance never replaces raw reader",fp.includes('they never substitute for complete raw acceptance')&&fm.includes('a.prepare_raw_views(root, archive, remaining)'));
 check("count and complete byte identity durable before local extraction",fm.indexOf('receipt["archive_endpoint_request_count"] = receipt["current_parent_acquisitions"] = 1')<fm.indexOf('_archive_response(token)')&&fm.indexOf('partial.replace(archive)')<fm.indexOf('a.prepare_raw_views(')&&fm.includes('total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"]'));
 check("no old archive request or native call in new fetch",!/\b(?:h|a)\.(?:main|prepare_restore_admit|finish_after_and_check)\(/.test(fetch)&&!/\bsubprocess\b/.test(fetch)&&fm.includes('"old_provider_acquisitions": 0'));
 check("fetch is bounded300 and exclusive partial file",fm.includes('time.monotonic() - started <= 300')&&fm.includes('os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW')&&fm.includes('len(set(protected)) == len(protected)'));
 check("failed fetch keeps honest original paths and receipts",fm.includes('"complete_outer_archive_present": archive.is_file() and not archive.is_symlink()')&&fm.includes('"partial_outer_archive_present": partial.is_file() and not partial.is_symlink()')&&fm.includes('"acceptance_claimed": False'));


 check("attempt1 and exact8 path activation",pre.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&pre.includes('len(exact_paths) == 8')&&pre.includes('changed == exact_paths')&&pre.includes('[head, base]'));
 check("fresh5 canonical roots registry workflow absent at immediate base",pre.includes('for path in fresh_paths | {manifest["workflow_path"]}:')&&pre.includes('base + ":" + path')&&pre.includes('returncode != 0')&&pre.includes('== "A", path'));
 check("all accepted owner source files exist and remain exact at base",pre.includes('for module in entry["modules"]:')&&pre.includes('git("rev-parse", base + ":" + path) == t.git_blob(current)')&&pre.includes('git("rev-parse", base + ":" + pin["path"]) == pin["git_blob"]'));
 check("active workflow equals exact inactive copy",pre.includes('t.regular_bytes(root, manifest["workflow_path"]) == t.regular_bytes(packet, "workflow.yml")'));
 check("NULL manifest binding is the sole non-addition change",pre.includes('comparison["base_commit"] = None')&&pre.includes('old_manifest == comparison and old_manifest["base_commit"] is None'));
 check("source text and canonical body match without truncation",pre.includes('source == t.regular_bytes(root, row["path"])')&&pre.includes('source.decode("utf-8").count(t.APPLICATION_PUBLIC_TYPES[endpoint] + " := by") == 1'));
 check("historical helpers full bytes pinned at base",pre.includes('t.git_blob(raw) == blob and git("rev-parse", base + ":" + path) == blob'));
 check("complete imported proof-delimiter map retained in both gates",pre.includes('delimiter == t.APPLICATION_AUDIT_DELIMITERS[endpoint]')&&imp.includes('delimiter == t.APPLICATION_AUDIT_DELIMITERS[endpoint]')&&imp.includes('source.count(header + delimiter) == 1'));
 check("imported full13/10/12/9/9 interface",imp.includes('arguments = [13, 10, 12, 9, 9]')&&imp.includes('sum(arguments) == 53')&&imp.includes('len(products) == len(set(products)) == 105'));
 for(const helper of ["save_receipt","group_exists","stop_group"])
  check("unchanged owned imported-process helper "+helper,fn(imp,helper)===fn(old["run_imported_audits.py"],helper));
 check("imported 900/60 limits and single owned process group",imp.includes('audit_deadline = time.monotonic() + 900')&&imp.includes('process.communicate(timeout=min(60, remaining))')&&imp.includes('start_new_session=True')&&imp.includes('os.environ["LEAN_NUM_THREADS"] == "1"'));
 check("owned process must be reaped absent and pipe complete",imp.includes('cleanup["parent_reaped"] and cleanup["group_absent"] and cleanup["output_pipe_complete"]')&&imp.includes('not cleanup.get("unexpected_residual_group", False)'));
 check("all105 product stats and genuine ledger unchanged across full audits",imp.includes('after == before and ledger_after == ledger_before')&&imp.includes('"all105_product_fingerprints_after"')&&imp.includes('"kernel_replay_invocations": 0'));
 check("imported commands do not write product outputs or replay keys",imp.includes('command = ["lake", "env", "lean", str(local)]')&&!imp.includes('"--run"')&&!imp.includes('"-o"')&&!imp.includes('lean4checker'));
 const checker=b["check.py"];
 check("thin final checker uses exact selected CORE and only final validation",checker.includes('manifest["restorer_source_git_blob"]')&&checker.includes('t.finish_after_and_check()')&&!checker.includes('prepare_restore_admit('));
 const cm=fn(coll,"main"),ca=fn(coll,"preserve_archive"),cc=fn(coll,"preserve_current"),count=fn(coll,"preserve_acquisition_accounting"),rawExport=fn(coll,"export_current_raw");
 check("unknown acquisition count cannot be reported as zero",coll.includes('CURRENT_ACQUISITIONS = None')&&count.includes('type(count) is int and count in (0, 1)')&&count.includes('CURRENT_ACQUISITIONS = count')&&cm.includes('"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None'));
 check("small raw download receipt precedes expensive archive hash",cm.indexOf('("acquisition_accounting", preserve_acquisition_accounting)')<cm.indexOf('("whole_original_archive", preserve_archive)')&&count.indexOf('FILES[name] = c.record(raw)')<count.indexOf('CURRENT_ACQUISITIONS = count'));
 check("raw compiler streams and current failure receipts retained first",cm.indexOf('("raw_compiler_observations", preserve_compiler_observations)')<cm.indexOf('("whole_original_archive", preserve_archive)')&&cc.includes('"-check-failure.json"'));
 check("early same-inode ZIP custody occurs before deadline-bound hashing",ca.indexOf('os.link(source, target, follow_symlinks=False)')<ca.indexOf('a.archive_identity(target, remaining)')&&ca.includes('(linked.st_dev, linked.st_ino) != (before.st_dev, before.st_ino)')&&ca.includes('UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY'));
 check("unverified link is removed only after verified promotion",ca.includes('target.rename(destination)')&&ca.includes('UNVERIFIED.pop(diagnostic_name)')&&ca.indexOf('FILES["original/original267.zip"] = identity')<ca.indexOf('UNVERIFIED.pop(diagnostic_name)'));
 check("complete partial ZIP can be retained after interrupted rename",ca.includes('elif partial.exists():')&&ca.includes('size == CARRIER["parent"]["artifact"]["bytes"] and sha.hexdigest() == CARRIER["parent"]["artifact"]["sha256"]')&&ca.includes('ARCHIVE_COMPLETE = complete'));
 check("only one whole267 ZIP is carried forward",ca.includes('output_path("original/original267.zip")')&&!ca.includes('original/original263.zip')&&!ca.includes('original/original257.zip')&&cm.includes('"all_nested_originals_retained_inside_unchanged_zip": ARCHIVE_COMPLETE'));
 check("collector preserves all owner-listed canonical sources",cc.includes('names.update(c.source_path(module) for module in entry["modules"])')&&cc.includes('c.git_blob(raw) == pin["git_blob"]')&&cc.includes('names.update(manifest["historical_helper_blobs"])'));
 check("all70 retained and35 current product paths remain actual files",cc.includes('for module in [*t.APPLICATION_ACCEPTED_MODULES, *t.APPLICATION_MODULES]:')&&cc.includes('names.update(c.build_paths(module))')&&cc.includes('names.add(t.LEDGER)'));
 check("raw current receipts preserved before export",cc.includes('"-verification.json", "-verification.log", "-full-imported-audits.json"')&&cc.includes('"-after.json", "-acceptance.json", "-check-failure.json"')&&cm.indexOf('("current_source_and_receipts", preserve_current)')<cm.indexOf('export_current_raw()'));
 check("Four lossless current raw views are bounded and never reserialized",rawExport.includes('("canonical_report", RUNTIME + "-verification.json")')&&rawExport.includes('("full_acceptance", RUNTIME + "-acceptance.json")')&&rawExport.includes('("full_imported_audits", RUNTIME + "-full-imported-audits.json")')&&rawExport.includes('("current_intake", RUNTIME + "-intake.json")')&&rawExport.includes('8 * 1024 * 1024, 16 * 1024 * 1024, 49152')&&rawExport.includes('part = raw[offset:offset + chunk_size]')&&rawExport.includes('"raw_json_reserialized": False'));
 check("current file binding includes every verified or diagnostic member exactly",cm.includes('actual == set(FILES) | set(UNVERIFIED) | {"artifact-bindings.json"}')&&cm.includes('not set(FILES) & set(UNVERIFIED)')&&cm.includes('"native_acceptance_claimed_by_collector": False'));
 check("collector budget remains300 without weakening fail-closed errors",coll.includes('time.monotonic() - START <= 300')&&cm.includes('if ERRORS:\n        raise SystemExit(1)'));


 const patternSection=wf.split("          sparse-checkout: |\n")[1].split("      - name:")[0];
 const patterns=patternSection.trim().split("\n").map(x=>x.trim());
 check("full source roots plus both exact packets remain visible",same(patterns,["/AGENTS.md","**/AGENTS.md","/lean/","/tools/","/.github/workflows/verify.yml","/"+t.APPLICATION_WORKFLOW,"/"+t.APPLICATION_PACKET+"/","/"+spec.historical.packet+"/"]));
 check("checkout depth2 and non-cone unchanged",wf.includes('fetch-depth: 2')&&wf.includes('sparse-checkout-cone-mode: false')&&wf.includes('uses: actions/checkout@v4'));
 const required=new Set([...Object.keys(b).map(n=>t.APPLICATION_PACKET+"/"+n),...Object.keys(spec.historical.helper_pins),...t.CONTROLS,".github/workflows/verify.yml",t.APPLICATION_WORKFLOW,"AGENTS.md","lean/registry.d/"+t.APPLICATION_PROJECT+".json"]);
 const ownerModules=new Set();
 for(const p of t.APPLICATION_OWNER_PINS){
  const raw=input.owners[p.path];check("complete immutable owner "+p.project,gitBlob(raw)===p.git_blob);
  const parsed=JSON.parse(raw),entry=p.central?parsed.projects[p.project]:parsed[p.project];
  check("selected accepted subset belongs to actual owner "+p.project,p.modules.every(m=>entry.modules.includes(m)));
  required.add(p.path);for(const m of entry.modules){ownerModules.add(m);required.add("lean/"+m.replaceAll(".","/")+".lean");}
 }
 for(const row of t.APPLICATION_SOURCE_GRAPH)required.add("lean/"+row.module.replaceAll(".","/")+".lean");
 const optional=new Set();
 for(const path of required){let parts=path.split("/");parts.pop();while(parts.length){const q=parts.join("/")+"/AGENTS.md";if(!required.has(q))optional.add(q);parts.pop();}}
 function covered(p){return patterns.some(x=>x==="**/AGENTS.md"?p.endsWith("/AGENTS.md"):x.endsWith("/")?p.startsWith(x.slice(1)):p===x.slice(1));}
 check("all complete33 accepted owner sources stay visible",ownerModules.size===33&&[...ownerModules].every(m=>covered("lean/"+m.replaceAll(".","/")+".lean")));
 check("every explicit current file and optional instruction path covered",[...required,...optional].every(covered),{required_paths:required.size,optional_instruction_paths:optional.size,sparse_patterns:patterns.length});
 check("workflow14 current pins are exact",Object.entries({...helpers,"restore_inputs.py":gitBlob(core)}).every(([name,pin])=>wf.includes(JSON.stringify(name)+": "+JSON.stringify(pin))));
 check("workflow27 historical pins are exact",Object.entries(spec.historical.helper_pins).every(([name,pin])=>wf.includes(JSON.stringify(name)+": "+JSON.stringify(pin))));
 check("workflow parses all Python bodies before intake",wf.includes('ast.parse(raw.decode("utf-8"), filename=name)')&&wf.includes('manifest == t.expected_manifest(pins["restore_inputs.py"], manifest["base_commit"])'));
 check("actual workflow activation-only branch and no alternate entry",wf.includes("branches: [research/serotine90-zero-gap-predecessor-20261224]")&&wf.includes("paths:\n      - "+t.APPLICATION_WORKFLOW)&&!wf.includes("workflow_dispatch")&&!wf.includes("pull_request:"));
 check("permission and noncancelling single lane",wf.includes("contents: read")&&wf.includes("actions: read")&&wf.includes("cancel-in-progress: false")&&!wf.includes("contents: write"));
 check("current source gates precede toolchain and exact compiler precedes sole intake",wf.indexOf("preflight.py\n")<wf.indexOf("Install the pinned Lean toolchain manager")&&wf.indexOf("restore_inputs.py check_compiler\n")<wf.indexOf("fetch_original267.py\n"));
 check("one actual intake invocation and one live restoration",wf.split("timeout 300 python3 -B "+t.APPLICATION_PACKET+"/fetch_original267.py").length===2&&wf.split("restore_inputs.py prepare_restore_admit").length===2);
 check("canonical engine command only changed-mode exact current base",wf.includes('timeout 1800 python3 -B tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/'+t.APPLICATION_RUNTIME+'-verification.json"')&&!wf.includes("--all")&&!wf.includes("--project "));
 check("unchanged native resource caps and serialization",wf.includes('ulimit -v 8388608')&&wf.includes('ulimit -t 1800')&&wf.includes('LEAN_NUM_THREADS: "1"')&&wf.includes('KERNEL_REPLAY_JOBS: "1"')&&wf.includes('KERNEL_REPLAY_BATCH_SIZE: "1"')&&wf.includes('timeout-minutes: 60'));
 check("restoration native full-audit final sequence exact",wf.indexOf("restore_inputs.py prepare_restore_admit")<wf.indexOf("timeout 1800 python3 -B tools/verify.py")&&wf.indexOf("timeout 1800 python3 -B tools/verify.py")<wf.indexOf("timeout 900 python3 -B "+t.APPLICATION_PACKET+"/run_imported_audits.py")&&wf.indexOf("timeout 900 python3")<wf.indexOf("timeout 300 python3 -B "+t.APPLICATION_PACKET+"/check.py"));
 check("evidence and complete ZIP uploaded even on failed native",wf.split("if: always()").length===3&&wf.includes("include-hidden-files: true")&&wf.includes("compression-level: 0")&&wf.includes('path: \${{ runner.temp }}/'+t.APPLICATION_RUNTIME+'-evidence'));
 check("all inherited resource constants are explicit exact",same(t.RESOURCE_LIMITS,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1}));
 function exports(s){const out=new Set([...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]));for(const m of s.matchAll(/^([A-Za-z_]\w*(?:,\s*[A-Za-z_]\w*)*)\s*=/gm))for(const n of m[1].split(/,\s*/))out.add(n);return out;}
 const coreExports=exports(core),primitiveExports=exports(b["exact_nine_inputs.py"]),readerExports=exports(reader),fetchExports=exports(fetch);
 for(const k of Object.keys(t))coreExports.add(k);
 for(const [filename,body,alias,available]of [
  ["preflight.py",pre,"t",coreExports],["run_imported_audits.py",imp,"t",coreExports],["check.py",checker,"t",coreExports],
  ["workflow.yml",wf,"t",coreExports],["restore_inputs.py",core,"c",primitiveExports],
  ["restore_inputs.py",core,"a",readerExports],["restore_inputs.py",core,"g",fetchExports],
  ["collect_evidence.py",coll,"c",primitiveExports],["collect_evidence.py",coll,"a",readerExports],
  ["fetch_original267.py",fetch,"c",primitiveExports],["fetch_original267.py",fetch,"a",readerExports]]){
  const names=[...new Set([...body.matchAll(new RegExp("(?<![A-Za-z0-9_.])"+alias+"\\.([A-Za-z_]\\w*)\\(","g"))].map(m=>m[1]))];
  check("complete concrete "+filename+" "+alias+" call interface",names.every(n=>available.has(n)),{names});
 }
 const top5=t.APPLICATION_MODULES,activation=[
  ...t.APPLICATION_SOURCE_INPUTS.map(r=>({path:r.canonical_path,git_blob:r.git_blob})),
  {path:"lean/registry.d/"+t.APPLICATION_PROJECT+".json",git_blob:gitBlob(b["Registry.json"])},
  {path:t.APPLICATION_PACKET+"/candidate-inputs.json",git_blob:null,unbound_template_git_blob:gitBlob(b["candidate-inputs.json"])},
  {path:t.APPLICATION_WORKFLOW,git_blob:gitBlob(wf)}
 ];
 check("exact8 path activation map with one deliberately unbound manifest",activation.length===8&&new Set(activation.map(r=>r.path)).size===8&&activation.filter(r=>r.git_blob===null).length===1);


 const journal=JSON.parse(input.derivation),closure=JSON.parse(input.read_closure);
 check("exact complete139-stage journal identity",gitBlob(input.derivation)==="4a9522e4f7b7acfe5f1979e3b1c9df84ea0ffd38"&&journal.files.length===26);
 function positions(text,term){if(term==="")return text===""?[0]:[];const out=[];let pos=0;while((pos=text.indexOf(term,pos))>=0){out.push(pos);pos+=term.length;}return out;}
 function apply(text,oldText,newText,where){let next=text;for(const pos of [...where].reverse()){if(next.slice(pos,pos+oldText.length)!==oldText)throw Error("literal positioned mismatch");next=next.slice(0,pos)+newText+next.slice(pos+oldText.length);}return next;}
 function runInverse(row){
  let value=row.original_content,stages=0,count=0;
  if(!same(identities(value),row.original_identity))throw Error("original identity "+row.name);
  for(let i=0;i<row.stages.length;i++){
   const st=row.stages[i],from=positions(value,st.from);
   if(st.index!==i||!same(from,st.from_positions_utf16)||from.length!==st.occurrences)throw Error("forward positions "+row.name+"/"+i);
   const to=from.map((v,j)=>v+j*(st.to.length-st.from.length));
   if(!same(to,st.to_positions_utf16))throw Error("reverse positions "+row.name+"/"+i);
   value=apply(value,st.from,st.to,from);stages++;count+=from.length;
  }
  if(value!==row.selected_content||!same(identities(value),row.selected_identity))throw Error("selected identity "+row.name);
  for(const st of [...row.stages].reverse())value=apply(value,st.to,st.from,st.to_positions_utf16);
  if(value!==row.original_content||stages!==row.stage_count||count!==row.position_count)throw Error("whole inverse "+row.name);
  return {stages,positions:count};
 }
 const baselines=new Map(Object.values(old).map(s=>[gitBlob(s),s]));
 baselines.set(gitBlob(input.original267_bound_manifest),input.original267_bound_manifest);
 let stageCount=0,positionCount=0;
 for(const row of journal.files){
  check("complete selected inverse source "+row.name,row.selected_content===b[row.name]);
  if(row.original_content!=="")check("actual immutable baseline "+row.name,baselines.get(row.baseline_blob)===row.original_content);
  else check("explicit creation or unchanged source copy "+row.name,row.baseline_blob===null||row.baseline_blob===gitBlob(row.selected_content));
  const n=runInverse(row);stageCount+=n.stages;positionCount+=n.positions;
  check("full forward and inverse "+row.name,true,n);
 }
 check("all26 full files139 stages174 positions",stageCount===139&&positionCount===174&&same(Object.keys(b).sort(),journal.files.map(r=>r.name).sort())&&journal.historical_source_mutations===0);
 let componentStages=0,componentPositions=0;
 for(const row of journal.derived_historical_components){
  const fullBase=baselines.get(row.baseline_blob);
  check("held historical component baseline "+row.name,typeof fullBase==="string");
  if(!row.name.endsWith("complete_original_after_and_acceptance"))
   check("whole historical component correspondence "+row.name,fullBase.includes(row.original_content)&&reader.includes(row.selected_content));
  else{
   const norm=s=>s.split("\n").map(x=>x.trim()).filter(Boolean).join("\n");
   const dicts=input.historical_constructors;
   check("complete historical after and acceptance dictionaries",norm(row.original_content)===norm(dicts.after.before+"\n"+dicts.result.before)&&norm(row.selected_content)===norm(dicts.after.after+"\n"+dicts.result.after));
  }
  const n=runInverse(row);componentStages+=n.stages;componentPositions+=n.positions;check("full component inverse "+row.name,true,n);
 }
 check("six historical derivations30 stages35 positions",journal.derived_historical_components.length===6&&componentStages===30&&componentPositions===35);
 for(const [key,name]of [["remaining","remaining"],["output_path","output_path"],["copy_small","copy_small"],["compiler","preserve_compiler_observations"],["preserve_view","preserve_view"]]){
  const text=journal.unchanged_component_records[key];
  check("inherited collector whole body "+name,old["collect_evidence.py"].includes(text)&&coll.includes(text));
 }
 for(const key of ["archive","acquisition"]){
  const r=journal.unchanged_component_records[key];
  check("collector exact bounded correspondence "+key,old["collect_evidence.py"].includes(r.original)&&coll.includes(r.selected));
 }
 for(const [key,r]of Object.entries(journal.fetch_component_records))
  check("fetch historical component correspondence "+key,old["fetch_original257.py"].includes(r.baseline)&&fetch.includes(r.selected));
 check("full121-path closure independently agrees",gitBlob(input.read_closure)==="1447da5a11687bb8552bd37808430f4befbaec4e"&&closure.current_checkout_path_count===121&&same(closure.current_checkout_paths.filter(r=>r.required).map(r=>r.path).sort(),[...required].sort())&&same(closure.current_checkout_paths.filter(r=>!r.required).map(r=>r.path).sort(),[...optional].sort()));
 check("path closure retains exact8 patterns and13 versus15 scope",same(closure.patterns,patterns)&&closure.physical_source_count===15&&closure.mathematical_source_count===13&&closure.runtime_product_count===105&&closure.base_commit===null&&closure.original_carrier_acquired===false);


 const a=input.author;
 check("author byte utility immutable",gitBlob(a.byte_utility)==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 check("author verifier immutable",gitBlob(a.verifier)==="eb8d1741d340fdb323f25ca422e3009b6b5753df");
 check("author results immutable",gitBlob(a.checks)==="016d7405422ce1c2d2156651f736e255c2035809");
 check("author input assembly manifest immutable",gitBlob(a.input_manifest)==="c79471c5bd04ce70441a19f323462f68510aef2b");
 const aim=JSON.parse(a.input_manifest);
 check("full author input assembly identity",same(identities(a.input),aim.whole)&&aim.whole_git_identity_is_not_a_separately_published_blob===true);
 const authorBytes=utf8(a.input);let authorOffset=0;
 for(const part of aim.parts){
  const raw=authorBytes.slice(part.offset,part.offset+part.bytes);
  const partText=decodeURIComponent(escape(Array.from(raw,x=>String.fromCharCode(x)).join("")));
  check("author lossless part "+part.path,part.offset===authorOffset&&raw.length===part.bytes&&gitBlob(partText)===part.git_blob&&sha256Text(partText)===part.sha256);
  authorOffset+=raw.length;
 }
 check("all four author input parts cover exact whole",aim.parts.length===4&&authorOffset===authorBytes.length);
 const authorInput=JSON.parse(a.input);
 check("author complete inverse is identical to independent frozen inverse",same(authorInput.inverse,JSON.parse(input.derivation)));
 check("author selected constants identical to independently read source",same(authorInput.constants,t));
 check("author independent raw/AST limitations preserved",authorInput.operations.provider_requests===0&&authorInput.operations.native_runs===0&&authorInput.operations.raw267_receipts_acquired===false&&authorInput.static_parse.executed===false);
 const U=new Function(a.byte_utility+";return P196RawDataBytes;")();
 const authorResult=new Function(a.verifier+"\nreturn verifyExactNineNative5Host;")()(authorInput,U);
 check("all879 author checks reproduce byte-exactly",authorResult.total===879&&authorResult.passed===879&&authorResult.failed===0&&JSON.stringify(authorResult,null,2)+"\n"===a.checks);
 const ac=JSON.parse(a.contract),ai=JSON.parse(a.index),pub=JSON.parse(a.publication),qual=JSON.parse(a.static_qualification);
 check("final author contract immutable",gitBlob(a.contract)==="9235cbdbf4f1919c8d464053d2746390cd55576f");
 check("final author index immutable",gitBlob(a.index)==="e2bb05919e62916ce159cf32c7fb5cff99ecfd2e");
 check("final publication inventory immutable",gitBlob(a.publication)==="fc6425725f9f7165a2ebbdf28413916d86196909");
 check("static-runtime qualification immutable",gitBlob(a.static_qualification)==="d30850828786163298b6ca84d382bc604a221e00");
 for(const row of ai.runtime_files){
  const got=identities(b[row.file]);
  check("final author selection "+row.file,!!b[row.file]&&row.git_blob===got.computed_git_blob&&row.bytes===got.bytes&&row.sha256===got.sha256);
 }
 check("final author runtime data set is16 plus ten exact source/audits",ai.runtime_files.length===16&&Object.keys(b).length===26);
 for(const row of pub.files.filter(r=>r.relative_path in b)){
  const got=identities(b[row.relative_path]);
  check("publication whole source "+row.relative_path,row.path===t.APPLICATION_PACKET+"/"+row.relative_path&&row.git_blob===got.computed_git_blob&&row.bytes===got.bytes&&row.sha256===got.sha256);
 }
 check("complete41-path source publication map",pub.file_count===39&&pub.files.length===39&&pub.additional_metadata_paths.length===2&&new Set([...pub.files.map(r=>r.path),...pub.additional_metadata_paths]).size===41&&pub.total_packet_paths_including_inventory_and_index===41);
 const publishedActivation=pub.next_activation.paths.map(r=>({path:r.path,git_blob:r.git_blob,...(r.unbound_git_blob?{unbound_template_git_blob:r.unbound_git_blob}:{})}));
 check("all eight activation rows independently agree",pub.next_activation.path_count===8&&same(publishedActivation,activation)&&pub.current_base===null);
 check("contract full5/53 and unchanged literal sources",same(ac.source_scope.roots,t.APPLICATION_MODULES)&&same(ac.source_scope.endpoints,t.APPLICATION_AUDITS)&&same(ac.source_scope.arities,[13,10,12,9,9])&&ac.source_scope.new_builds===5&&ac.source_scope.new_first_replays===5&&ac.source_scope.explicit_arguments===53&&ac.source_scope.original_source_bodies_changed===false&&ac.source_scope.original_audit_bodies_changed===false);
 check("contract exact10/70/35/105 and custody-only distinction",ac.source_scope.retained_modules.length===10&&ac.source_scope.retained_products===70&&ac.source_scope.fresh_products===35&&ac.source_scope.final_products===105&&ac.source_scope.installed_files_including_ledger===71&&ac.source_scope.physical_source_nodes===15&&ac.source_scope.mathematical_source_nodes===13&&same(ac.source_scope.custody_only_modules,t.NATIVE2_RETAINED_MODULES));
 check("contract current ledger is actual11217 and no synthetic keys",same(ac.ledger_policy.before,t.ORIGINAL267_LEDGER)&&ac.ledger_policy.untouched_baseline_copy===true&&ac.ledger_policy.synthetic_keys_allowed===0&&ac.ledger_policy.foundation_key_remains_absent===true);
 check("contract FiveTwoG membership unobserved until real intake",ac.five_two_additional_authority.current267_membership_observed===null&&ac.five_two_additional_authority.raw_original239_ledger_read_by_author===false&&ac.five_two_additional_authority.raw_original267_ledger_read_by_author===false&&ac.five_two_additional_authority.accepted_proof_compilations===0&&ac.five_two_additional_authority.accepted_kernel_replays===0);
 check("contract no current activation/native/archive authority",ac.runtime.base_commit===null&&ac.runtime.source_commit===null&&ac.runtime.run_id===null&&ac.runtime.job_id===null&&ac.runtime.keys===null&&ac.runtime.carrier_acquired===false&&ac.runtime.ready===false&&Object.values(ac.operations).every(x=>x===0));
 check("actual static qualification stays lexical-only",qual.local_python_ast_executed===false&&qual.local_python_imports_executed===false&&qual.local_environment_probe.executed===false&&qual.local_environment_probe.result==="No execution environment is selected for this turn."&&qual.local_python_lexical_checks.length===9&&qual.hosted_ast_status==="NOT_EXECUTED_BY_AUTHOR");
 check("mandatory hosted AST/import stage remains before sole acquisition",qual.exact_workflow_git_blob===gitBlob(wf)&&wf.indexOf("ast.parse(")<wf.indexOf("loader.loader.exec_module(t)")&&wf.indexOf("loader.loader.exec_module(t)")<wf.indexOf("      - name: Acquire original267 once"));
 check("contract resources unchanged",same(ac.resources,t.RESOURCE_LIMITS)&&ac.job_minutes===60);
 check("contract exact full source inverse counts",same(ac.source_storage_and_inverse,{whole_inverse:"4a9522e4f7b7acfe5f1979e3b1c9df84ea0ffd38",whole_files:26,primary_stages:139,primary_positions:174,historical_component_derivations:6,historical_stages:30,historical_positions:35,read_closure:"1447da5a11687bb8552bd37808430f4befbaec4e",required_paths:105,optional_instruction_paths:16,total_current_paths:121,sparse_patterns:8}));
 return {schema:"p196-exact-nine-complete-host-independent-review-checks-v1",status:"PASS_SOURCE_ONLY",independent_checks:checks.length,failed:0,
 component_checks:layer.independent_checks,author_checks:authorResult.total,author_result_byte_exact:true,
 scope:{fresh_modules:5,first_replays:5,full_endpoints:5,explicit_arguments:53,accepted_retained_modules:10,retained_products:70,fresh_products:35,final_products:105,physical_modules:15,mathematical_nodes:13,actual_old_imports:8,custody_only_modules:2,manifest_fields:67,whole_file_pairs:26,file_stages:139,file_positions:174,historical_components:6,historical_stages:30,historical_positions:35,required_current_paths:105,optional_instruction_paths:16,sparse_patterns:8,activation_paths:8},
 checks,required_paths:[...required].sort(),optional_instruction_paths:[...optional].sort(),activation,
 qualifications:["Complete source and exact-text evidence review only; no Python AST, controller, Lean, provider, archive or ref execution.",
 "Hosted full hash/AST/import/preflight and compiler checks must succeed before the sole original267 endpoint.",
 "Original267 full raw receipts, ledger, compiler streams and product bytes remain artifact-only and must authenticate at actual intake.",
 "FiveTwoG must already occur in both genuine original239 and original267 ledgers; absence is an admission failure, never a synthesized key.",
 "New70-product before and105-product final epochs are distinct from all historical timestamps.",
 "Source base and future runtime identities remain NULL; no native acceptance or global P196 claim is made."]};
}
