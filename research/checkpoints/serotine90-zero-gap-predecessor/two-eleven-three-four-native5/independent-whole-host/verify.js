function dictKeys(body,variable){
 const re=new RegExp("^[ \\t]*"+variable+" = \\{","gm"),hits=[...body.matchAll(re)];if(hits.length!==1)throw Error("assignment not unique: "+variable);
 let p=body.indexOf("{",hits[0].index),start=p,stack=[],out=[];
 for(;p<body.length;p++){
  const c=body[p];
  if(c==="#"){while(p<body.length&&body[p]!=="\n")p++;continue;}
  if(c==='"'||c==="'"){
   const quote=c,s=p,triple=body.slice(p,p+3)===quote.repeat(3);p+=triple?3:1;
   for(;p<body.length;p++){if(body[p]==="\\"){p++;continue;}if(triple?body.slice(p,p+3)===quote.repeat(3):body[p]===quote)break;}
   const end=p+(triple?3:1),literal=body.slice(s,end);let q=end;while(/\s/.test(body[q]||""))q++;
   if(stack.length===1&&stack[0]==="{"&&body[q]===":"){if(triple)throw Error("triple key");out.push({key:literal.slice(1,-1),position:s});}
   p=end-1;continue;
  }
  if("{[(".includes(c))stack.push(c);
  if("}])".includes(c)){const o=stack.pop();if({"{":"}","[":"]","(":")"}[o]!==c)throw Error("bracket");if(!stack.length)return{keys:out.map(x=>x.key),positions:out,body:body.slice(start,p+1)};}
 }
 throw Error("unclosed");
}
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



function reviewNative5Host(input) {
  const checks = [];
  const ck = (name, pass, evidence=null) => { const r={name,pass:!!pass};if(evidence!==null)r.evidence=evidence;checks.push(r);return !!pass; };
  const stable = x => JSON.stringify(x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(v=>JSON.parse(stable(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))])));
  const same=(a,b)=>stable(a)===stable(b);
  const rec = s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
  const recordOK=(s,p)=>{const r=rec(s);return Object.keys(r).every(k=>r[k]===p[k]);};
  const count=(s,needle)=>s.split(needle).length-1;
  const sourcePath=m=>"lean/"+m.replaceAll(".","/")+".lean";
  const productPaths=m=>{const t=m.replaceAll(".","/");return [".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(x=>"lean/.lake/build/lib/lean/"+t+x).concat([".c",".c.hash"].map(x=>"lean/.lake/build/ir/"+t+x));};
  const j=JSON.parse(input.journal_text), pub=JSON.parse(input.publication_text);
  ck("exact complete 36-file source journal",gitBlob(input.journal_text)==="ff4936a210008fe1ec5809fecdbbe0b36de356a1"&&utf8(input.journal_text).length===2186667);
  ck("exact 36-path publication and eight-path activation inventory",gitBlob(input.publication_text)==="4b3c2ff3b5aaa4d33a4001f5223f474931440332"&&utf8(input.publication_text).length===60683);
  const files={}, beforeFiles={}, inversion=[];
  let stageCount=0;
  for(const f of j.files){
    files[f.name]=f.after;beforeFiles[f.name]=f.before;
    let forward=f.before,ok=recordOK(f.before,f.before_identity)&&recordOK(f.after,f.after_identity);
    for(const s of f.stages){
      ok=ok&&Number.isInteger(s.offset)&&s.offset>=0&&recordOK(forward,s.before_file)&&forward.slice(s.offset,s.offset+s.before.length)===s.before;
      forward=forward.slice(0,s.offset)+s.after+forward.slice(s.offset+s.before.length);
      ok=ok&&recordOK(forward,s.after_file);stageCount++;
    }
    ok=ok&&forward===f.after;
    for(const s of [...f.stages].reverse()){
      ok=ok&&forward.slice(s.offset,s.offset+s.after.length)===s.after;
      forward=forward.slice(0,s.offset)+s.before+forward.slice(s.offset+s.after.length);
    }
    const p=pub.files[f.name];
    ok=ok&&forward===f.before&&!!p&&recordOK(f.after,p)&&p.git_blob===gitBlob(f.after);
    ck("complete forward/inverse and selected publication: "+f.name,ok,{stages:f.stages.length,git_blob:gitBlob(f.after)});
    inversion.push({name:f.name,stages:f.stages.length,before:gitBlob(f.before),after:gitBlob(f.after),pass:ok});
  }
  ck("all 36 pairs and all 130 positioned stages are covered",j.files.length===36&&new Set(j.files.map(x=>x.name)).size===36&&stageCount===130&&j.stage_count===130&&j.position_count===130&&j.file_count===36&&Object.keys(pub.files).length===36);
  const core=files["restore_inputs.py"],reader=files["original257_authority.py"],fetch=files["fetch_original257.py"],collector=files["collect_evidence.py"],preflight=files["preflight.py"],imported=files["run_imported_audits.py"],checker=files["check.py"],workflow=files["workflow.yml"],primitives=files["native5_inputs.py"];
  const constants=JSON.parse(files["target_constants.py"].match(/DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const spec=JSON.parse(files["original257-spec.json"]),manifest=JSON.parse(files["candidate-inputs.json"]),registry=JSON.parse(files["Registry.json"]);
  const helpers=JSON.parse(core.match(/HELPER_BLOBS = (\{[\s\S]*?\n\})/)[1]);
  const selected={core:"da5f4085bcac65fc1c2a145173a5c392a32e2db1",reader:"a319f805baa45694e76dbca7377aa03122dcf609",fetch:"fa9397944bb150197136edaae89feb9aae9f0144",collector:"48c0250af4c91e03fbf7dedf22b75c830f6a05aa",manifest:"2b0e90add7536723b5ed2d36b7093d3120f72483",workflow:"f33e8dcb8e6d6f4b04f4acb5ec6aaff1e9afe609",preflight:"0ac70cf6787e9f7334f64ebb4aae2bb496bef88b",imported:"2673fce41b573185b6a8334c31e09674d9161991",checker:"e93fb89ea0ff962af39e5d1b9fb6884877a1cd4f"};
  ck("selected corrected runtime pins",Object.entries({core,reader,fetch,collector,manifest:files["candidate-inputs.json"],workflow,preflight,imported,checker}).every(([k,v])=>gitBlob(v)===selected[k]));
  ck("runtime/data versus exact Lean/audit file counts",Object.keys(files).filter(n=>!n.startsWith("sources/")&&!n.startsWith("audits/")).length===26&&Object.keys(files).filter(n=>n.startsWith("sources/")).length===5&&Object.keys(files).filter(n=>n.startsWith("audits/")).length===5);
  ck("23 complete helper bindings resolve to actual selected bytes",Object.keys(helpers).length===23&&Object.entries(helpers).every(([name,pin])=>files[name]!==undefined&&gitBlob(files[name])===pin));
  ck("CORE native primitive bootstrap is exact",core.includes('INPUTS_BLOB = "a08ddfcafcadee06e8a3a253b6586a4b5c55c124"')&&core.includes('assert hashlib.sha1(b"blob " + str(len(_bootstrap_raw)).encode() + b"\\0" + _bootstrap_raw).hexdigest() == INPUTS_BLOB'));
  const authorityInput=JSON.parse(input.authority_input_text);
  const oldInput=authorityInput.original257;


  const oldFiles=Object.fromEntries(oldInput.files.map(f=>[f.name,f.body]));
  const oldCore=oldFiles["restore_inputs.py"];
  ck("historical accepted source bundle identifies exact c15 CORE",gitBlob(oldCore)==="c15cbae3b1dbc95309466fcd696602a4510fb7ef");
  for(const [name,body] of Object.entries(files).filter(([name])=>name.startsWith("legacy_native2/"))){
    const originalName=name.slice("legacy_native2/".length);
    ck("immutable local historical helper: "+originalName,oldFiles[originalName]===body&&beforeFiles[name]===body,{git_blob:gitBlob(body)});
  }
  ck("eleven historical helper bodies remain literal",Object.keys(files).filter(name=>name.startsWith("legacy_native2/")).length===11);
  ck("held component input and executable exact identities",gitBlob(input.authority_input_text)==="97c70b1e25783777a363c2b3c79efb4a0bc0fc63"&&gitBlob(input.authority_verifier_text)==="041248097a4548ac84d843aab461b2a2bc6bb7d8"&&gitBlob(input.authority_checks_text)==="fb8eec494d5df294892abeb4c0f078cdfcc85070");
  const component=new Function(input.authority_verifier_text+"\nreturn reviewNative5AuthoritySource;")()(authorityInput);
  ck("complete reader component87 reproduced exactly",JSON.stringify(component,null,2)+"\n"===input.authority_checks_text,{scope:"reader only; whole host is checked separately"});
  const heldCurrent=Object.fromEntries(authorityInput.current.map(r=>[r.name,r.body]));
  ck("whole host uses the same independently reviewed reader/spec/constant/primitives",Object.entries(heldCurrent).every(([name,body])=>files[name]===body));
  const m={
    schema:"p196-two-eleven-three-four-native5-application-v1",base_commit:null,restorer_source_git_blob:selected.core,
    packet:constants.APPLICATION_PACKET,runtime:constants.APPLICATION_RUNTIME,registry_key:constants.APPLICATION_PROJECT,
    registry_path:"lean/registry.d/"+constants.APPLICATION_PROJECT+".json",workflow_path:constants.APPLICATION_WORKFLOW,
    targets:constants.APPLICATION_SOURCE_INPUTS,endpoints:constants.APPLICATION_AUDITS,imported_audit_inputs:constants.APPLICATION_IMPORTED_AUDIT_INPUTS,
    audit_explicit_argument_counts:constants.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:constants.APPLICATION_PUBLIC_TYPES,audit_result_types:constants.APPLICATION_RESULT_TYPES,
    source_audit_declarations:constants.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:constants.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:constants.APPLICATION_FRESH_DEPENDENCIES,
    source_graph:constants.APPLICATION_SOURCE_GRAPH,compile_closure:constants.APPLICATION_COMPILE_CLOSURE,full_support_literals:constants.APPLICATION_SUPPORT_LITERALS,
    expected_new_modules:5,expected_new_builds:5,expected_first_replays:5,expected_full_endpoints:5,expected_explicit_arguments:59,
    expected_retained_modules:4,expected_retained_products:28,expected_installed_files_including_genuine_ledger:29,expected_fresh_products:35,expected_final_products:63,expected_imported_modules:2,
    retained_modules:constants.APPLICATION_ACCEPTED_MODULES,retained_accepted_keys:constants.APPLICATION_ACCEPTED_KEYS,retained_source_pins:constants.APPLICATION_ACCEPTED_SOURCES,
    retained_owner_pins:constants.APPLICATION_OWNER_PINS,owner_source_visibility:"ALL_OWNER_REGISTERED_CANONICAL_SOURCES_UNCHANGED_AT_IMMEDIATE_BASE",
    required_foundation_source:constants.FOUNDATION_SOURCE,required_foundation_products:constants.FOUNDATION_PRODUCTS,required_clock_source:constants.CLOCK_SOURCE,required_clock_products:constants.CLOCK_PRODUCTS,
    genuine_original239_historical_ledger:constants.ORIGINAL239_LEDGER,genuine_current257_baseline_ledger:constants.ORIGINAL257_LEDGER,current_acquisition_carrier:spec,compiler_observation_contract:spec.compiler_observation,
    old_original_provider_acquisitions:0,current_parent_acquisitions:1,separate_capsule_acquisitions:0,complete_parent_archive_retention_required:true,
    helper_blobs:helpers,protected_control_sha256:constants.CONTROL_PINS,protected_control_paths:constants.CONTROLS,
    source_assembly_indexes:constants.SOURCE_ASSEMBLY_INDEXES,source_peer_indexes:constants.SOURCE_PEER_INDEXES,canonical_verifier:constants.CANONICAL_VERIFIER,source_validator:constants.SOURCE_VALIDATOR,resource_limits:constants.RESOURCE_LIMITS,
    ledger_policy:"COPY_CURRENT257_RAW;RETAIN_TWO_NATIVE2_KEYS;ADD_ONLY_FIVE_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT",
    original_proof_reexecution_allowed:false,current_runtime_authority:{source_commit:null,run_id:null,job_id:null,receipt:null,keys:null,ready:false}
  };
  for(const key of Object.keys(m))ck("independently reconstructed manifest field: "+key,same(m[key],manifest[key]));
  ck("complete manifest has exactly59 fields and no current binding",Object.keys(manifest).length===59&&same(Object.keys(manifest).sort(),Object.keys(m).sort())&&manifest.base_commit===null&&manifest.current_runtime_authority.ready===false);
  ck("whole expected_manifest source returns every59 field",Object.keys(m).every(k=>pyfn(core,"expected_manifest").includes('"'+k+'":')));
  const modules=constants.APPLICATION_MODULES, endpoints=constants.APPLICATION_AUDITS;
  ck("five fresh identities fixed to the five reviewed theorem sources",same(modules.map(x=>constants.APPLICATION_BLOBS[x]),["15e214da28e9a557f919cde2f104b6cb99f9d033","44dd4841e51b088711318cb973336a81a4c92500","91c21b6357253517894d4d87632ff4f4421277b5","87c5369a17899b931720095896f35c74d5315b80","3753a046b6b026b2977f8872e71f89e8c2dc357c"]));
  ck("full13/9/10/17/10 argument interfaces total59",same(endpoints.map(e=>constants.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),[13,9,10,17,10])&&endpoints.reduce((s,e)=>s+constants.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e],0)===59);
  const sourceBoundaries=[];
  for(let i=0;i<modules.length;i++){
    const sr=constants.APPLICATION_SOURCE_INPUTS[i],ar=constants.APPLICATION_IMPORTED_AUDIT_INPUTS[i];
    const source=files[sr.path.slice(constants.APPLICATION_PACKET.length+1)],audit=files[ar.path.slice(constants.APPLICATION_PACKET.length+1)];
    const ep=endpoints[i],header=constants.APPLICATION_PUBLIC_TYPES[ep],example=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
    const imports=[...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    const prints=[...source.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1].startsWith("P196.")?x[1]:sr.module+"."+x[1]);
    ck("exact source and imported audit: "+modules[i],gitBlob(source)===sr.git_blob&&utf8(source).length===sr.bytes&&gitBlob(audit)===ar.git_blob&&utf8(audit).length===ar.bytes);
    ck("complete unambiguous source/example boundaries: "+modules[i],header===header.trimEnd()&&count(source,header+" := by")===1&&count(audit,example+" := by")===1&&same(ar.full_example_headers,[example])&&[...audit.matchAll(/^example\b/gm)].length===1);
    ck("full endpoint/result and imported arity: "+modules[i],sr.module===modules[i]&&ar.module===modules[i]&&same(ar.endpoints,[ep])&&same(ar.explicit_arguments,[constants.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[ep]])&&typeof constants.APPLICATION_RESULT_TYPES[ep]==="string"&&constants.APPLICATION_RESULT_TYPES[ep].length>0&&header.includes(constants.APPLICATION_RESULT_TYPES[ep]));
    ck("source-derived imports and source axiom audit: "+modules[i],same(imports,constants.APPLICATION_IMPORTS[modules[i]])&&same(prints,constants.APPLICATION_SOURCE_AUDITS[modules[i]])&&audit.includes("#print axioms "+ep));
    sourceBoundaries.push({module:modules[i],source:gitBlob(source),audit:gitBlob(audit),arguments:ar.explicit_arguments[0],delimiter:" := by"});
  }
  ck("exact graph distinguishes nine custody sources from seven compilation nodes",constants.APPLICATION_SOURCE_GRAPH.length===9&&new Set(constants.APPLICATION_SOURCE_GRAPH.map(x=>x.module)).size===9&&same(constants.APPLICATION_IMPORTED_MODULES,[constants.FOUNDATION,constants.CLOCK])&&same(constants.APPLICATION_COMPILE_CLOSURE,[constants.FOUNDATION,constants.CLOCK,...modules]));
  ck("fresh graph is topological and contains no native2 proof imports",modules.every((m,i)=>constants.APPLICATION_IMPORTS[m].every(d=>[constants.FOUNDATION,constants.CLOCK,...modules.slice(0,i)].includes(d)))&&modules.every(m=>same(constants.APPLICATION_FRESH_DEPENDENCIES[m],constants.APPLICATION_IMPORTS[m].filter(d=>modules.includes(d)))));
  ck("four preserved modules are Foundation/two accepted native2/Clock",same(constants.APPLICATION_ACCEPTED_MODULES,[constants.FOUNDATION,...constants.NATIVE2_RETAINED_MODULES,constants.CLOCK])&&new Set(constants.APPLICATION_ACCEPTED_MODULES).size===4);
  ck("actual retained and fresh product sets have28/35 disjoint paths",same(constants.APPLICATION_RETAINED_PRODUCT_PATHS,constants.APPLICATION_ACCEPTED_MODULES.flatMap(productPaths))&&same(constants.APPLICATION_FRESH_PRODUCT_PATHS,modules.flatMap(productPaths))&&new Set([...constants.APPLICATION_RETAINED_PRODUCT_PATHS,...constants.APPLICATION_FRESH_PRODUCT_PATHS]).size===63);
  const reg=registry[constants.APPLICATION_PROJECT];
  ck("complete registry owner selects five roots and all five full endpoints",same(Object.keys(registry),[constants.APPLICATION_PROJECT])&&same(reg.roots,modules)&&same(reg.modules,modules)&&same(reg.endpoints,endpoints)&&same(reg.endpoint_modules,Object.fromEntries(modules.map((m,i)=>[endpoints[i],m])))&&gitBlob(files["Registry.json"])===constants.REGISTRY_BLOB);


  const presence=JSON.parse(input.owner_presence_text);
  ck("exact full-path clean-base Clock-owner evidence",gitBlob(input.owner_presence_text)==="8e5e5964fbb06eca6ec91c66fe3d90fd87e60506");
  const owner=JSON.parse(authorityInput.clock_owner.body);
  const ownerPin=constants.APPLICATION_OWNER_PINS.find(r=>r.git_blob==="f3084b243543120b45b4df92bf8bffa17a2ccbee");
  const ownerModules=owner[ownerPin.project].modules;
  ck("full Clock owner remains18 modules with one selected retained object",gitBlob(authorityInput.clock_owner.body)===ownerPin.git_blob&&ownerModules.length===18&&same(ownerPin.modules,[constants.CLOCK])&&ownerModules.includes(constants.CLOCK));
  ck("current validation preserves every owner source",pyfn(core,"validate_checkout_sources").includes('for module in entry["modules"]:')&&pyfn(core,"validate_checkout_sources").includes('pins[source] = record(regular_bytes(root, source))'));
  ck("preflight compares every owner source with the actual base",preflight.includes('for module in entry["modules"]:')&&preflight.includes('assert git("rev-parse", base + ":" + path) == t.git_blob(current), path'));
  ck("corrected collector copies every owner source with exact owner pin",pyfn(collector,"preserve_current").includes('require(c.git_blob(raw) == pin["git_blob"]')&&pyfn(collector,"preserve_current").includes('names.update(c.source_path(module) for module in entry["modules"])'));
  const initialCollector=j.files.find(f=>f.name==="collect_evidence.py").stages.find(s=>s.label.includes("owner"));
  ck("owner-custody correction retained as a distinct source journal span",!!initialCollector&&initialCollector.after.includes('entry["modules"]')&&!initialCollector.before.includes('entry["modules"]'));
  ck("CORE owner correction changes only the selected collector pin after the completed CORE derivation",j.files.find(f=>f.name==="restore_inputs.py").stages.at(-1).before==='"collect_evidence.py": "ad9884d24372ca987906175bb4aa38759841d52b"'&&j.files.find(f=>f.name==="restore_inputs.py").stages.at(-1).after==='"collect_evidence.py": "48c0250af4c91e03fbf7dedf22b75c830f6a05aa"');
  const apiNames={};
  const defined=new Set([...Object.keys(constants),...[...core.matchAll(/^def\s+([A-Za-z_]\w*)\(/gm)].map(m=>m[1]),"record","parse_json","git_blob","source_path","build_paths","APPLICATION_SUCCESS","INTAKE_SCHEMA","AFTER_SCHEMA","ACCEPTANCE_SCHEMA"]);
  for(const name of ["preflight.py","run_imported_audits.py","collect_evidence.py","check.py"]){
    const refs=[...new Set([...files[name].matchAll(/\bt\.([A-Za-z_]\w*)/g)].map(m=>m[1]))].sort();
    apiNames[name]=refs;ck("all concrete companion CORE exports resolve: "+name,refs.every(r=>defined.has(r)),{references:refs});
  }
  ck("complete current CORE function inventory has25 functions",[...core.matchAll(/^def\s+([A-Za-z_]\w*)\(/gm)].length===25);
  ck("CORE and fetch load the same current original257 spec",core.includes('require(a.SPEC_RAW == g.a.SPEC_RAW,')&&fetch.includes('AUTHORITY_BLOB = "a319f805baa45694e76dbca7377aa03122dcf609"'));
  ck("strict compiler phases remain before-acquisition/before-installation/after-native",pyfn(core,"measured_compiler").includes('phase in ("before-acquisition", "before-installation", "after-native")')&&pyfn(core,"measured_compiler").includes('timeout=30, check=False')&&pyfn(core,"measured_compiler").includes('stdout=subprocess.PIPE, stderr=subprocess.PIPE'));
  const measured=pyfn(core,"measured_compiler");
  ck("both raw compiler streams precede exit and exact-string decisions",measured.indexOf('f._owned_file_write(tmp, stdout_name, stdout_raw)')<measured.indexOf('require(observation["returncode"] == 0')&&measured.indexOf('f._owned_file_write(tmp, stderr_name, stderr_raw)')<measured.indexOf('text == COMPILER_VERSION')&&measured.includes('"stderr_used_for_version": False'));
  ck("pre-acquisition compiler must precede all archive and view paths",pyfn(core,"check_compiler_before_acquisition").includes('for path in a.runtime_paths().values():')&&pyfn(core,"check_compiler_before_acquisition").includes('not path.exists() and not path.is_symlink()')&&pyfn(core,"check_compiler_before_acquisition").includes('measured_compiler(root, "before-acquisition")'));
  const fetchMain=fetch.slice(fetch.indexOf('def main('));
  ck("fetch validates strict raw compiler capture before the only archive request",fetchMain.indexOf('require_preacquisition_compiler(')>=0&&fetchMain.indexOf('require_preacquisition_compiler(')<fetchMain.indexOf('_archive_response('));
  ck("fetch has one selected endpoint and one credential-free object-store request",count(fetch,'_archive_response(token)')===2&&fetch.includes('SPEC["parent"]["artifact"]["archive_download_url"]')&&fetch.includes('urllib.request.Request(location, headers={"User-Agent": "p196-native5-data-intake"})')&&fetch.includes('urllib.request.build_opener(_NoRedirect())'));
  ck("saved provider and collector records replace new metadata requests",fetch.includes('def saved_provider_records():')&&fetch.includes('"fresh_provider_metadata_request_count": 0')&&fetch.includes('"old_provider_acquisitions": 0')&&!fetch.includes('/actions/runs/'));
  const install=pyfn(core,"install_exact");
  ck("installation requires the actual live in-process authority",install.startsWith('def install_exact(root, name, raw, authority):\n    a.require_live_authority(authority)')&&install.includes('raw == expected')&&install.includes('authority["products"].get(name)'));
  ck("installation path scope is only28 retained objects plus genuine ledger",install.includes('set(APPLICATION_RETAINED_PRODUCT_PATHS) | {LEDGER}')&&install.includes('os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW')&&install.includes('regular_bytes(root, name) == raw'));
  const prep=pyfn(core,"prepare_restore_admit");
  ck("one live authentication controls the restore invocation",count(prep,'a.authenticate_inputs(root, remaining)')===1&&prep.indexOf('a.authenticate_inputs(root, remaining)')<prep.indexOf('install_exact(root, name, raw, authority)')&&prep.includes('install = {**authority["products"], LEDGER: authority["ledger_raw"]}'));
  ck("preparation installs29 exact files and checks all four object keys",prep.includes('len(install) == 29 and len(authority["products"]) == 28')&&prep.includes('== APPLICATION_ACCEPTED_KEYS')&&prep.includes('regular_bytes(root, LEDGER) == authority["ledger_raw"]'));
  ck("fresh35 paths are absent both before and after restoration",count(prep,'c.require_fresh_products_absent(root)')===2);
  ck("restoration snapshots a new28-object epoch after installation",prep.indexOf('before = fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)')>prep.indexOf('install_exact(root, name, raw, authority)')&&prep.includes('"installed_dependency_fingerprints": before')&&prep.includes('"genuine_original257_ledger": record(authority["ledger_raw"])'));
  ck("restoration remains300 seconds and returns no acceptance",prep.includes('time.monotonic() - started <= 300')&&prep.includes('"acceptance_claimed": False')&&prep.includes('"FAILED_CLOSED_NO_NATIVE_ACCEPTANCE"'));
  const fingerprint=pyfn(core,"installed_file_fingerprint");
  ck("current fingerprints include raw identity and full inode/time epoch",['"bytes"','"sha256"','"device"','"inode"','"size"','"mtime_ns"','"ctime_ns"'].every(k=>fingerprint.includes(k))&&fingerprint.includes('c._stable(before) == c._stable(after)'));
  const intake=pyfn(core,"validate_intake");
  ck("intake is rechecked against fresh raw authority rather than granting authority",intake.includes('a.require_live_authority(authority)')&&intake.includes('intake["original_authority"] == authority["summary"]')&&intake.includes('intake["accepted_module_keys"] == authority["keys"] == APPLICATION_ACCEPTED_KEYS'));
  ck("all current28 raw bytes/stat fingerprints and four object keys are preserved",intake.includes('fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)')&&intake.includes('len(intake["installed_dependency_fingerprints"]) == 28')&&intake.includes('for name, data in authority["products"].items():')&&intake.includes('regular_bytes(root, name) == data'));
  ck("the complete preparation receipt is independently reconstructed",intake.includes('expected_preparation = {')&&intake.includes('parse_json(preparation_raw, "Complete current preparation") == expected_preparation'));


  const canonical=pyfn(core,"validate_current_canonical");
  ck("canonical report binds exact source/base/compiler/changed mode",['report["source_commit"] == os.environ["GITHUB_SHA"]','report["base"] == manifest["base_commit"]','report["mode"] == "changed"','report["toolchain"] == TOOLCHAIN','report["compiler_version"] == COMPILER_VERSION'].every(s=>canonical.includes(s)));
  ck("current canonical requests only five modules and one current audit owner",canonical.includes('report["requested_build_modules"] == sorted(APPLICATION_MODULES)')&&canonical.includes('report["requested_audit_projects"] == [APPLICATION_PROJECT]')&&canonical.includes('report["phases"]["build"]["selected_module_count"] == 5')&&canonical.includes('set(report["endpoint_audits"]) == {APPLICATION_PROJECT}'));
  ck("all four canonical phases and exact axiom allowance are required",canonical.includes('for phase in ("rules", "build", "kernel_replay", "axioms")')&&canonical.includes('report["allowed_axioms"] == sorted(AXIOMS)')&&canonical.includes('set(value) <= AXIOMS'));
  ck("five actual SAME-object FIRST keys are derived from current objects",canonical.includes('keys = {m: module_key(root, m) for m in APPLICATION_MODULES}')&&canonical.includes('replay["module_count"] == replay["requested_replay_count"] == 5')&&canonical.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0')&&canonical.includes('replay["accepted_module_keys"] == keys'));
  ck("genuine current257 ledger gains only the five actual new keys",canonical.includes('not set(parent["ledger"]) & set(APPLICATION_MODULES)')&&canonical.includes('ledger == {**parent["ledger"], **keys}'));
  ck("Foundation absence and both native2 keys plus Clock key survive",canonical.includes('FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger')&&canonical.includes('for module, key in NATIVE2_RETAINED_KEYS.items()')&&canonical.includes('ledger.get(CLOCK) == CLOCK_KEY'));
  ck("accepted old compilations are forbidden and final63 products are all measured",canonical.includes('if any(mentions(line, m) for m in APPLICATION_ACCEPTED_MODULES)')&&canonical.includes('require(unexpected == []')&&canonical.includes('len(final) == 63')&&canonical.includes('"displayed_build_log_may_be_truncated": True'));
  ck("same-object hashing preserves exact toolchain/olean/trace recipe",pyfn(core,"module_key")===pyfn(oldCore,"module_key"));
  const fullCheck=pyfn(core,"validate_full_imported");
  ck("complete full5/59 receipt keeps exact five inputs and zero old compilation/replay",fullCheck.includes('"ALL_FIVE_FULL_IMPORTED_EXAMPLES_PASSED"')&&fullCheck.includes('receipt["inputs"] == APPLICATION_IMPORTED_AUDIT_INPUTS')&&fullCheck.includes('receipt["full_example_count"] == 5')&&fullCheck.includes('receipt["accepted_input_compilations"] == receipt["kernel_replay_invocations"] == 0'));
  ck("final63 byte/stat identities and exact raw ledger are stable across full examples",fullCheck.includes('before == after == canonical["final_fingerprints"] and len(after) == 63')&&fullCheck.includes('receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"])'));
  ck("each imported source/command/endpoint/argument/log and return status is checked",['row["source"] == record(source)','row["source_git_blob"] == expected["git_blob"]','row["endpoints"] == expected["endpoints"]','row["explicit_arguments"] == expected["explicit_arguments"]','row["returncode"] == 0 and row["timeout"] is False','row["log"] == record(log)'].every(s=>fullCheck.includes(s)));
  ck("full import work permits only five lean files and five raw logs",fullCheck.includes('range(5)')&&fullCheck.includes('{path.name for path in work.iterdir()} == wanted')&&imported.includes('expected_files = {name for i in range(5)'));
  ck("each imported child is fully reaped with no residual owned process group",['cleanup["parent_reaped"] is True','cleanup["group_absent"] is True','cleanup["output_pipe_complete"] is True','not cleanup.get("unexpected_residual_group", False)','cleanup["pgid"] == cleanup["pid"]'].every(s=>fullCheck.includes(s)));
  ck("unchanged reviewed imported child cleanup functions",["save_receipt","group_exists"].every(n=>pyfn(imported,n)===pyfn(oldFiles["run_imported_audits.py"],n))&&pyfn(imported,"stop_group").split("\nsave_receipt()\n")[0]===pyfn(oldFiles["run_imported_audits.py"],"stop_group").split("\nsave_receipt()\n")[0]);
  ck("imported process limits remain60 perfile/900 overall/one thread",imported.includes('process.communicate(timeout=min(60, remaining))')&&imported.includes('audit_deadline = time.monotonic() + 900')&&imported.includes('os.environ["LEAN_NUM_THREADS"] == "1"')&&imported.includes('start_new_session=True'));
  ck("imported Lean commands have no object-output options",imported.includes('command = ["lake", "env", "lean", str(local)]')&&!/command\s*=\s*\[[^\]]*"(?:-o|-i|--run)"/.test(imported));
  ck("all63 current fingerprints and raw ledger are measured both before and after imports",imported.includes('before = {p: t.installed_file_fingerprint(root, p) for p in products}')&&imported.includes('after = {p: t.installed_file_fingerprint(root, p) for p in products}')&&imported.includes('assert after == before and ledger_after == ledger_before'));
  const finish=pyfn(core,"finish_after_and_check");
  ck("final checking obtains fresh whole-parent live authority",count(finish,'a.authenticate_inputs(root, remaining)')===1&&finish.indexOf('a.authenticate_inputs(root, remaining)')<finish.indexOf('validate_intake(root, tmp, manifest_raw, manifest, authority)'));
  ck("three raw compiler phase records are verified at completion",finish.includes('measured_compiler(root, "after-native")')&&finish.includes('for phase in ("before-acquisition", "before-installation", "after-native")'));
  ck("completion validates intake/canonical/imported guards before acceptance write",finish.indexOf('validate_intake(')<finish.indexOf('acceptance_pin = write_receipt')&&finish.indexOf('validate_current_canonical(')<finish.indexOf('acceptance_pin = write_receipt')&&finish.indexOf('validate_full_imported(')<finish.indexOf('acceptance_pin = write_receipt'));
  ck("current28 epoch is preserved separately from final63",finish.includes('old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 28')&&finish.includes('"all63_product_fingerprints_after": canonical["final_fingerprints"]'));
  ck("acceptance records actual old/new counts and current ledger provenance",['"new_builds": 5','"first_same_object_replays": 5','"full_source_audits": 5','"full_imported_examples": 5','"explicit_arguments": 59','"retained_accepted_keys": authority["keys"]','"genuine_original257_ledger": record(authority["ledger_raw"])','"current_ledger": record(canonical["ledger_raw"])'].every(s=>finish.includes(s)));
  ck("failed completion preserves a nonacceptance failure receipt",finish.includes('"p196-native5-final-check-failure-v1"')&&finish.includes('write_receipt(failure_path, failure)')&&finish.includes('"acceptance_claimed": False'));
  ck("compact acceptance remains bounded and does not replace full raw files",finish.includes('acceptance_pin = write_receipt(acceptance_path, result)')&&finish.includes('len(text.encode("utf-8")) < 200000'));
  const intakeKeys=dictKeys(prep,"intake").keys,afterKeys=dictKeys(finish,"after").keys,acceptanceKeys=dictKeys(finish,"result").keys;
  const intakeRefs=[...new Set([...core.matchAll(/\bintake\["([^"]+)"\]/g)].map(m=>m[1]))];
  ck("all current intake field consumers resolve to its full constructor",intakeRefs.every(k=>intakeKeys.includes(k)),{constructor_fields:intakeKeys.length,referenced_fields:intakeRefs.length});
  const manifestRefs=[...new Set(["preflight.py","run_imported_audits.py","collect_evidence.py","check.py","restore_inputs.py"].flatMap(n=>[...files[n].matchAll(/\bmanifest\["([^"]+)"\]/g)].map(m=>m[1])))];
  ck("all literal current manifest accesses resolve to59-field contract",manifestRefs.every(k=>Object.hasOwn(manifest,k)),{referenced_fields:manifestRefs.length});
  const collectMain=pyfn(collector,"main"),archiveFn=pyfn(collector,"preserve_archive"),counterFn=pyfn(collector,"preserve_acquisition_accounting");
  ck("small acquisition receipt precedes all bounded archive work",collectMain.indexOf('("acquisition_accounting", preserve_acquisition_accounting)')<collectMain.indexOf('("whole_original_archive", preserve_archive)')&&collector.includes("CURRENT_ACQUISITIONS = None"));
  ck("measured-or-unknown single acquisition counter is preserved honestly",counterFn.includes('type(count) is int and count in (0, 1)')&&counterFn.includes('FILES[name] = c.record(raw)')&&collectMain.includes('"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None')&&collectMain.includes('"current_parent_acquisition_upper_bound": 1'));
  ck("all three compiler raw streams are copied before archive hashing",collectMain.indexOf('("raw_compiler_observations", preserve_compiler_observations)')<collectMain.indexOf('("whole_original_archive", preserve_archive)')&&pyfn(collector,"preserve_compiler_observations").includes('(".stdout", ".stderr", ".json")'));
  ck("whole archive custody is linked before potentially failing full-file hashing",archiveFn.indexOf('target = link_before_hash(archive, name)')<archiveFn.indexOf('identity = a.archive_identity(target, remaining)')&&archiveFn.includes('os.link(source, target, follow_symlinks=False)'));
  ck("archive fallback is explicitly unverified until measured identity passes",archiveFn.includes('"UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY"')&&archiveFn.includes('"measured_sha256": None')&&archiveFn.includes('UNVERIFIED.pop(diagnostic_name)'));
  ck("complete partial archive can be promoted only after full expected bytes/SHA",archiveFn.includes('target = link_before_hash(partial, name)')&&archiveFn.includes('complete = size == CARRIER["parent"]["artifact"]["bytes"] and sha.hexdigest() == CARRIER["parent"]["artifact"]["sha256"]')&&archiveFn.includes('promote(target, name, identity, complete)'));
  ck("collector preserves the one whole original257 ZIP and explicit three raw views",collectMain.includes('"original257_complete_zip_retained": ARCHIVE_COMPLETE')&&collectMain.includes('"selected_raw_views": ["original257-raw/", "selected-foundation/", "selected-clock/"]')&&archiveFn.includes('output_path("original/original257.zip")'));
  ck("collector distinguishes incomplete raw custody from native acceptance",collectMain.includes('"native_acceptance_claimed_by_collector": False')&&collectMain.includes('"raw_json_reserialized": False')&&collectMain.includes('actual == set(FILES) | set(UNVERIFIED) | {"artifact-bindings.json"}')&&collectMain.includes('if ERRORS:\n        raise SystemExit(1)'));
  ck("collector captures all28 retained/35 fresh products and current failure receipts",pyfn(collector,"preserve_current").includes('for module in [*t.APPLICATION_ACCEPTED_MODULES, *t.APPLICATION_MODULES]:')&&pyfn(collector,"preserve_current").includes('names.update(c.build_paths(module))')&&pyfn(collector,"preserve_current").includes('"-check-failure.json"'));


  ck("exact eight-path activation is checked against actual head and sole parent",preflight.includes('assert git("rev-list", "--parents", "-n", "1", "HEAD").split() == [head, base]')&&preflight.includes('assert len(exact_paths) == 8')&&preflight.includes('assert changed == exact_paths, sorted(changed ^ exact_paths)'));
  ck("five canonical sources, registry and active workflow must be absent at base",preflight.includes('for path in fresh_paths | {manifest["workflow_path"]}:')&&preflight.includes('["git", "cat-file", "-e", base + ":" + path]')&&preflight.includes('== "A", path'));
  ck("only manifest base literal changes from the inactive base",preflight.includes('comparison["base_commit"] = None')&&preflight.includes('assert old_manifest == comparison and old_manifest["base_commit"] is None'));
  ck("all four old canonical sources and three registry owners remain byte-exact",preflight.includes('for module, pin in t.APPLICATION_ACCEPTED_SOURCES.items():')&&preflight.includes('assert git("rev-parse", base + ":" + path) == pin["git_blob"], module')&&preflight.includes('assert git("rev-parse", base + ":" + pin["path"]) == pin["git_blob"]'));
  ck("single attempt and active/inactive workflow equality precede intake",preflight.includes('assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&preflight.includes('t.regular_bytes(root, manifest["workflow_path"]) == t.regular_bytes(packet, "workflow.yml")'));
  const wfPins=JSON.parse(workflow.match(/pins = (\{[\s\S]*?\n          \})/)[1]);
  ck("workflow pins all24 current control/helpers",Object.keys(wfPins).length===24&&wfPins["restore_inputs.py"]===selected.core&&same(Object.fromEntries(Object.entries(wfPins).filter(([n])=>n!=="restore_inputs.py")),helpers));
  ck("workflow and source gate enforce the complete manifest",workflow.includes('assert manifest == t.expected_manifest(pins["restore_inputs.py"], manifest["base_commit"])')&&workflow.includes('assert manifest["helper_blobs"] == {name: pin for name, pin in pins.items()'));
  ck("workflow full source roots retain all owner-listed sources",workflow.includes("            /lean/\n")&&workflow.includes("            /tools/\n")&&workflow.includes("            **/AGENTS.md\n")&&workflow.includes("sparse-checkout-cone-mode: false")&&workflow.includes("fetch-depth: 2"));
  const order=["/preflight.py","/restore_inputs.py check_compiler","/fetch_original257.py","/restore_inputs.py prepare_restore_admit","python3 -B tools/verify.py --changed","/run_imported_audits.py","/check.py","/collect_evidence.py"];
  const positions=order.map(x=>workflow.indexOf(x));
  ck("source gate/compiler/intake/restore/canonical/imported/final/collector order",positions.every((p,i)=>p>=0&&(i===0||p>positions[i-1])));
  ck("one current257 intake and no old carrier downloader launch",count(workflow,"/fetch_original257.py\n")===1&&!/python3[^\n]*\/(?:fetch_original255|fetch_foundation_parent)\.py/.test(workflow));
  ck("canonical verifier and changed-base CLI remain exact",workflow.includes('timeout 1800 python3 -B tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/'+constants.APPLICATION_RUNTIME+'-verification.json"')&&!workflow.includes("--allow")&&!workflow.includes("--skip"));
  ck("native1800/restore300/import900/file60/memory8GiB/serial1 stay exact",same(constants.RESOURCE_LIMITS,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1})&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&workflow.includes('KERNEL_REPLAY_BATCH_SIZE: "1"')&&workflow.includes('ulimit -v 8388608')&&workflow.includes('ulimit -t 1800')&&workflow.includes('timeout 900 python3')&&workflow.includes('timeout-minutes: 60'));
  ck("collector and upload run on failure with hidden originals included",count(workflow,"if: always()")===2&&workflow.includes("include-hidden-files: true")&&workflow.includes("compression-level: 0")&&workflow.includes("if-no-files-found: error"));
  const expectedActivation=modules.map((module,i)=>({path:sourcePath(module),git_blob:constants.APPLICATION_BLOBS[module],change:"ADD"})).concat([
    {path:"lean/registry.d/"+constants.APPLICATION_PROJECT+".json",git_blob:constants.REGISTRY_BLOB,change:"ADD"},
    {path:constants.APPLICATION_PACKET+"/candidate-inputs.json",git_blob:null,template_git_blob:selected.manifest,change:"MODIFY_ONLY_BASE_COMMIT"},
    {path:constants.APPLICATION_WORKFLOW,git_blob:selected.workflow,change:"ADD_EXACT_PACKET_WORKFLOW"}]);
  ck("publication includes all five canonical sources, registry, one binding and exact workflow",same(pub.activation,expectedActivation)&&pub.activation_count===8);
  ck("every publication file has exact current packet path",Object.entries(pub.files).every(([name,p])=>p.path===constants.APPLICATION_PACKET+"/"+name));
  const inheritedNames=["regular_bytes","validate_packet_sources","write_receipt","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules"];
  ck("eight unchanged CORE utility/protection bodies are literal c15",inheritedNames.every(n=>pyfn(core,n)===pyfn(oldCore,n)),{functions:inheritedNames});
  const derivations=[];
  for(const [label,d] of Object.entries(j.additional_function_literal_derivations)){
    let cur=d.before,ok=true;
    for(const s of d.stages){
      ok=ok&&cur.slice(s.offset,s.offset+s.before.length)===s.before;
      cur=cur.slice(0,s.offset)+s.after+cur.slice(s.offset+s.before.length);
    }
    ok=ok&&cur===d.after;
    for(const s of [...d.stages].reverse())cur=cur.slice(0,s.offset)+s.before+cur.slice(s.offset+s.after.length);
    ok=ok&&cur===d.before;
    const fn=label==="canonical"?"validate_current_canonical":"validate_full_imported";
    ok=ok&&d.before===pyfn(oldCore,fn)&&d.after===pyfn(core,fn);
    ck("extra bounded full-function derivation: "+label,ok,{stages:d.stages.length});
    derivations.push({function:fn,stages:d.stages.length,pass:ok});
  }
  const historical=j.historical_constructor_correspondence;
  ck("journal carries exact original c15 constructor authority and source-context-only correspondence",historical.original_core==="c15cbae3b1dbc95309466fcd696602a4510fb7ef"&&historical.before.replaceAll(historical.exact_replacement.before,historical.exact_replacement.after)===historical.after&&count(historical.before,historical.exact_replacement.before)===2&&reader.includes(historical.function));
  const closureSources=new Set([...modules,...constants.APPLICATION_ACCEPTED_MODULES,...ownerModules].map(sourcePath));
  const paths=new Set([...Object.keys(pub.files).map(n=>constants.APPLICATION_PACKET+"/"+n),...closureSources,...constants.APPLICATION_OWNER_PINS.map(x=>x.path),...constants.CONTROLS,constants.APPLICATION_WORKFLOW,"lean/registry.d/"+constants.APPLICATION_PROJECT+".json",".github/workflows/verify.yml","AGENTS.md"]);
  const sparse=workflow.split("sparse-checkout: |\n")[1].split("      - name:")[0].split("\n").map(x=>x.trim()).filter(Boolean);
  const covered=path=>sparse.some(pattern=>pattern==="**/AGENTS.md"?path.endsWith("/AGENTS.md")||path==="AGENTS.md":pattern.endsWith("/")?path.startsWith(pattern.slice(1)):path===pattern.replace(/^\//,""));
  ck("all explicit current runtime/source/control routes fit the seven sparse patterns",sparse.length===7&&[...paths].every(covered),{explicit_paths:paths.size,canonical_sources:closureSources.size,owner_additional_sources:ownerModules.filter(x=>x!==constants.CLOCK).length});
  ck("source-only unbound status is explicit without runtime acceptance",manifest.base_commit===null&&manifest.current_runtime_authority.ready===false&&pub.runtime_authority.ready===false&&pub.clean_base_requirements.base_commit===null);
  const authorPinsOK=gitBlob(input.author_verifier_text)==="c3b8220b74605d1a902e8a7119efbde49360cb24"&&gitBlob(input.author_input_text)==="34d75a83632da15ea62af82c7f3b2cfba0cc0787"&&gitBlob(input.author_checks_text)==="95701d4e16a95d3489a956221ac70d576194d9af";
  ck("exact final author executable/full input/check identities",authorPinsOK);
  if(!authorPinsOK)throw Error("Author pin mismatch; no unpinned executable is evaluated");
  const authorInput=JSON.parse(input.author_input_text);
  ck("author input uses the same complete journal and publication inventory",same(authorInput.inverse,j)&&same(authorInput.inventory,pub));
  for(const [module,body] of Object.entries(authorInput.accepted_source_bodies)){
    const g=constants.APPLICATION_SOURCE_GRAPH.find(r=>r.module===module);
    const imports=[...body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
    ck("actual retained source/import bytes: "+module,!!g&&gitBlob(body)===g.git_blob&&utf8(body).length===g.bytes&&same(imports,g.imports));
  }
  ck("all four retained source bodies are supplied without imported native2 replay scope",same(Object.keys(authorInput.accepted_source_bodies).sort(),constants.APPLICATION_ACCEPTED_MODULES.slice().sort()));
  ck("the full support declaration is literal in the bound source bodies",constants.APPLICATION_SUPPORT_LITERALS.every(r=>r.matching_source_modules.some(m=>authorInput.accepted_source_bodies[m]?.includes(r.full_literal)||files[constants.APPLICATION_SOURCE_INPUTS.find(x=>x.module===m)?.path.slice(constants.APPLICATION_PACKET.length+1)]?.includes(r.full_literal))));
  ck("full-path original owner presence covers all18 exact modules",presence.source_count===18&&same(presence.rows.map(r=>r.module).sort(),ownerModules.slice().sort())&&presence.rows.every(r=>r.path===sourcePath(r.module)&&r.mode==="100644"&&r.type==="blob")&&presence.rows.find(r=>r.module===constants.CLOCK).sha===constants.CLOCK_SOURCE.git_blob);
  ck("historical raw Clock authorities match independently held reader context",authorInput.historical239.canonical_raw===authorityInput.raw239_report.body&&authorInput.historical239.full_imported_raw===authorityInput.raw239_imported.body);
  ck("original257 observation remains accepted historical evidence with full raw bodies pending live intake",authorInput.original257.accepted==="22c6f9859306878a0802c61258136ce7921bcadd"&&authorInput.original257.full_raw_receipts_are_locally_materialized===false);
  const authorResult=new Function(input.author_verifier_text+"\nreturn verifyNative5Source;")()(authorInput);
  ck("complete final author458 verifier reproduced byte-exactly",JSON.stringify(authorResult,null,2)+"\n"===input.author_checks_text,{entrypoint:"verifyNative5Source"});

  return {
    schema:"p196-native5-whole-host-independent-source-review-v1",
    status:checks.every(x=>x.pass)?"PASS":"FAIL",
    check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),
    selected,scope:{packet:constants.APPLICATION_PACKET,runtime_files:26,unchanged_source_audit_copies:10,total_files:36,
      fresh_modules:5,first_replays:5,full_examples:5,explicit_arguments:59,
      retained_modules:4,retained_products:28,fresh_products:35,final_products:63,
      actual_imported_accepted_modules:2,manifest_fields:59,current_core_functions:25,
      full_file_stages:stageCount,full_file_positions:stageCount,activation_paths:8},
    inverse:inversion,additional_derivations:derivations,source_boundaries:sourceBoundaries,
    interfaces:{core_exports:apiNames,intake_fields:intakeKeys,after_fields:afterKeys,acceptance_fields:acceptanceKeys,manifest_references:manifestRefs},
    current_paths:[...paths].sort(),sparse_patterns:sparse,
    held_reader_component:{index:"f094d32ab5d83cd708dc3bd2bfb4189ef14354c0",checks:component.check_count,status:component.status},
    qualifications:[
      "Source/interface/inverse review only; no Python, Lean, canonical verifier, provider endpoint, artifact acquisition, ref or workflow was executed.",
      "The current257 full raw acceptance, intake, after, report, audit and compiler bodies remain artifact-only and must be authenticated by the one future live intake; compact original257 log evidence is not substituted for them.",
      "Historical object timestamps stay historical. The new installation establishes its own28-product epoch, checked again with the final63-product epoch.",
      "The genuine10474-byte current257 ledger retains both accepted native2 keys and the Clock key; Foundation's accepted object remains genuinely absent from the ledger; only five actual new FIRST keys may be added.",
      "The owner-source custody defect in ad988 was corrected in48c025; all17 additional Clock-owner canonical sources are preserved without adding objects or builds.",
      "No fresh source theorem is re-proved by this source review and no runtime or performance claim is made."
    ]
  };
}
