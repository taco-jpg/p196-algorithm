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

function reviewNative5AuthoritySource(I) {
 const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sort=a=>[...a].sort(),sets=(a,b)=>same(sort(a),sort(b));
 const check=(name,pass,detail=null)=>rows.push({name,pass:!!pass,detail});
 const rec=b=>({bytes:utf8(b).length,computed_git_blob:gitBlob(b),sha256:sha256Text(b)});
 const F=Object.fromEntries(I.current.map(x=>[x.name,x])),P=Object.fromEntries(I.original257.files.map(x=>[x.name,x]));
 for(const f of [...I.current,...I.original257.files])check("exact held body "+f.name,gitBlob(f.body)===f.git_blob&&utf8(f.body).length===f.bytes);
 function constants(body){const m=body.match(/_DATA = json\.loads\(r'''([\s\S]*)'''\)\nglobals\(\)\.update\(_DATA\)/);if(!m)throw Error("constants wrapper");return JSON.parse(m[1]);}
 const C=constants(F["target_constants.py"].body),O=constants(P["target_constants.py"].body),S=JSON.parse(F["original257-spec.json"].body);
 const reader=F["original257_authority.py"].body,inputs=F["native5_inputs.py"].body,oldcore=P["restore_inputs.py"].body;

 const expected=[
 ["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile","15e214da28e9a557f919cde2f104b6cb99f9d033",13],
 ["P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile","44dd4841e51b088711318cb973336a81a4c92500",9],
 ["P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut","91c21b6357253517894d4d87632ff4f4421277b5",10],
 ["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile","87c5369a17899b931720095896f35c74d5315b80",17],
 ["P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile","3753a046b6b026b2977f8872e71f89e8c2dc357c",10]];
 check("exact five ordered sources",same(C.APPLICATION_MODULES,expected.map(x=>x[0]))&&expected.every(([m,p])=>C.APPLICATION_BLOBS[m]===p));
 const arities=C.APPLICATION_AUDITS.map(e=>C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]);
 check("five full statements59 arguments",C.APPLICATION_AUDITS.length===5&&same(arities,[13,9,10,17,10])&&arities.reduce((a,b)=>a+b,0)===59);
 check("four retained modules",same(C.APPLICATION_ACCEPTED_MODULES,[C.FOUNDATION,...O.APPLICATION_MODULES,C.CLOCK]));
 const paths=m=>{const p=m.replaceAll(".","/");return [".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(x=>"lean/.lake/build/lib/lean/"+p+x).concat([".c",".c.hash"].map(x=>"lean/.lake/build/ir/"+p+x));};
 check("28 old35 new63 total paths",same(C.APPLICATION_RETAINED_PRODUCT_PATHS,C.APPLICATION_ACCEPTED_MODULES.flatMap(paths))&&same(C.APPLICATION_FRESH_PRODUCT_PATHS,C.APPLICATION_MODULES.flatMap(paths))&&C.APPLICATION_RETAINED_PRODUCT_PATHS.length===28&&C.APPLICATION_FRESH_PRODUCT_PATHS.length===35&&new Set([...C.APPLICATION_RETAINED_PRODUCT_PATHS,...C.APPLICATION_FRESH_PRODUCT_PATHS]).size===63);

 const G=Object.fromEntries(C.APPLICATION_SOURCE_GRAPH.map(x=>[x.module,x])),closure=new Set();
 function visit(m){if(closure.has(m))return;closure.add(m);for(const d of G[m].imports)if(d!=="Std")visit(d);}
 C.APPLICATION_MODULES.forEach(visit);
 check("nine custody nodes seven compilation nodes",Object.keys(G).length===9&&sets(Object.keys(G),[...C.APPLICATION_ACCEPTED_MODULES,...C.APPLICATION_MODULES])&&sets(closure,[C.FOUNDATION,C.CLOCK,...C.APPLICATION_MODULES])&&!C.NATIVE2_RETAINED_MODULES.some(x=>closure.has(x)));
 check("only Foundation and Clock old imports",same(C.APPLICATION_IMPORTED_MODULES,[C.FOUNDATION,C.CLOCK]));
 check("nonempty normalized complete headers and results",C.APPLICATION_AUDITS.every(e=>typeof C.APPLICATION_PUBLIC_TYPES[e]==="string"&&C.APPLICATION_PUBLIC_TYPES[e]===C.APPLICATION_PUBLIC_TYPES[e].trimEnd()&&C.APPLICATION_PUBLIC_TYPES[e].length>20&&typeof C.APPLICATION_RESULT_TYPES[e]==="string"&&C.APPLICATION_RESULT_TYPES[e].length>0));
 check("five imported rows preserve order and arities",C.APPLICATION_IMPORTED_AUDIT_INPUTS.length===5&&same(C.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.endpoints),C.APPLICATION_AUDITS)&&same(C.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.explicit_arguments),arities));
 const owner=Object.values(JSON.parse(I.clock_owner.body))[0],central=JSON.parse(I.central_owner.body);
 check("complete Clock registry exact",gitBlob(I.clock_owner.body)==="f3084b243543120b45b4df92bf8bffa17a2ccbee"&&owner.modules.length===18&&sets(owner.modules,owner.roots)&&owner.modules.includes(C.CLOCK));
 check("central Foundation owner exact",gitBlob(I.central_owner.body)==="47438c0ba613448b9180b9e8dd20017d7324a369"&&central.projects.Orbit196Basics.roots.includes(C.FOUNDATION));
 check("actual257 exact provider",S.parent.source_commit==="a5fa58692cafa02bcfcfb319c3ac948f7f37d6a4"&&S.parent.base_commit==="56d85cbdcc0996d0f8292c7be9ee035c3b363093"&&S.parent.run_id===51960791595&&S.parent.job_id===160653351296&&S.parent.run_attempt===1&&S.parent.artifact.id===17917555409&&S.parent.artifact.bytes===1910172905&&S.parent.artifact.sha256==="380dc451901e27ad1f1e08780624bf78a848c10734a3913d97a658467fe32f21");
 check("future current provider remains unbound",Object.entries(S.current_native5).every(([k,v])=>k==="ready"?v===false:v===null));

 check("exact257 binding97 payloads98 files",same(S.parent.binding,Object.fromEntries(["bytes","computed_git_blob","sha256"].map(k=>[k,I.boundary.known_current257_binding[k]])))&&S.parent.expected_payloads===97&&S.parent.expected_total_files===98&&same(S.parent.expected_missing,[])&&same(S.parent.custody_errors,[]));
 check("genuine current257 ledger10474",C.ORIGINAL257_LEDGER.bytes===10474&&C.ORIGINAL257_LEDGER.computed_git_blob==="cc449b5bd54d248bc7df4c6f8381be1e27768321"&&C.ORIGINAL257_LEDGER.sha256==="a08c96e7d9a0d732719e3f118c2045590b77bf2e3997ce5dc8040bba38331fd1");
 const oldManifest=JSON.parse(P["candidate-inputs.json"].body);oldManifest.base_commit=S.parent.base_commit;
 check("all54 historical manifest fields preserved",same(S.original257.expected_manifest,oldManifest)&&Object.keys(oldManifest).length===54);
 for(const [path,pin] of Object.entries(S.legacy_sources)){const f=P[path.replace(/^legacy_native2\//,"")];check("immutable helper "+path,!!f&&same(rec(f.body),pin));}
 check("eleven helpers use distinct historical namespace",Object.keys(S.legacy_sources).length===11&&reader.includes('old_a, old_c, old_t, old_f = legacy.a, legacy.c, legacy.t, legacy.original251'));
 check("nested255 and251 local provenance",S.archive_chain.length===2&&S.archive_chain[0].member==="original/original255.zip"&&S.archive_chain[1].member==="original/original251.zip"&&S.original239_prefix==="original/original247/original/original239/"&&!reader.includes("urlopen(")&&!reader.includes("subprocess")&&!reader.includes("legacy.main(")&&!reader.includes("old_f.main("));
 check("historical compiler three exact phases",same(S.original257.compiler_phases,["before-acquisition","before-installation","after-native"])&&reader.includes('compiler = historical_compiler_records(data)')&&reader.includes('and row["returncode"] == 0')&&reader.includes('stdout.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION')&&reader.includes('and row["source_commit"] == SPEC["parent"]["source_commit"]'));
 check("whole257 hash and exact complete inventory",reader.includes('identity = archive_identity(archive, remaining)')&&reader.includes('members = zip_members(z, 98, remaining)')&&reader.includes('set(members) == set(binding["files"]) | {"artifact-bindings.json"}')&&reader.includes('len(small) == 96')&&reader.includes('actual == set(data) and len(data) == 97'));

 check("all96 small members authenticated",reader.includes('data[name] = read_small_member(z, members, name, binding["files"][name], remaining)')&&reader.includes('c.check_record(raw, pin, name)')&&reader.includes('c.regular_bytes(view, name, len(raw)) == raw'));
 check("nested255 checked while copied and re-read",reader.includes('nested = extract_nested(')&&reader.includes('nested = legacy.carrier_archive_identity(paths["retained255_zip_name"], remaining)')&&reader.includes('old_a._identity_pin(nested_pin, "Bound255")'));
 check("raw view rejects extra files and symlinks",reader.includes('require(not path.is_symlink(), "Redirected original257 view")')&&reader.includes('actual == set(data) and len(data) == 97'));
 check("nine Clock raw members selected from nested239",reader.includes('len(names) == len(set(names)) == 9')&&reader.includes('outer["files"][SPEC["original239_prefix"] + name]')&&reader.includes('read_small_member(z, members, SPEC["original239_prefix"] + name')&&reader.includes('actual == set(names)'));
 check("held raw239 report identity",gitBlob(I.raw239_report.body)==="a30724860f17b056743485e02943c2986f4a894a");
 check("held raw239 full imported identity",gitBlob(I.raw239_imported.body)==="f39eb381bcf1eb797dac5371f6213021b762a499");
 const r=JSON.parse(I.raw239_report.body),full=JSON.parse(I.raw239_imported.body);
 check("actual old Clock source and key",r.phases.kernel_replay.accepted_module_keys[C.CLOCK]===C.CLOCK_KEY&&C.CLOCK_KEY==="6e6e2836c59bbdb843e6f3efbded3e21941f7a037fb953e5f9c504350b76c5d9"&&r.source_modules_sha256[C.CLOCK]===C.CLOCK_SOURCE.sha256);
 const clockRows=full.results.filter(x=>x.module===C.CLOCK),clockInputs=full.inputs.filter(x=>x.module===C.CLOCK);
 check("exact historical Clock schema preserved",clockRows.length===1&&same(S.clock.acceptance_authority.full_imported_result,clockRows[0])&&same(S.clock.acceptance_authority.full_imported_input,clockInputs[0])&&!("timeout" in clockRows[0])&&!("cleanup" in clockRows[0])&&sets(Object.keys(clockRows[0].source),["bytes","sha256"])&&sets(Object.keys(clockRows[0].log),["bytes","sha256"]));
 for(const p of C.CLOCK_PRODUCTS)check("historical Clock product "+p.path,full.all441_product_fingerprints_before[p.path].bytes===p.bytes&&full.all441_product_fingerprints_before[p.path].sha256===p.sha256&&full.all441_product_fingerprints_after[p.path].bytes===p.bytes&&full.all441_product_fingerprints_after[p.path].sha256===p.sha256);
 check("Clock seven objects994860 bytes",C.CLOCK_PRODUCTS.length===7&&C.CLOCK_PRODUCTS.reduce((a,p)=>a+p.bytes,0)===994860&&reader.includes('sum(map(len, products.values())) == 994860'));

 check("historical timestamp integers remain Python exact ints",reader.includes('type(pin[k]) is int for k in ("bytes", "device", "inode", "size", "mtime_ns", "ctime_ns")')&&reader.includes('historical_stats_are_not_current_installation_stats'));
 check("both native2 actual keys bound",same(S.original257.new_module_keys,C.NATIVE2_RETAINED_KEYS)&&reader.includes('and replay["accepted_module_keys"] == keys')&&reader.includes('and ledger == {**foundation["ledger"], **keys}'));
 check("current ledger never replaced by old239 ledger",reader.includes('"ledger_raw": parent["ledger_raw"]')&&reader.includes('c.check_record(parent["ledger_raw"], t.ORIGINAL257_LEDGER')&&reader.includes('"current_original239_ledger_replacement_forbidden": True'));
 check("Foundation absent and Clock present",reader.includes('and t.FOUNDATION not in ledger and ledger.get(t.CLOCK) == t.CLOCK_KEY')&&reader.includes('and not set(t.APPLICATION_MODULES) & set(ledger)'));
 check("all21 actual bytes join original audit epoch",reader.includes('before21 == final21 and set(final21) == set(products)')&&reader.includes('validate_historical_fingerprint(final21[name], raw, name)')&&reader.includes('{name: final21[name] for name in before7} == before7'));
 const oldConstructor=pyfn(oldcore,"finish_after_and_check"),newConstructor=pyfn(reader,"reconstruct_original_receipts");
 for(const n of ["after","result"]){const a=dictKeys(oldConstructor,n),b=dictKeys(newConstructor,n),normalized=a.body.replace(/^ {4}/gm,"").replace('os.environ["GITHUB_SHA"]','SPEC["parent"]["source_commit"]');check("full original "+n+" constructor exact",normalized===b.body&&same(a.keys,b.keys),{fields:b.keys.length});}
 check("complete raw receipts compared, never written",reader.includes('c.parse_json(after_raw, "Complete original257 after") == expected_after')&&reader.includes('c.parse_json(acceptance_raw, "Complete original257 acceptance") == expected_acceptance')&&!/\.(?:write|write_bytes|write_text)\s*\(/.test(newConstructor));
 check("selection only prepares raw DATA",pyfn(reader,"prepare_raw_views").includes('"acceptance_claimed": False')&&!pyfn(reader,"prepare_raw_views").includes("_live_authority"));
 check("only full authentication mints live token",reader.includes('_LIVE_AUTHORITY = object()')&&pyfn(reader,"authenticate_inputs").includes('"_live_authority": _LIVE_AUTHORITY')&&pyfn(reader,"require_live_authority").includes('authority.get("_live_authority") is _LIVE_AUTHORITY'));
 check("live authority exact28 andfour keys",reader.includes('set(products) == set(t.APPLICATION_RETAINED_PRODUCT_PATHS) and len(products) == 28')&&reader.includes('keys == t.APPLICATION_ACCEPTED_KEYS and len(keys) == 4'));
 check("historical globals and environment unmodified",!reader.includes('old_t.APPLICATION_MODULES =')&&!reader.includes('os.environ["GITHUB_SHA"] =')&&!reader.includes("lake build"));

 const presence=JSON.parse(I.root_base_presence.body);
 check("root immutable clean258 presence record",gitBlob(I.root_base_presence.body)==="984f2fb31c83218cfda9ae4be52696e95069e364"&&presence.status==="ALL18_SOURCES_PRESENT"&&presence.base==="ab5b27f464924686385b834622705425a6d7bf35"&&presence.registry_owner==="f3084b243543120b45b4df92bf8bffa17a2ccbee");
 check("all18 registered canonical names and Clock pin covered",presence.rows.length===18&&sets(presence.rows.map(x=>x.module),owner.modules)&&presence.rows.every(x=>x.type==="blob"&&x.mode==="100644"&&x.path===x.module.split(".").pop()+".lean"&&x.size>0)&&presence.rows.find(x=>x.module===C.CLOCK).sha===C.CLOCK_SOURCE.git_blob);
 const failed=rows.filter(x=>!x.pass);
 return {schema:"p196-native5-authority-source-peer-v1",status:failed.length?"FAILED":"BOUNDED_SOURCE_CHECKS_PASSED",check_count:rows.length,checks:rows,failed:failed.map(x=>x.name),boundaries:{no_runtime_execution:true,no_archive_acquisition:true,whole_host_verdict:false,actual257_receipts_artifact_only:true,new_live28_snapshot_pending_controller_review:true}};
}
