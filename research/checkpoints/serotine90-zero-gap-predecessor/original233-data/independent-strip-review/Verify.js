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



function flat(s){return s.replace(/\s+/g," ").trim();}
function theoremHeader(source,name){const start=source.indexOf("theorem "+name);if(start<0)throw Error("Missing theorem "+name);const end=source.indexOf(" := by",start);if(end<0)throw Error("Missing proof "+name);return source.slice(start,end);}
function parenthesisBinders(header){const start=header.indexOf("\n"),out=[];let i=start;while(i<header.length){while(i<header.length&&/\s/.test(header[i]))i++;if(header[i]===":")break;if(header[i]!=="(")throw Error("Unexpected binder at "+i);let depth=0,j=i;for(;j<header.length;j++){if(header[j]==="(")depth++;if(header[j]===")"&&--depth===0)break;}if(j===header.length)throw Error("Unclosed binder");const body=header.slice(i+1,j),colon=body.indexOf(":");if(colon<0)throw Error("Untyped binder");for(const n of body.slice(0,colon).trim().split(/\s+/))out.push({name:n,type:flat(body.slice(colon+1))});i=j+1;}return {binders:out,result:header.slice(i+1).trim()};}
function declBlock(source,start){const i=source.indexOf(start);if(i<0)throw Error("Missing "+start);const tail=source.slice(i+start.length),m=/\n(?:\/--|\/-!|private theorem|theorem|def|#print|end )/.exec(tail);return source.slice(i,m?i+start.length+m.index:source.length).trim();}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}

function verifyData233Independent(input) {
 const checks=[];function check(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
 const order=x=>Array.isArray(x)?x.map(order):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,order(x[k])])):x;
 const same=(a,b)=>JSON.stringify(order(a))===JSON.stringify(order(b));
 const f=input.author.files,j=input.inverse,s=JSON.parse(f.spec.source),m=JSON.parse(f.manifest.source),w=f.workflow.source,dl=f.fetch.source,c=f.collector.source,idx=input.index;
 const route=x=>x.replaceAll("original233","original220").replaceAll("Original233","Original220").replaceAll("ORIGINAL233","ORIGINAL220");
 const span=(x,a,b)=>{const p=x.indexOf(a),q=x.indexOf(b,p+a.length);if(p<0||q<0)throw Error("Missing bounded source span");return x.slice(p,q);};
 const includes=(x,arr)=>arr.every(y=>x.includes(y));
 check("five exact selected file readbacks",Object.keys(f).length===5&&Object.entries(f).every(([k,r])=>git(r.source)===r.git_blob&&utf8(r.source).length===r.bytes&&r.git_blob===idx.files[k].git_blob));
 check("complete frozen index and contract identities",git(input.index_text)===input.pins.index&&git(input.contract_text)===input.pins.contract&&same(JSON.parse(input.index_text),idx));
 check("author inverse copy equals fetched complete inverse",same(j,input.author.inverse)&&git(input.inverse_text)===input.pins.inverse&&same(JSON.parse(input.inverse_text),j));
 let stages=0,positions=0;
 const fileMap={ "original233-data-spec.json":"spec","fetch_original233.py":"fetch","collect_original233.py":"collector","candidate-inputs.json":"manifest","workflow.yml":"workflow" };
 for(const row of j.files){
  const key=fileMap[row.name];check("whole baseline identity: "+row.name,!!key&&git(row.before_source)===row.before_git_blob&&row.before_source===input.author.basis_files[key].source&&utf8(row.before_source).length===row.before_utf8_bytes);
  let text=row.before_source;
  for(const st of row.stages){
   if(git(text)!==st.before_git_blob)throw Error("Intermediate before "+st.label);
   for(const e of [...st.edits].sort((a,b)=>b.before_offset-a.before_offset)){if(text.slice(e.before_offset,e.before_offset+e.old.length)!==e.old)throw Error("Forward positioned span "+st.label);text=text.slice(0,e.before_offset)+e.new+text.slice(e.before_offset+e.old.length);positions++;}
   if(git(text)!==st.after_git_blob)throw Error("Intermediate after "+st.label);stages++;
  }
  check("whole forward and selected body: "+row.name,text===row.after_source&&text===f[key].source&&git(text)===row.after_git_blob&&utf8(text).length===row.after_utf8_bytes);
  for(const st of [...row.stages].reverse()){
   for(const e of [...st.edits].sort((a,b)=>b.after_offset-a.after_offset)){if(text.slice(e.after_offset,e.after_offset+e.new.length)!==e.new)throw Error("Inverse positioned span "+st.label);text=text.slice(0,e.after_offset)+e.old+text.slice(e.after_offset+e.new.length);}
   if(git(text)!==st.before_git_blob)throw Error("Inverse intermediate "+st.label);
  }
  check("whole inverse: "+row.name,text===row.before_source);
 }
 check("complete five-file60-stage149-position journal",j.files.length===5&&stages===60&&positions===149&&j.stage_count===stages&&j.position_count===positions);
 const log=input.author.saved_original_log.source;
 check("sole saved original233 log exact identity",git(log)==="ccc1de6b1db7b57d34e051d4bbefb4621ed7d06b"&&utf8(log).length===84930);
 const line=mark=>{const matches=log.split("\n").filter(x=>x.includes(mark));if(matches.length!==1)throw Error("Ambiguous saved record "+mark);return JSON.parse(matches[0].slice(matches[0].indexOf("{")));};
 const raw=line("ORIGINAL_RECEIPT_IDENTITIES"),col=line('"copied_files": 19995'),progress=line("FAILED_OR_INTERRUPTED_NO_ACCEPTANCE").receipt;
 check("exact original233 producer coordinates",same(s.original,input.author.original_expected)&&same(s.original,idx.original)&&s.original.run_id===51928242777&&s.original.job_id===160551109099&&s.original.run_attempt===1&&s.original.source_commit==="3b6508a2213406f5669c73d72f2217643e8fc541");
 check("exact original artifact size, digest and saved upload evidence",s.original.artifact.id===17905057380&&s.original.artifact.bytes===1632399650&&s.original.artifact.sha256==="7288c9335cf6602c58988bae2ce4bda3d97ae55ea83e8f758c0ac1fcd3839cc0"&&log.includes("Final size is 1632399650 bytes. Artifact ID is 17905057380")&&log.includes(s.original.artifact.name));
 check("eleven raw identities are original saved-record identities",same(raw.pins,s.raw_receipt_pins)&&raw.source_commit===s.original.source_commit&&String(raw.run_id)===String(s.original.run_id)&&Object.keys(raw.pins).length===11);
 check("complete original binding and inventory counts",same(s.binding_pin,s.raw_receipt_pins["artifact-bindings.json"])&&s.binding_pin.bytes===8246314&&s.expected_bound_payloads===19995&&col.copied_files===19995&&same(col.custody_errors,[]));
 check("exact61 absences comprise56 products and five final receipts",same(col.missing,s.exact_missing)&&s.exact_missing.length===61&&new Set(s.exact_missing).size===61&&s.missing_product_paths.length===56&&s.missing_product_paths.every(x=>s.exact_missing.includes(x))&&same(s.exact_missing.filter(x=>!s.missing_product_paths.includes(x)).sort(),["acceptance.json","compiled-prefix-after.json","full-imported-audits.json","verification.json","verification.log"].map(x=>"serotine90-thirteen-post220-streamed-"+x).sort()));
 check("actual rules pass and first build fail; no later stage inferred",progress.steps.length===2&&progress.steps[0].returncode===0&&progress.steps[1].returncode===1&&progress.steps[1].requested_module==="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates"&&progress.active_step===null&&progress.status==="FAILED_OR_INTERRUPTED_NO_ACCEPTANCE");
 check("stack-overflow evidence is bounded to saved diagnostic",progress.steps[1].diagnostic_tail_utf8_replacement_view.includes("Stack overflow detected. Aborting.")&&progress.steps[1].diagnostic_tail_utf8_replacement_view.includes("Lean exited with code 134")&&same(progress.steps[1].raw_log_identity,s.raw_receipt_pins["streamed-build/01.log"])&&(Date.parse(progress.steps[1].finished_utc)-Date.parse(progress.steps[1].started_utc))/1000===1087&&s.evidence_scope.compiler_source_location==="NOT_REPORTED");
 check("all16 source routes independently read at exact original commit",input.source_routes.length===16&&input.source_routes.every(x=>{const a=s.saved_source_authorities[x.key];const b=input.author.original_sources[x.key];return x.commit===s.original.source_commit&&x.path===a.path&&x.git_blob===a.git_blob&&x.exact_source_matches_author_input===true&&git(b.source)===a.git_blob;}));
 const oldManifest=JSON.parse(input.author.original_manifest.source);
 check("all13 original Lean source pins match actual bound manifest",git(input.author.original_manifest.source)==="2a89819529fb138b0fd3d0e31e671822741d8962"&&same(Object.fromEntries(oldManifest.targets.map(t=>[t.module,t.source_git_blob])),s.source_blobs)&&Object.keys(s.source_blobs).length===13&&oldManifest.base_commit===s.original.base_commit);
 const products=Object.values(s.selected_product_paths).flat();
 check("five complete existing sets,35 distinct paths",s.selected_modules.length===5&&products.length===35&&new Set(products).size===35&&same(s.selected_modules,input.author.basis_spec.selected_modules)&&same(s.selected_product_paths,input.author.basis_spec.selected_product_paths)&&products.every(x=>!s.exact_missing.includes(x)));
 const expectedProducts=mod=>{const p=mod.replaceAll(".","/");return ["lean/.lake/build/ir/"+p+".c","lean/.lake/build/ir/"+p+".c.hash",...[".ilean",".ilean.hash",".olean",".olean.hash",".trace"].map(x=>"lean/.lake/build/lib/lean/"+p+x)];};
 check("every seven-product set uses its exact source module path",s.selected_modules.every(mod=>same([...s.selected_product_paths[mod]].sort(),expectedProducts(mod).sort())&&s.selected_source_paths[mod]==="lean/"+mod.replaceAll(".","/")+".lean"));
 check("genuine6535 ledger unchanged and no synthetic key",s.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"].bytes===6535&&same(s.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"],input.author.basis_spec.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"])&&c.includes('"accepted_keys_created": 0')&&c.includes('"ledger_writes": 0'));
 check("downloader differs only by exact route and spec pin",route(dl).replaceAll(f.spec.git_blob,input.author.basis_files.spec.git_blob)===input.author.basis_files.fetch.source);
 check("single artifact acquisition with read-only token separation",dl.split('api + "/zip"').length===2&&dl.includes('state["archive_acquisitions"] = 1')&&dl.includes("urllib.request.Request(location)")&&!dl.includes("urllib.request.Request(location, headers=headers)")&&!/urllib|urlopen|https?:\/\//.test(c));
 check("exact metadata, checksum and original source gates retained",includes(dl,['metadata["digest"] == "sha256:" + artifact["sha256"]','metadata["expired"] is False','metadata["workflow_run"]["head_sha"] == ORIGINAL["source_commit"]','byte_count == artifact["bytes"] and digest.hexdigest() == artifact["sha256"]','record(binding_raw) == BINDING_PIN']));
 check("duplicate JSON and all unsafe ZIP spellings rejected",includes(dl,["Duplicate JSON object key","Truncated ZIP member name","Duplicate ZIP member path","Special or symlink ZIP member","Encrypted ZIP member","File/directory ZIP path collision","Noncanonical ZIP member path","Unsafe ZIP member spelling"]));
 check("complete case-sensitive inventory and every member digest required",includes(dl,['set(entries) == set(files) | {"artifact-bindings.json"}',"actual == set(entries)",'digest.hexdigest() == identity["sha256"]'])&&!dl.includes(".casefold()")&&!dl.includes(".lower()"));
 check("unchanged per-file stat and digest reader",span(c,"def file_record(","def inventory(")===span(input.author.basis_files.collector.source,"def file_record(","def inventory("));
 check("unchanged complete original authentication before DATA",route(span(c,"    try:\n        require(download_receipt","        for name, expected in spec[\"raw_receipt_pins\"]"))===span(input.author.basis_files.collector.source,"    try:\n        require(download_receipt","        for name, expected in spec[\"raw_receipt_pins\"]"));
 check("same-object ZIP fallback and bounded cleanup unchanged",route(span(c,"    def copy(","    try:\n        require(download_receipt"))===span(input.author.basis_files.collector.source,"    def copy(","    try:\n        require(download_receipt"));
 check("ZIP fallback established before full-tree check; removed only after links",c.indexOf("        retain_verified_zip(download)")<c.indexOf('download["status"] == "EXACT_ORIGINAL233_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"')&&c.indexOf("        original_linked = True")<c.indexOf('(out / "transport/original233.zip").unlink()')&&c.includes("if not original_linked:\n            try:\n                retain_verified_zip(download)"));
 check("archive source authority and all raw pins measured again",includes(c,['verified_files[name] == expected','verified_files[name]["computed_git_blob"] == source_pin','verified_files[row["path"]]["computed_git_blob"] == row["git_blob"]','inventory(directory, remaining) == set(files) | {"artifact-bindings.json"}']));
 check("additional historical boundary receipt remains bound",same(s.preserved_additional_receipts,["serotine90-thirteen-post220-streamed-host-boundary.json"])&&c.includes('all(name in verified_files for name in spec["preserved_additional_receipts"])'));

 const rows=s.export_members.map((path,i)=>({path,i,bytes:s.raw_receipt_pins[path].bytes,chunks:Math.ceil(s.raw_receipt_pins[path].bytes/49152),stdout:s.stdout_export_members.includes(path)}));
 check("exact11 raw members equal all pinned receipts",rows.length===11&&new Set(s.export_members).size===11&&same([...s.export_members].sort(),Object.keys(s.raw_receipt_pins).sort())&&s.export_chunk_bytes===49152);
 check("exact full retention38956225 bytes800 chunks",rows.reduce((a,r)=>a+r.bytes,0)===38956225&&rows.reduce((a,r)=>a+r.chunks,0)===800&&s.expected_export_total_bytes===38956225&&s.expected_export_chunk_count===800);
 check("exact stdout subset8 files875361 bytes24 chunks",rows.filter(r=>r.stdout).length===8&&rows.filter(r=>r.stdout).reduce((a,r)=>a+r.bytes,0)===875361&&rows.filter(r=>r.stdout).reduce((a,r)=>a+r.chunks,0)===24&&rows.filter(r=>r.stdout).every(r=>r.bytes<=1048576));
 check("three large original records remain complete artifact-only",same(rows.filter(r=>!r.stdout).map(r=>r.bytes),[8246314,11029781,18804769])&&s.max_export_member_bytes===33554432&&s.evidence_scope.large_receipt_stdout_readback_claim===false);
 check("raw bytes rehashed before lossless chunk transport",includes(c,["raw = source.read_bytes()","require(record(raw) == pin",'chunk = raw[offset:offset + spec["export_chunk_bytes"]]','base64.b64decode(encoded, validate=True) == chunk','"json_reserialization": False']));
 check("every chunk persisted before optional stdout",c.indexOf("transport_pin = write(name_out, encoded)")<c.indexOf("                if on_stdout:\n")&&includes(c,['"raw_identity": chunk_pin, "transport_identity": transport_pin','"offset": offset','all(row["offset"] == ordinal * spec["export_chunk_bytes"]','sum(row["raw_identity"]["bytes"] for row in chunks) == len(raw)']));
 check("whole export index,raw originals and single carrier retained",includes(c,['write("original233-raw-export-index.json"','"original/original233/" + name, identity, link_original=True','"complete_raw_retained_at": "original/original233/" + name'])&&!c.includes("print(json.dumps(export_index"));
 check("bounded total stdout and per-line limits enforced",s.stdout_max_total_bytes===2097152&&includes(c,["encoded_bytes <= 70001",'stdout_bytes <= spec["stdout_max_total_bytes"]','require(not on_stdout or len(raw) <= 1024 * 1024']));
 const fake=n=>({bytes:n,sha256:"a".repeat(64),computed_git_blob:"b".repeat(40)});
 const pyJson=x=>x===null?"null":Array.isArray(x)?"["+x.map(pyJson).join(", ")+"]":typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+": "+pyJson(x[k])).join(", ")+"}":JSON.stringify(x);
 let chunkBytes=0,maxChunkLine=0;
 for(const r of rows.filter(x=>x.stdout)){const pin=s.raw_receipt_pins[r.path];for(let off=0,n=0;off<r.bytes;off+=49152,n++){
  const size=Math.min(49152,r.bytes-off),encSize=4*Math.ceil(size/3);
  const v={schema:"p196-original233-selected-raw-base64-chunk-v1",original_source_commit:s.original.source_commit,original_run_id:s.original.run_id,original_artifact_id:s.original.artifact.id,original_member:r.path,original_identity:pin,file_ordinal:r.i,chunk_ordinal:n,offset:off,chunk_identity:fake(size),transport_identity:fake(encSize),encoding:"base64_text",data:"A".repeat(encSize),mathematical_acceptance_claim:false};
  const b=utf8(pyJson(v)).length+1;chunkBytes+=b;maxChunkLine=Math.max(maxChunkLine,b);
 }}
 const metadata={schema:"p196-original233-five-complete-product-sets-v1",original:s.original,binding:s.binding_pin,selected_modules:s.selected_modules.map(mod=>({module:mod,source_path:s.selected_source_paths[mod],source:fake(17179869184),classification:s.selected_classification[mod],products:Object.fromEntries(s.selected_product_paths[mod].map(p=>[p,fake(17179869184)])),official_replay_or_mathematical_acceptance_claim:false})),product_count:35,missing_product_paths:s.missing_product_paths,metadata_derived_from_authenticated_member_bytes:true,pending_keys_created:0,mathematical_acceptance_claim:false};
 const metaLine=utf8(pyJson({status:"ORIGINAL233_DATA_PRODUCT_METADATA",identity:fake(17179869184),metadata})).length+1;
 const summaryLine=utf8(pyJson({schema:"p196-original233-raw-export-index-summary-v1",status:"COMPLETE_RAW_DATA_RETAINED_STDOUT_SUBSET_EXPLICIT",index_path:"original233-raw-export-index.json",index_identity:fake(17179869184),files:rows.map(r=>({original_member:r.path,...s.raw_receipt_pins[r.path],chunk_count:r.chunks,full_raw_stdout:r.stdout})),complete_retained_files:11,complete_retained_chunks:800,complete_retained_raw_bytes:38956225,full_stdout_files:8,full_stdout_chunks:24,full_stdout_raw_bytes:875361,large_receipt_stdout_readback_claim:false,mathematical_acceptance_claim:false})).length+1;
 check("every actual planned chunk stdout line fits70001 bytes",maxChunkLine<=70001,{max_chunk_line_bytes:maxChunkLine,chunk_stdout_bytes:chunkBytes});
 check("maximum product metadata line fits70001 bytes",metaLine<=70001,{maximum_product_metadata_line_bytes:metaLine,byte_fields_bounded_by_expanded_archive_limit:17179869184});
 check("summary and complete success output fit2MiB",summaryLine<=70001&&chunkBytes+metaLine+summaryLine+70001<2097152,{index_summary_line_bytes:summaryLine,total_success_upper_bound:chunkBytes+metaLine+summaryLine+70001,conservative_final_summary_reserve:70001});
 check("pinned DATA import has no acquisition call",includes(c,['record(fetch_path.read_bytes())["computed_git_blob"] == FETCH_BLOB','spec_from_file_location("original233_read_only_data_authority"','module_spec.loader.exec_module(authority)'])&&!/authority\.(main|restore|admit|validate)\s*\(/.test(c)&&dl.includes('if __name__ == "__main__":\n    main()'));
 check("no native,ledger,or historical-controller execution",!/\bsubprocess\b|\bos\.system\s*\(|\beval\s*\(|\bexec\s*\(/.test(dl+c)&&includes(c,['"lean_invocations": 0','"kernel_replays": 0','"source_axiom_audits": 0','"ledger_writes": 0','"mathematical_acceptance_claim": False'])&&!c.includes("restore_inputs.py"));
 check("all23 manifest fields and file pins exact",Object.keys(m).length===23&&m.base_commit===null&&m.helper_blobs["fetch_original233.py"]===f.fetch.git_blob&&m.helper_blobs["collect_original233.py"]===f.collector.git_blob&&m.specification_blob===f.spec.git_blob&&same(m.original233,s.original)&&same(m.resources,s.resources));
 check("workflow literal manifest equality and NULL preimage",w.includes("expected=json.loads(r'''"+JSON.stringify(m)+"''')")&&includes(w,["manifest==expected and len(manifest)==23","expected['base_commit']=None","assert baseline==expected","git('rev-parse','HEAD^')==base"]));
 check("exact two-path activation with same clean-parent fixed files",includes(w,["=={current_input,workflow}","fixed=['fetch_original233.py','collect_original233.py','original233-data-spec.json','workflow.yml']","assert (root/workflow).read_bytes()==(packet/'workflow.yml').read_bytes()","['git','show',base+':'+relative]","base+':'+workflow"]));
 check("only owned research branch and read-only GitHub permissions",includes(w,["branches: [research/serotine90-zero-gap-predecessor-20261224]","contents: read","actions: read","cancel-in-progress: false","p196-serotine90-original233-data-exact-source"])&&!/contents: write|actions: write/.test(w));
 const patterns=span(w,"          sparse-checkout: |\n","          sparse-checkout-cone-mode: false").split("\n").slice(1).map(x=>x.trim()).filter(Boolean);
 const currentPaths=[...Object.values(idx.files).map(x=>x.path),"AGENTS.md",idx.workflow];
 check("three sparse routes cover complete current runtime read set",same(patterns,["/AGENTS.md","/"+idx.workflow,"/"+s.packet+"/"])&&currentPaths.every(p=>patterns.some(x=>x.endsWith("/")?p.startsWith(x.slice(1)):p===x.slice(1)))&&w.includes("fetch-depth: 2"));
 check("unmodified Lean/tools/AGENTS/canonical workflow protected by Git diff",w.includes("'lean','tools','AGENTS.md','.github/workflows/verify.yml'")&&w.includes("ast.parse(raw.decode('utf-8'),filename=name)")&&!/lake build|lean4checker|elan-init|tools\/verify\.py/.test(w));
 check("unchanged300-second8GiB20-minute resource envelope",same(s.resources,input.author.basis_spec.resources)&&w.includes("timeout-minutes: 20")&&w.split("timeout 300 python3 -B").length===3&&w.split("ulimit -v 8388608").length===3&&w.split("ulimit -t 300").length===3&&dl.includes("MAX_SECONDS = 290")&&c.includes("MAX_SECONDS = 290"));
 check("collection and hidden-file artifact upload run on failure",includes(w,["- name: Retain the original once and export exact DATA records\n        if: always()","- name: Upload original233 DATA custody\n        if: always()","include-hidden-files: true","if-no-files-found: error"])&&c.includes('state["complete_original_tree_retained"] = original_linked'));
 check("source review does not assert binary or large-receipt intake",input.execution.artifact_acquisitions===0&&input.execution.native_or_python_runs===0&&input.execution.ref_updates===0&&idx.scope.large_receipt_full_stdout_readback_claim===false&&idx.scope.native_acceptance===false);
 const reproduced=Function(input.author_verifier+";return verifyOriginal233Data;")()(input.author);
 check("complete frozen author77 reproduced independently",reproduced.check_count===77&&same(reproduced,input.author_checks));
 return {schema:"p196-original233-data-independent-peer-v1",status:"PASS_SOURCE_ONLY_INACTIVE",check_count:checks.length,checks,scope:{files:5,stages,positions,original_payloads:19995,original_files:19996,exact_absences:61,prior_product_sets:5,prior_product_paths:35,raw_records:11,raw_bytes:38956225,retained_chunks:800,stdout_records:8,stdout_raw_bytes:875361,stdout_chunks:24,large_receipts_full_stdout_readback:false,author77_reproduced:true},execution:input.execution,qualification:"Only immutable source, saved-original-log metadata, exact Git routes, inverses 和 bounded transport arithmetic were reviewed. Original233 archive, raw selected records 和 product bytes remain unacquired. No Python, Lean, historical controller, native acceptance or ref action."};
}
