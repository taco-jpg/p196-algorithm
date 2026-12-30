function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}





function run(I) {
 const checks=[]; function need(v,label,detail){checks.push({label,pass:!!v,...(detail===undefined?{}:{detail})});}
 const S=I.subject.body, O=JSON.parse(I.official.body), rows=O.files, by=Object.fromEntries(rows.map(r=>[r.path,r]));
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 for(const key of ["subject","original","common","exporter","official","import_adapter"]){
   const got=pin(I[key].body);need(got.blob===I[key].pin.blob&&got.bytes===I[key].pin.bytes&&got.sha256===I[key].pin.sha256,"Exact complete UTF8 input: "+key,got);
 }
 need(I.common.pin.blob==="f11b611f6815f44ae6f966712e0df0a22e49fc83","Exact provided common helper");
 need(I.exporter.pin.blob==="c89380bda834ac4ea01b81a28ca712642d964e1d","Exact exporter source");
 need(I.official.pin.blob==="d392341c9f9b15cef158bac0b339345a934ddbd8","Exact official manifest");
 need(S.replace("import native_common as common\nfrom native_common import ","import common\nfrom common import ")===I.original.body,"Two-import inverse exactly restores original");
 need(I.subject.pin.bytes-I.original.pin.bytes===24,"Only declared +24 bytes import adapter");
 need(JSON.parse(S.match(/^COMMON_PIN = (\{.*\})$/m)[1]).git_blob==="f11b611f6815f44ae6f966712e0df0a22e49fc83","Common body pin unchanged");
 need(rows.length===4617 && new Set(rows.map(r=>r.path)).size===4617,"Official unique 4617 rows");
 need(rows.filter(r=>r.type==="file").length===4605,"Official 4605 regular files");
 need(rows.filter(r=>r.type==="symlink").length===12,"Official 12 symlinks");
 need(rows.filter(r=>r.type==="file").reduce((n,r)=>n+r.bytes,0)===1672908404,"Official complete regular byte total");
 need(rows.every(r=>typeof r.path==="string"&&!r.path.startsWith("/")&&r.path.split("/").every(p=>p&&p!=="."&&p!==".."&&!p.startsWith("P196")&&p!==".git")),"Official paths are safe project-free relative paths");
 need(rows.every(r=>r.type==="symlink"||(Number.isSafeInteger(r.bytes)&&r.bytes>=0&&[420,493].includes(r.mode)&&/^[0-9a-f]{64}$/.test(r.sha256))),"Official file metadata is complete");
 const canonical=pin(JSON.stringify(canon(O)));
 need(S.includes('OFFICIAL_CANONICAL_SHA256 = "'+canonical.sha256+'"'),"Final verifier binds full official semantic identity",canonical);
 need(by["bin/lean"].sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","Exact official compiler");
 need(by["bin/lake"].sha256===O.pinned_executables["bin/lake"],"Lake included in full official inventory");
 const normalize=p=>{let a=[];for(const q of p.split("/")){if(q===".."){if(!a.length)throw Error("escape");a.pop();}else if(q&&q!==".")a.push(q);}return a.join("/");};
 const expectedLinks=[];
 for(const r of rows.filter(r=>r.type==="symlink")){
   let name=r.path,seen=[],terminal;while(true){if(seen.includes(name)||!by[name])throw Error("bad official link");seen.push(name);const n=by[name];if(n.type==="file"){terminal=name;break;}name=normalize(name.slice(0,name.lastIndexOf("/")+1)+n.target);}
   const parent=r.path.slice(0,r.path.lastIndexOf("/")+1);
   need(terminal.startsWith(parent),"Official link stays in own library directory: "+r.path);
   need(by[terminal].type==="file"&&seen.length<=13,"Official link terminates in pinned regular file: "+r.path);
   expectedLinks.push({path:r.path,original_target:r.target,expected_flattened_target:terminal.slice(parent.length),resolved_path:terminal,chain:seen});
 }
 need(expectedLinks.find(r=>r.path==="lib/libc++abi.so").chain.length===3,"Original libc++abi two-link chain retained");
 need(expectedLinks.find(r=>r.path==="lib/libunwind.so").chain.length===3,"Original libunwind two-link chain retained");
 const clauses=[
 ["def restore(packet, work, evidence, deadline):","Required callable interface"],
 ["def verify_runtime(toolchain, checker, official):","Required full verification interface"],
 ['os.environ.get("TERMINAL_ACTIONS_TOKEN")',"Readonly ephemeral credential input"],
 ['class NoRedirect(urllib.request.HTTPRedirectHandler):',"Automatic redirects disabled"],
 ['headers = common_headers',"Authorization removed at storage redirect"],
 ['parsed.scheme == "https"',"HTTPS redirect enforcement"],
 ['"cross_origin_authorization_forwarded": False',"Redirect authorization qualification recorded"],
 ['"Runtime artifact ZIP identity mismatch"',"Full exact ZIP identity check"],
 ['"Runtime ZIP must contain exactly the three exporter leaves"',"Exact three ZIP leaves"],
 ['"Export receipt does not bind the exact manifest and bundle"',"Export receipt/manifest/bundle join"],
 ['"Runtime export member count exceeds bound"',"Logical member cap"],
 ['"Uncompressed runtime TAR exceeds bound"',"Bounded gzip expansion"],
 ['"Concatenated or trailing runtime gzip data"',"Reject gzip concatenation and trailing input"],
 ['"Truncated or noncanonical runtime gzip stream"',"Require complete gzip stream"],
 ['"Unlisted or duplicate runtime TAR member"',"Exact TAR membership and duplicate rejection"],
 ['"Unsupported runtime TAR extension"',"Reject unsupported TAR extensions"],
 ['"Nonzero trailing runtime TAR data"',"Require zero TAR trailer"],
 ['"Runtime TAR file does not match its exact manifest pin"',"Hash every TAR regular file"],
 ['"Runtime file or symlink used as another member\'s parent"',"Reject symlink/file parent collisions"],
 ['"Exported toolchain is not exactly the official regular-and-link inventory"',"Exact official toolchain set"],
 ['"Exported link is not the resolved equivalent of the original official link"',"Bind flattened and original link forms"],
 ['os.symlink(row["target"], destination)',"Restore original link text"],
 ['"Restored official link text mismatch"',"Final link text recheck"],
 ['"Restored checker differs from the exact official same-object executable"',"Exact checker identity"],
 ['"Restored runtime leaf inventory differs from exact manifest"',"Final full leaf set"],
 ['"Restored runtime contains an unexpected or missing directory"',"Final exact directory closure"],
 ['"host_library_substitutions": 0',"No host-library substitution"],
 ['"VERIFIED_PROVENANCE_ONLY_NOT_EXTRACTED"',"Unselected members recorded as provenance only"],
 ['"runtime_binary_executions": 0',"No runtime execution claim"],
 ['"checker_builds": 0',"No checker rebuild claim"],
 ['"proof_acceptance_credit": 0',"No proof acceptance claim"],
 ['"runtime_records": []',"Exhaustive runtime receipt initialized"],
 ['"FAILED_RUNTIME_RESTORATION"',"Failure remains failure"],
 ['"removed_after_full_verification": True',"Cleanup only after verification"],
 ["now + 1200 * 10**9","20-minute tooling cap"],
 ["MAX_COMPRESSED_TAR = 1024**3","One-GiB compressed cap"],
 ["MAX_UNCOMPRESSED_TAR = 8 * 1024**3","Eight-GiB uncompressed cap"],
 ["MAX_MEMBERS = 20000","Twenty-thousand member cap"],
 ['HISTORICAL_QUALIFICATION',"Historical catalog-only failure preserved"],
 ];
 for(const [clause,label]of clauses)need(S.includes(clause),label);
 need(!/\b(?:subprocess|Popen|os\.system|os\.exec\w*|eval|exec)\s*\(/.test(S),"No binary/process/dynamic-code execution call");
 need(!S.includes("tar.extractall(")&&!S.includes("archive.extract(")&&!S.includes("ZipFile.extract"),"No archive path-driven extraction API");
 need(!/\bprint\s*\(/.test(S),"No raw diagnostics or credential URL printing");
 need(!S.includes("\0")&&!S.includes("\t"),"No literal NUL or tab in Python text");
 need(S.indexOf('headers = common_headers')>S.indexOf('next_url = _storage_url'),"Redirect validates storage before discarding authorized headers");
 need(S.indexOf('_verify_runtime(toolchain, checker, official, budget)\n        report["runtime_records"]')<S.indexOf('for name in ("artifact.zip", "runtime.tar.gz", "runtime.tar"):'),"Full runtime verification precedes own redundant-download removal");
 need(S.includes('common.__file__')&&S.includes('identity(common_raw) == COMMON_PIN'),"Future helper binds exact loaded common body");
 need(S.includes('identity(official_raw) == OFFICIAL_PIN'),"Future helper binds exact official raw bytes before parsing");
 need(S.includes('member.mode == 0o777')&&S.includes('member.linkname == row["target"]'),"Exported symlink representation checked before original reconstruction");
 need(S.includes('actual_checker["permissions"] == 0o755'),"Exact checker executable mode");
 need(I.exporter.body.includes('resolved = path.resolve(strict=True)')&&I.exporter.body.includes('"source_target": os.readlink(path)')&&I.exporter.body.includes('"target": os.path.relpath(mapped, arc.parent)'),"Original exporter proves the chosen flattened-link metadata contract");
 need(I.exporter.body.includes('"manifest_sha256"')&&I.exporter.body.includes('"bundle_sha256"')&&I.exporter.body.includes('"PASS_TOOL_EXPORT"'),"Original exporter receipt field names align");
 return {schema:"p196-terminal-runtime-author-static-result-v1",status:checks.every(c=>c.pass)?"PASS_STATIC_METADATA_ONLY":"FAIL_STATIC_METADATA",checks,check_count:checks.length,failure_count:checks.filter(c=>!c.pass).length,expected_symlink_equivalences:expectedLinks,qualifications:{python_ast_or_execution:"NOT_RUN",artifact_acquisition:"NOT_RUN",archive_decode:"NOT_RUN",native_execution:"NOT_RUN",independent_review:"NOT_CLAIMED_AUTHOR_CHECK",runtime_availability:"NOT_NEWLY_OBSERVED"}};
}
