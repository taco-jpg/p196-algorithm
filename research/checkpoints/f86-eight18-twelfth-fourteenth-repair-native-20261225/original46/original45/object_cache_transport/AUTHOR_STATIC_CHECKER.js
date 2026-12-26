
function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function checkObjectCacheUnit(files, carrierCommit){
 const checks=[],check=(name,passed)=>checks.push({check:name,passed:!!passed}),J=p=>JSON.parse(files[p]),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const contract=J("CACHE_OBJECT_TRANSPORT_CONTRACT.json"),m=J("object_cache_carrier/MANIFEST.json"),old=files["reference/PROPOSED_SOURCE_PRESEED.py.txt"],code=files["PROPOSED_OBJECT_PRESEED.py.txt"],combined=files["PROPOSED_SOURCE_THEN_OBJECT.py.txt"];
 const sourceReview=J("reference/SOURCE_CACHE_UNIT_REVIEW.json"),oldContract=J("reference/CACHE_SOURCE_TRANSPORT_CONTRACT.json"),row=J("ACCEPTED_EIGHT49_RECORD.json"),accepted=J("reference/ACCEPTED_INPUTS43.json");
 check("unit disabled and genuine approval pending",contract.enabled===false&&contract.status==="INACTIVE_OBJECT_CACHE_TRANSPORT_UNIT_PENDING_GENUINE_INDEPENDENT_REVIEW");
 check("exact object original descriptor/accepted record",same(contract.original_object_provider,row.object)&&same(row.object,m.original_provider));
 check("exact unknown source mode and original object mode",row.source.original_mode===null&&row.object.original_mode===420&&contract.current_cache_mode===292&&contract.original_source_mode===null);
 check("exact original43 selected row42",accepted.imports.length===43&&same(accepted.imports[42],row));
 check("complete original acceptance unchanged",same(m.original_acceptance,row.original_acceptance));
 check("source unchanged from genuine reviewed unit",old===sourceReview.complete_preseed_source&&pins(old).sha256==="aaf23d626100af993597e98d5c073408a420356eb5eb8cb19b9505f509fb6e34"&&pins(old).bytes===3236);
 check("genuine prior source-only approval qualification",sourceReview.status==="PASS_AUTHENTICATED_CACHE_TRANSPORT_UNIT_REVIEW_UNEXECUTED"&&sourceReview.approval_limits.unit_review_only===true&&contract.genuine_source_preseed_review.current_object_unit_approval===false);
 check("source descriptor fully preserved",same(row.source,oldContract.selected_original_descriptor)&&same(row.source,contract.unchanged_source_provider));
 check("original resolver whole identity",pins(files["reference/RESTORE_IMPORTS.py.txt"]).bytes===35017&&pins(files["reference/RESTORE_IMPORTS.py.txt"]).sha256==="0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802"&&contract.resolver.unchanged===true);
 const resolver=files["reference/RESTORE_IMPORTS.py.txt"];
 for(const r of oldContract.resolver.sections)check("whole exact retained resolver span "+r.first_line+"-"+r.last_line,resolver.split("\n").slice(r.first_line-1,r.last_line).join("\n")+"\n"===r.text);
 check("repository_file cache-before-download unchanged",resolver.includes('elif target.exists() or target.is_symlink():\n            self.check_file(target, spec)'));
 check("existing payload directory creation unchanged",resolver.includes('self.cache = mkdir(cache_root / "payloads")'));
 const app=J("SOURCE_APPEND_DELTA.json"),g=app.groups[0];
 check("exact source append group/offset",app.groups.length===1&&g.kind==="exact_append"&&g.byte_offset===3236&&g.before===""&&g.after==="\n"+code);
 check("whole source composition forward inverse",combined===old+g.after&&combined.slice(0,old.length)===old&&combined.slice(old.length)===g.after&&combined.slice(0,combined.length-g.after.length)===old);
 check("composed identities declared exact",same(pins(old),app.baseline)&&same(pins(code),app.object_unit)&&same(pins(combined),app.composed));
 const d=J("WORKFLOW_DELTA.json"),wd=d.groups[0],before=files[d.baseline_file],after=files[d.proposed_file];
 check("single exact workflow block",d.groups.length===1&&wd.count===1&&before.split(wd.before).length-1===1&&after.split(wd.after).length-1===1);
 check("whole workflow forward inverse",before.replace(wd.before,wd.after)===after&&after.replace(wd.after,wd.before)===before);
 check("workflow complete identities exact",same(pins(before),d.baseline)&&same(pins(after),d.proposed));
 check("no active current gate/workflow approval",d.active_workflow_written===false&&d.historical_route_kept_as_data===true&&contract.approved_adaptation_pending.whole_package_approval===false&&contract.approved_adaptation_pending.workflow_activation===false);
 check("original native resource lines identical",before.split("\n").filter(l=>/timeout-minutes|memory_bytes|cpu_seconds|wall_seconds|stack_bytes|cpus/.test(l)).join("\n")===after.split("\n").filter(l=>/timeout-minutes|memory_bytes|cpu_seconds|wall_seconds|stack_bytes|cpus/.test(l)).join("\n"));
 const manifestPin=pins(files["object_cache_carrier/MANIFEST.json"]);
 check("whole exact root carrier manifest",manifestPin.bytes===29719&&manifestPin.sha256==="42cd817b060698bdeacd9f384a5e6a22082bd8c77ae9c91ee95d2a5463a6a4e1"&&manifestPin.git_blob_sha1==="1d09692018a93c84bd2eb91bb5779e4c098f3514");
 check("exact carrier actual commit ancestry/additions",carrierCommit.sha==="1ae9e87507af9c2180e21e3d8c84ce2ede5d1077"&&carrierCommit.parents.length===1&&carrierCommit.parents[0].sha==="a380cb29e763a689e413a781061ce83abac9df73"&&carrierCommit.files.length===23&&carrierCommit.files.every(f=>f.status==="added"));
 for(const part of m.chunks){
  const body=files["object_cache_carrier/"+part.path],p=pins(body),actual=carrierCommit.files.find(f=>f.filename==="research/checkpoints/f86-eight49-original-object-base64-carrier-20261225/"+part.path);
  check("complete saved carrier part and Git origin "+part.index,p.bytes===part.bytes&&p.sha256===part.sha256&&p.git_blob_sha1===part.git_blob_sha1&&actual&&actual.sha===p.git_blob_sha1);
  check("carrier explicitLF framing "+part.index,body.endsWith("\n")&&!body.slice(0,-1).includes("\n")&&!body.includes("\r")&&part.base64_characters===body.length-1&&part.base64_characters<=262144);
 }
 check("all carrier DATA decode checks retained",J("CARRIER_DATA_CHECKS.json").status==="PASS_SAVED_CARRIER_DATA_IDENTITY"&&J("CARRIER_DATA_CHECKS.json").check_count===80&&J("CARRIER_DATA_CHECKS.json").checks.every(x=>x.passed)&&same(J("CARRIER_DATA_CHECKS.json").decoded,m.decoded_object));
 const snippets={
 "duplicateJSON rejection":'object_need(key not in result, "Duplicate JSON key")',
 "bounded regular file read":'data = stream.read(maximum + 1)',
 "reject symlink ancestors":'object_need(not item.is_symlink(), "Linked path component")',
 "exact object row42":'matches[0][0] == 42',
 "both source/object original descriptors":'row["object"] == OBJECT_EXPECTED and row["source"] == SOURCE_EXPECTED',
 "source-only cache prerequisite":'{p.name for p in payloads.iterdir()} == {SOURCE_EXPECTED["sha256"]}',
 "current source mode444":'stat.S_IMODE(source_cache.lstat().st_mode) == 0o444',
 "carrier manifest full identity first":'object_identity(carrier_raw, CARRIER_EXPECTED)',
 "unchanged complete acceptance":'carrier["original_acceptance"] == row["original_acceptance"]',
 "exact22 carrier parts":'len(carrier["chunks"]) == 22',
 "exact numeric part paths":'"parts/object.part%03d.base64" % part_index',
 "bounded262144 encoded extent":'min(262144, CANONICAL_EXPECTED["bytes"] - 1 - encoded_count)',
 "exact terminalLF only":'part_raw.count(b"\\n") == 1 and b"\\r" not in part_raw',
 "remove only declared finalLF":'encoded_parts.append(part_raw[:-1])',
 "complete canonical carrier identity":'object_identity(encoded + b"\\n", CANONICAL_EXPECTED)',
 "strict base64 decode":'base64.b64decode(encoded, validate=True)',
 "canonical re-encoding":'base64.b64encode(raw) == encoded',
 "full original raw identity before write":'object_identity(raw, OBJECT_EXPECTED)',
 "absent target required":'not target.exists() and not target.is_symlink()',
 "exclusive nofollow write":'os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW',
 "read-only creation mode":'fd = os.open(target, flags, 0o444)',
 "exact mode after creation":'os.fchmod(output.fileno(), 0o444)',
 "whole successful write":'output.write(raw) == len(raw)',
 "flush and fsync":'output.flush()\n        os.fsync(output.fileno())',
 "full cache readback":'actual = object_read(target, OBJECT_EXPECTED["bytes"], OBJECT_EXPECTED["bytes"])',
 "readback identity":'object_identity(actual, OBJECT_EXPECTED)',
 "retained source full byte/mode postcheck":'source_after == source_before and stat.S_IMODE(source_cache.lstat().st_mode) == 0o444',
 "no unrelated cache payloads":'{SOURCE_EXPECTED["sha256"], OBJECT_EXPECTED["sha256"]}',
 "explicit cache reuse receipt":'"transport": "authenticated_canonical_base64_packet_copy"',
 "original object mode printed":'"original_object_mode": OBJECT_EXPECTED["original_mode"]',
 "source mode unknown printed":'"original_source_mode": SOURCE_EXPECTED["original_mode"]',
 "provider/network count zero":'"new_provider_requests": 0',
 "native count zero":'"native_processes_started": 0',
 "new admission false":'"new_object_admission": False',
 "failure receipt and partial retention":'"partial_cache_file": "If created before failure, retained without overwrite, unlink or retry."',
 "failure exits nonzero":'raise SystemExit(1)'
 };
 for(const[name,s]of Object.entries(snippets))check("static object-unit guard: "+name,code.includes(s));
 check("raw verification precedes only write",code.indexOf("object_identity(raw, OBJECT_EXPECTED)")<code.indexOf("fd = os.open(target"));
 check("source validation precedes raw decode/write",code.indexOf("object_identity(source_before, SOURCE_EXPECTED)")<code.indexOf("raw = base64.b64decode"));
 check("only standard library imports",same(code.split("\n").filter(l=>/^(?:from|import) /.test(l)),["import base64, hashlib, json, os, stat","from pathlib import Path, PurePosixPath"]));
 check("no network/process/dynamic execution imports or calls",!/\b(?:urllib|requests|httpx|socket|subprocess)\b/.test(code)&&!/\b(?:eval|exec|compile|__import__|popen|system|fork|execv|spawnv)\s*\(/.test(code));
 check("no fallback overwrite unlink replace or helper invocation",!/\.(?:unlink|replace|rename|mkdir|rmdir)\s*\(/.test(code)&&!/\b(?:Resolver|run_gate|lean4checker)\s*\(/.test(code));
 check("one exact cache creation call",code.split("os.open(target, flags, 0o444)").length===2);
 check("preserved descriptor literal originalmode420",code.includes(JSON.stringify(row.object)));
 check("preserved source descriptor literal originalmode null",code.includes(JSON.stringify(row.source)));
 check("fixed raw/encoded carriers bound in source",code.includes('"bytes": 29719')&&code.includes('"bytes": 5613389')&&code.includes(m.decoded_object.sha256)&&code.includes(m.canonical_single_line_base64_with_LF.sha256));
 for(const[k,v]of Object.entries(contract.author_execution).filter(([k])=>k!=="saved_carrier_DATA_hash_and_decode_checks"))check("no author execution: "+k,v===0);
 const rows=Object.entries(files).map(([path,body])=>({path,...pins(body),mode:"100644"}));
 check("all files checkpoint DATA paths",rows.every(r=>!r.path.startsWith(".github/")&&!r.path.startsWith("/")&&!r.path.includes("..")&&!r.path.toUpperCase().includes("TRANSFER_PRIVATE")));
 return{schema:1,status:"PASS_AUTHOR_STATIC_DATA_CHECKS_ONLY",check_count:checks.length,all_pass:checks.every(x=>x.passed),failed:checks.filter(x=>!x.passed),checks,checked_rows:rows,Python_AST_executed:false,preseed_executed:false,source_unit_or_whole_gate_approval:false};
}
