
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reviewMirroredE17R2(packetRaw) {
  const P=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
  const tests=[]; const c=(name,pass,evidence)=>{tests.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error(name);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const packetExpected={bytes:312911,sha256:"c6b33c3a4dfdc58616f9d010af58b6179e0e70383b7adcbbe5ec95196029fa71",git_blob:"2eccd41c8d283026e1e178e7df7234489f23df69"};
  const sourceExpected={bytes:13915,sha256:"6da9355754d5663d857bfa3884a31eeaae3f714016cfb91dc834ecfbc6dbab1e",git_blob:"6fde4305a6306b8bb366b5cd8045b8df0edc9151"};
  const oldSourceExpected={bytes:13874,sha256:"5b4512f5b9347c77da6f6665266b4a033883e7ab7cf2cf491ed520dd125053f2",git_blob:"146a6334566518310771155f6d1c0a1152706bb4"};
  const auditExpected={bytes:3630,sha256:"065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4",git_blob:"cceb8c735315aa47574dbf707e2c315db7d849d6"};
  const oldPacketExpected={bytes:104913,sha256:"d2acb6a678d623cac9944758de0cbdf5e6377878e1493db016a47ee493d6c60d",git_blob:"7ac333aebbff616dfea0911360ac7abb58027f00"};
  const oldReviewExpected={bytes:116857,sha256:"6b1f0783930939b088b4cbb9e0fab0a8d755899f0bb72d69a0af48cd1a53e3e3",git_blob:"32102c161a6b7ba73e30409a1ff00097ecf84257"};
  const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming";
  const endpoint="physical_mirrored_seventeen_nine_incoming";
  const sourcePath="ElevenFiveFourMirroredSeventeenNineIncoming.lean.txt";
  c("complete current packet integrity",pinEq(P(packetRaw),packetExpected));
  const p=JSON.parse(packetRaw), files=p.files;
  c("exact fourteen-file envelope",Object.keys(files).length===14);
  const filePins={};
  for(const [path,f] of Object.entries(files)){filePins[path]=P(f.content);c("file integrity: "+path,pinEq(filePins[path],f));}
  const originalRaw=files["context/ORIGINAL_SOURCE_PACKET.json"].content;
  const originalReviewRaw=files["context/ORIGINAL_FULL_SOURCE_REVIEW.json"].content;
  c("genuine original source packet identity",pinEq(P(originalRaw),oldPacketExpected));
  c("genuine original full source review identity",pinEq(P(originalReviewRaw),oldReviewExpected));
  const o=JSON.parse(originalRaw), r=JSON.parse(originalReviewRaw);
  const s=files[sourcePath].content, old=o.files[sourcePath].content, audit=files["ImportedAudit.lean.txt"].content;
  c("current source pin",pinEq(P(s),sourceExpected));
  c("original source pin",pinEq(P(old),oldSourceExpected));
  c("full audit pin",pinEq(P(audit),auditExpected));
  c("packet source and audit descriptors bind current bytes",pinEq(p.source,sourceExpected)&&pinEq(p.audit,auditExpected));
  const before="  all_goals first | decide | omega\n";
  const inserted="  all_goals unfold MirroredSeventeenRows\n";
  const after=inserted+before;
  c("one original replacement site",old.split(before).length===2);
  c("one inserted line in current source",s.split(inserted).length===2);
  c("exact forward delta",old.replace(before,after)===s);
  c("exact inverse delta",s.replace(after,before)===old);
  c("exact forty-one-byte addition",P(s).bytes-P(old).bytes===41&&P(inserted).bytes===41);
  const repair=JSON.parse(files["SOURCE_REPAIR.json"].content);
  c("documentary delta matches actual bytes",repair.delta.before===before&&repair.delta.after===after&&repair.delta.count===1&&repair.delta.inserted_line===inserted);
  c("documentary source authority is current and prior kept separate",pinEq(repair.original_source,oldSourceExpected)&&pinEq(repair.repaired_source,sourceExpected)&&pinEq(repair.audit_unchanged,auditExpected)&&repair.original_packet===oldPacketExpected.git_blob);
  c("full audit byte identity",audit===o.files["ImportedAudit.lean.txt"].content&&audit===r.full_audit);
  const declarationMatches=t=>Array.from(t.matchAll(/^(private )?(theorem|def) ([A-Za-z_][A-Za-z_0-9']*)/gm));
  const declarations=t=>{const m=declarationMatches(t);return m.map((v,i)=>{const end=i+1<m.length?m[i+1].index:t.indexOf("\nend ",v.index);const body=t.slice(v.index,end<0?t.length:end);const split=body.indexOf(v[2]==="theorem"?" := by":" :=");if(split<0)throw Error("Missing declaration delimiter: "+v[3]);return {private:!!v[1],kind:v[2],name:v[3],header:body.slice(0,split),body,offset:v.index};});};
  const ds=declarations(s), od=declarations(old);
  c("all declaration names and visibilities unchanged",same(ds.map(x=>[x.name,x.kind,x.private]),od.map(x=>[x.name,x.kind,x.private])));
  c("exact expected public theorem inventory",same(ds.filter(x=>x.kind==="theorem"&&!x.private).map(x=>x.name),[endpoint]));
  for(let i=0;i<ds.length;i++)c("unchanged declaration header: "+ds[i].name,ds[i].header===od[i].header);
  const changed=ds.filter((d,i)=>d.body!==od[i].body);
  c("one private declaration body changed",changed.length===1&&changed[0].name==="scalar_mirrored_seven_rows"&&changed[0].private);
  const dc=changed[0], oldDc=od.find(d=>d.name===dc.name);
  c("unchanged finite-case proof before insertion",dc.body.replace(inserted,"")===oldDc.body);
  c("insertion follows all existing substitutions",dc.body.includes("subst t <;> subst r <;> subst q <;> subst ul <;> subst tl <;> subst rl\n"+after));
  c("definition is present and byte-identical",ds.find(x=>x.name==="MirroredSeventeenRows").body===od.find(x=>x.name==="MirroredSeventeenRows").body);
  const publicFile=files["public/"+endpoint+".lean.txt"].content, proofFile=files["proofs/"+endpoint+".lean.txt"].content;
  c("public declaration sidecar unchanged",publicFile===o.files["public/"+endpoint+".lean.txt"].content);
  c("public proof sidecar unchanged",proofFile===o.files["proofs/"+endpoint+".lean.txt"].content);
  c("public theorem body unchanged",ds.find(x=>x.name===endpoint).body===od.find(x=>x.name===endpoint).body);
  c("prior full public type matches with documented terminal LF",r.full_endpoint_type+"\n"===publicFile);
  c("public source assembly matches exact sidecars",s.includes(publicFile.trimEnd()+" := by\n"+proofFile));
  c("original full review binds original pins and endpoint",pinEq(r.packet,oldPacketExpected)&&pinEq(r.source,oldSourceExpected)&&pinEq(r.audit,auditExpected)&&r.module===module&&same(r.endpoints,[module+"."+endpoint]));
  c("original full review count and status remain historical",r.check_count===210&&r.mathematical_finding_count===17&&r.status==="PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING");
  c("unchanged exact Foundation-only import",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
  c("unchanged options and namespace",same(s.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm))&&s.includes("namespace "+module+"\n")&&s.includes("\nend "+module+"\n"));
  const lexical=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/"(?:[^"\\]|\\.)*"/g,'""');
  c("source guard excludes proof placeholders and custom execution",!/\b(sorry|admit|axiom|unsafe|native_decide|elab|run_tac|run_cmd|implemented_by|extern)\b|#eval/.test(lexical));
  c("no new tactic mechanism or resource option",inserted==="  all_goals unfold MirroredSeventeenRows\n"&&s.match(/^set_option maxHeartbeats .+$/m)[0]==="set_option maxHeartbeats 4000000");
  c("full imported audit preserves example and axiom query",audit.includes(r.full_expanded_example)&&audit.includes("#print axioms "+module+"."+endpoint)&&(audit.match(/^example\b/gm)||[]).length===1);
  const failure=JSON.parse(files["context/ORIGINAL_FAILURE.json"].content);
  const manifest=JSON.parse(files["context/ORIGINAL_FAILURE_MANIFEST.json"].content);
  const compileLog=files["context/ORIGINAL_COMPILE.log"].content;
  const logPin={bytes:3018,sha256:"b48363d1bdb653db31c2ac3c0dccadd59183904fc731a9efc2858e84d54ea882",git_blob:"647273b0b652685f6cd50edd2718bcc230971aca"};
  c("exact preserved original compile log",pinEq(P(compileLog),logPin));
  c("exact preserved failure report",pinEq(P(files["context/ORIGINAL_FAILURE.json"].content),{bytes:11172,sha256:"d2e690db663fb62ff5b1b7415307c3184fe834f7d15b1e400fed97640863ed25",git_blob:"ad6d56f400ce3a616649bb7b0927e3c79dcb546b"}));
  c("exact preserved failure manifest",pinEq(P(files["context/ORIGINAL_FAILURE_MANIFEST.json"].content),{bytes:10589,sha256:"a03a888a22a1b54c83eead516347f88f33f068b3008eb1ce8f8e9e59a3f8f440",git_blob:"b454bfb888aaba2eb30cd50878a570f3c3ff4fd2"}));
  c("original run and source candidate are fixed",failure.source_candidate==="dc3228a793e6d297925c73be0557c37d8326ec10"&&failure.run===51940486598&&failure.job===160589671444&&failure.attempt===1&&failure.module===module);
  c("compile failure remains source-original only",failure.compile.exit_code===1&&failure.compile.status==="FAIL"&&failure.compile.seconds===3.9245407119999527&&failure.compile.source_sha256===oldSourceExpected.sha256&&failure.compile.audit_source_sha256===auditExpected.sha256);
  const matches=Array.from(compileLog.matchAll(/\.lean:(\d+):(\d+): error: omega could not prove the goal:/g));
  c("seven exact original diagnostics at one source location",matches.length===7&&matches.every(m=>m[1]==="126"&&m[2]==="29")&&failure.diagnostics.length===7&&failure.diagnostics.every(d=>d.line===126&&d.column===29));
  c("every reported omega error states no usable constraints",(compileLog.match(/No usable constraints found\./g)||[]).length===7);
  c("diagnostic site is the unchanged original final tactic",old.split("\n")[125]===before.trimEnd()&&s.split("\n")[125]===inserted.trimEnd()&&s.split("\n")[126]===before.trimEnd());
  c("original manifest binds the actual log",Object.values(manifest.files).some(d=>pinEq(d,logPin)));
  c("original manifest binds original source and audit",Object.values(manifest.files).some(d=>pinEq(d,oldSourceExpected))&&Object.values(manifest.files).some(d=>pinEq(d,auditExpected)));
  c("manifest retains twenty-four originals and seven absent results",manifest.exact_original_files===24&&manifest.original_member_count===31&&Object.keys(manifest.explicit_absent_members).length===7&&Object.keys(manifest.files).filter(k=>k.startsWith("original/")).length===24);
  c("no compiled object, trace, replay or audit is present in original outcome",[".olean",".trace","replay.json","replay.log","audit.json","audit.log"].every(suffix=>Object.keys(manifest.explicit_absent_members).some(k=>k.endsWith(suffix))));
  c("closed one-shot original custody remains closed",failure.original_intake.log===1&&failure.original_intake.archive===0&&failure.original_intake.status==="CLOSED"&&repair.original_failure_commit==="d98927d625282d8a49329ebec7c886810a0fb6eb");
  c("current repair remains uncompiled",p.status.includes("SOURCE")&&repair.actual_native_status==="Original compile failed; R2 has not run");
  const findings=[
    "The sole current-source change is the 41-byte unfolding line in the already reviewed private finite-case lemma; its exact inverse reconstructs the original source.",
    "The inserted tactic expands the existing MirroredSeventeenRows definition after the original substitutions. It changes proof elaboration only; no row, carry premise, branch selection or arithmetic statement changes.",
    "All private and public headers, the public proof, the seven-row definition, copied helpers and original 33-argument API remain byte-identical.",
    "The complete imported example and axiom query remain byte-identical to the original full1 audit. The original 210+17 report remains bound only to the original source; this report supplies the separate R2 delta binding.",
    "The preserved original diagnostic contains seven failures at line126:29 in the final decide-or-omega tactic. The repair is consistent with those recorded failures, but no successful elaboration or runtime measurement is claimed.",
    "The original rejected output retains its compiler-generated sorryAx information. It supplies no accepted object or proof authority; source guards independently exclude placeholders and new axioms.",
    "The original LOG1/archive0 acquisition is closed and untouched. This review only reads the supplied immutable copies, with no provider reacquisition or old/new native execution.",
    "The result remains a conditional physical statement over the same supplied rows. It does not establish an actual196 occurrence, global orbit, selected exit or recurrence."
  ];
  return {
    schema:"p196-support-mirrored-e17-r2-independent-delta-review-v1",
    status:"PASS_INDEPENDENT_EXACT_SOURCE_DELTA_API_REVIEW_NATIVE_PENDING",
    reviewer:"/root/support_witness_lean",source_author:"/root",
    module,endpoints:[module+"."+endpoint],packet:packetExpected,
    source:sourceExpected,audit:auditExpected,
    original_full_source_review:{...oldReviewExpected,status:r.status,check_count:210,mathematical_finding_count:17,packet:oldPacketExpected,source:oldSourceExpected,audit:auditExpected},
    delta:{before,after,inserted_line:inserted,added_bytes:41,occurrences:1,changed_declaration:dc.name,public_statement_changed:false,public_proof_changed:false,full_audit_changed:false},
    full_endpoint_type:publicFile,full_expanded_example:r.full_expanded_example,full_audit:audit,
    public_arguments:r.public_arguments,
    declaration_headers:ds.map(d=>({name:d.name,kind:d.kind,private:d.private,header:d.header})),
    file_pins:filePins,
    original_failure:{commit:repair.original_failure_commit,report:P(files["context/ORIGINAL_FAILURE.json"].content),manifest:P(files["context/ORIGINAL_FAILURE_MANIFEST.json"].content),compile_log:logPin,candidate:failure.source_candidate,run:failure.run,job:failure.job,attempt:1,compile:failure.compile,diagnostics:failure.diagnostics,explicit_absent_members:manifest.explicit_absent_members,intake:failure.original_intake,root_checks:54,decoder_checks:258,accepted:false},
    check_count:tests.length,checks:tests,all_checks_pass:true,
    finding_count:findings.length,findings,
    execution:{independent_javascript_executed:true,author_programs_executed:false,host_probes:0,provider_original_acquisitions:0,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,carry_assignment_searches:0,orbit_searches:0,ref_mutations:0},
    limitations:["No current R2 native execution has occurred.","The earlier full-source review is reused only for unchanged bytes and mathematical/API context.","Original custody identifiers are verified from the supplied immutable bundle; this review does not claim a new independent provider acquisition or new raw read of all custody files.","No runtime or resource improvement is inferred from the source repair."]
  };
}
