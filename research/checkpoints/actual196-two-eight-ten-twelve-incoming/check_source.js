function makeEvidenceUtilities() {
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const rot=(v,n)=>(v>>>n)|(v<<(32-n));
  function sha256(input){
    const n=input.length, size=Math.ceil((n+9)/64)*64, b=new Uint8Array(size);b.set(input);b[n]=128;
    const dv=new DataView(b.buffer);dv.setUint32(size-8,Math.floor(n/0x20000000),false);dv.setUint32(size-4,(n*8)>>>0,false);
    const h=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]),w=new Uint32Array(64);
    for(let off=0;off<size;off+=64){
      for(let i=0;i<16;i++)w[i]=dv.getUint32(off+i*4,false);
      for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rot(x,7)^rot(x,18)^(x>>>3))+w[i-7]+(rot(y,17)^rot(y,19)^(y>>>10)))>>>0;}
      let [a,c,d,e,f,g,j,k]=h;
      for(let i=0;i<64;i++){const t1=(k+(rot(f,6)^rot(f,11)^rot(f,25))+((f&g)^(~f&j))+K[i]+w[i])>>>0,t2=((rot(a,2)^rot(a,13)^rot(a,22))+((a&c)^(a&d)^(c&d)))>>>0;k=j;j=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
      const out=[a,c,d,e,f,g,j,k];for(let i=0;i<8;i++)h[i]=(h[i]+out[i])>>>0;
    }
    return Array.from(h,x=>x.toString(16).padStart(8,"0")).join("");
  }
  function utf8encode(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return Uint8Array.from(a);}
  function utf8decode(b){const parts=[];let buf=[];for(let i=0;i<b.length;){let n=b[i++];if(n>=128){let more,min;if(n>=194&&n<=223){more=1;min=128;n&=31;}else if(n>=224&&n<=239){more=2;min=2048;n&=15;}else if(n>=240&&n<=244){more=3;min=65536;n&=7;}else throw Error("Invalid UTF8 lead");if(i+more>b.length)throw Error("Truncated UTF8");for(let j=0;j<more;j++){const v=b[i++];if((v&192)!==128)throw Error("Invalid UTF8 continuation");n=(n<<6)|(v&63);}if(n<min||n>0x10ffff||(n>=0xd800&&n<=0xdfff))throw Error("Invalid UTF8 scalar");}if(n<=65535)buf.push(n);else{n-=65536;buf.push(0xd800+(n>>>10),0xdc00+(n&1023));}if(buf.length>=4096){parts.push(String.fromCharCode(...buf));buf=[];}}if(buf.length)parts.push(String.fromCharCode(...buf));return parts.join("");}
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",table=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
  function b64decode(raw){const s=raw.replace(/\s/g,"");if(s.length%4)throw Error("Invalid base64 length");const out=new Uint8Array(s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0));let p=0;for(let i=0;i<s.length;i+=4){const a=table[s.charCodeAt(i)],b=table[s.charCodeAt(i+1)],c=s[i+2]==="="?0:table[s.charCodeAt(i+2)],d=s[i+3]==="="?0:table[s.charCodeAt(i+3)];if(a<0||b<0||c<0||d<0)throw Error("Invalid base64 character");const v=(a<<18)|(b<<12)|(c<<6)|d;if(p<out.length)out[p++]=(v>>>16)&255;if(p<out.length)out[p++]=(v>>>8)&255;if(p<out.length)out[p++]=v&255;}return out;}
  const crcTable=new Uint32Array(256);for(let n=0;n<256;n++){let c=n;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);crcTable[n]=c>>>0;}
  function crc32(b){let c=0xffffffff;for(let i=0;i<b.length;i++)c=crcTable[(c^b[i])&255]^(c>>>8);return(c^0xffffffff)>>>0;}
  function indexZip(bytes){
    const dv=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),u16=o=>dv.getUint16(o,true),u32=o=>dv.getUint32(o,true);
    const safe=p=>p&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>x===".."||x===".")&&!/^[A-Za-z]:/.test(p);
    let end=-1;for(let i=bytes.length-22;i>=Math.max(0,bytes.length-65557);i--)if(u32(i)===0x06054b50&&i+22+u16(i+20)===bytes.length){end=i;break;}
    if(end<0||u16(end+4)||u16(end+6)||u16(end+8)!==u16(end+10))throw Error("ZIP end/disk");
    const count=u16(end+10),size=u32(end+12),central=u32(end+16);if(count===65535||size===0xffffffff||central===0xffffffff||central+size!==end)throw Error("ZIP64/directory extent");
    const entries=[],seen=new Set();let at=central,total=0;
    for(let i=0;i<count;i++){
      if(u32(at)!==0x02014b50)throw Error("ZIP central signature");
      const flags=u16(at+8),method=u16(at+10),crc=u32(at+16),compressed=u32(at+20),length=u32(at+24),nl=u16(at+28),el=u16(at+30),cl=u16(at+32),disk=u16(at+34),attrs=u32(at+38),local=u32(at+42);
      const path=utf8decode(bytes.subarray(at+46,at+46+nl)),type=(attrs>>>16)&0o170000;
      if(flags&1||disk||![0,8].includes(method)||!safe(path)||seen.has(path)||![0,0o100000].includes(type)||path.endsWith("/"))throw Error("Unsafe/nonregular ZIP entry "+path);
      if(u32(local)!==0x04034b50||u16(local+6)!==flags||u16(local+8)!==method)throw Error("ZIP local header");
      const lnl=u16(local+26),lel=u16(local+28),data=local+30+lnl+lel;if(utf8decode(bytes.subarray(local+30,local+30+lnl))!==path||data+compressed>central)throw Error("ZIP local path/extent");
      entries.push({path,method,flags,crc32:crc.toString(16).padStart(8,"0"),bytes:length,compressed_bytes:compressed,local_offset:local,data_offset:data});
      seen.add(path);total+=length;at+=46+nl+el+cl;
    }
    if(at!==end)throw Error("ZIP count mismatch");const sorted=entries.slice().sort((a,b)=>a.local_offset-b.local_offset);for(let i=1;i<sorted.length;i++)if(sorted[i].local_offset<sorted[i-1].data_offset+sorted[i-1].compressed_bytes)throw Error("ZIP overlap");
    return{format:"ORIGINAL_GITHUB_ZIP",bytes:bytes.length,count,uncompressed_bytes:total,central_offset:central,entries};
  }
  return{sha256,utf8encode,utf8decode,b64decode,crc32,indexZip};
}

function defsSha1(bytes) {
  const n=bytes.length, padded=new Uint8Array(((n+9+63)>>6)<<6);
  padded.set(bytes);padded[n]=128;
  const bits=n*8;
  for(let i=0;i<8;i++)padded[padded.length-1-i]=Math.floor(bits/2**(8*i))&255;
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n)),w=new Uint32Array(80);
  for(let off=0;off<padded.length;off+=64){
    for(let i=0;i<16;i++)w[i]=(padded[off+4*i]<<24)|(padded[off+4*i+1]<<16)|(padded[off+4*i+2]<<8)|padded[off+4*i+3];
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}
      const v=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=v;}
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function defsGitBlob(bytes, U) {
  const prefix=U.utf8encode("blob "+bytes.length+"\0"),all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return defsSha1(all);
}
const _U = makeEvidenceUtilities();
function H(text){const b=_U.utf8encode(text);return {bytes:b.length,sha256:_U.sha256(b),git_blob:defsGitBlob(b,_U)};}

function checkSource(input) {
  const checks = [];
  function test(name, value) { checks.push({name, pass: value === true}); }
  function content(name) { const r = input.refs[name]; if (!r || typeof r.content !== "string") throw Error("missing full input "+name); return r.content; }
  function json(name) { return JSON.parse(content(name)); }
  function rawType(text, name) { const marker = "theorem "+name; const start = text.indexOf(marker); if(start<0)throw Error("missing theorem "+name); const after=start+marker.length; const end=text.indexOf(":=",after); if(end<0)throw Error("missing type delimiter "+name); return text.slice(after,end); }
  function flat(text) { return text.replace(/\s+/g,""); }
  const source=content("source"), audit=content("audit"), api=json("api"), dep=json("dependency");
  const fq=api.module+".actual196_two_eight_ten_twelve_incoming";
  const raw=rawType(source,"actual196_two_eight_ten_twelve_incoming");
  const exampleStart=audit.indexOf("example"); if(exampleStart<0)throw Error("missing explicit imported example");
  const importedRaw=audit.slice(exampleStart+7,audit.indexOf(":=",exampleStart));
  for(const [name,r] of Object.entries(input.refs)) {
    const p=H(r.content);
    test("full ordinary input pins: "+name,["bytes","sha256","git_blob"].every(k=>p[k]===r.hash[k]));
  }
  test("source origin exact",input.source_origin==="8cb8efd413f78f950a90371d3e1eff7d712a4b46" && input.refs.source.ref===input.source_origin);
  test("audit origin exact",input.audit_origin==="be3af7048473add072559c9abdeaaa71f7ebc9c4" && input.refs.audit.ref===input.audit_origin);
  test("source parent is actual Task46 author final",input.source_commit.parents.length===1 && input.source_commit.parents[0].sha==="3112a436de7002637c15338ea3ca7d1c86932f50");
  test("source commit tree actual",input.source_commit.sha===input.source_origin && input.source_commit.tree.sha==="0e7bc05fe15392ce3093e2d2c30388638ac6c378");
  test("one public declaration",(source.match(/^theorem /gm)||[]).length===1);
  test("twenty private declarations",(source.match(/^private (?:theorem|def|abbrev) /gm)||[]).length===20);
  test("source no admitted proof or added axiom",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(source.replace(/#print axioms[^\n]*/g,"")));
  test("source avoids known unavailable tactics",!/\b(?:by_contra|norm_num)\b/.test(source));
  test("no standalone decide after rewrites",!/^\s+decide\s*$/m.test(source));
  test("exact direct imports",JSON.stringify((source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)))===JSON.stringify(api.direct_dependencies));
  test("only retained Foundation and Prefix imports",JSON.stringify(api.direct_dependencies)===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
  test("audit imports exact candidate",(audit.match(/^import .+$/gm)||[]).join("\n")==="import "+api.module);
  test("raw source/audit types literal",raw===importedRaw);
  test("one explicit imported example",(audit.match(/^example\b/gm)||[]).length===1);
  test("audit source-endpoint axiom command",(audit.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+fq);
  test("audit has no extra theorem declaration",!/^theorem /m.test(audit));
  test("complete raw type length",H(raw).bytes===1923);
  test("complete trimmed type length",H(raw.trim()).bytes===1917);
  for(const key of ["full_public_types","full_expanded_types"])test(key+" complete",Object.keys(api[key]).length===1 && api[key][fq]===raw.trim());
  for(const key of ["raw_public_types","raw_expanded_types"])test(key+" complete",Object.keys(api[key]).length===1 && api[key][fq]===raw);
  const args=["k","W","a","b","d","hcanon","hW","hab","hbb","h0","h1","h2","h3"];
  test("full caller order",JSON.stringify(api.argument_order[fq])===JSON.stringify(args));
  test("thirteen explicit callers",api.explicit_argument_counts[fq]===13);
  test("audit uses full caller list",audit.includes("exact "+fq+"\n    "+args.join(" ")));
  test("all endpoint count fields explicit one",api.full_type_count===1&&api.full_endpoint_count===1&&api.explicit_imported_types===1);
  test("candidate source-only status",api.source_status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false);
  test("source hash binding",["bytes","sha256","git_blob"].every(k=>H(source)[k]===api.source[k]));
  test("audit hash binding",["bytes","sha256","git_blob"].every(k=>H(audit)[k]===api.audit[k]));
  test("source path",input.refs.source.path.endsWith("/"+api.source.path));
  test("audit path",input.refs.audit.path.endsWith("/"+api.audit.path));
  test("twelve copied helpers",input.literal_helpers.length===12&&dep.literal_donor.helpers.length===12);
  for(const h of input.literal_helpers) {
    test("literal helper "+h.name,content("donor").includes(h.text)&&source.includes(h.text)&&["bytes","sha256","git_blob"].every(k=>H(h.text)[k]===h[k]));
  }
  test("donor pin exact",dep.literal_donor.ref===input.refs.donor.ref&&["bytes","sha256","git_blob"].every(k=>dep.literal_donor[k]===input.refs.donor.hash[k]));
  for(const [i,key] of ["foundation","prefix"].entries()) {
    const r=input.refs[key], s=dep.direct_imports[i];
    test("direct supplier source pin "+key,s.ref===r.ref&&s.path===r.path&&["bytes","sha256","git_blob"].every(k=>s[k]===r.hash[k]));
    test("direct supplier accepted metadata "+key,s.accepted_provider.module===s.module&&s.accepted_provider.source.sha256===r.hash.sha256&&s.accepted_provider.acceptance_kind!=="SOURCE_API_PASS_NATIVE_PENDING");
  }
  const f=flat(raw), body=source.slice(source.indexOf("theorem actual196_two_eight_ten_twelve_incoming"));
  test("actual196 canonical premise",f.includes("Canonical(orbit196k)dW"));
  test("all four target columns",["columnSumdW0=2","columnSumdW1=8","columnSumdW2=10+2*a","columnSumdW3=6+5*a+2*b"].every(x=>f.includes(x)));
  test("one SAME canonical predecessor",f.includes("∃p:Nat→Nat,∃L:Nat,Canonical(orbit196(k-1))pL"));
  test("strict preceding clock",f.includes("0<k∧(k-1)<k"));
  test("admissibility retained",f.includes("AdmissibleL(columnSumpL)"));
  test("full width map retained",f.includes("nextWidth(columnSumpL)L=W"));
  test("full column join retained",f.includes("(∀i:Nat,i<W→nextColumns(columnSumpL)Li=columnSumdWi)"));
  test("common source width six",f.includes("AdmissibleL(columnSumpL)∧6≤L"));
  test("target width seven",f.includes(":7≤W∧"));
  test("nongrowing branch width and carry",f.includes("L=W∧carry(columnSumpL)L=0∧7≤L"));
  test("nongrowing exterior retained",f.includes("[1,4,5+a,3+2*a+b]"));
  test("nongrowing low retained",f.includes("=[0,0,0,0,0]"));
  test("nongrowing high retained",f.includes("=[0,0,0,0,a]"));
  test("nongrowing central boundary",f.includes("(L=7→a=0∧b=1)"));
  test("growing branch width and carry",f.includes("L+1=W∧carry(columnSumpL)L=1"));
  test("all four growing bits retained",f.includes("∃uvwt:Nat,u≤1∧v≤1∧w≤1∧t≤1"));
  test("growing exterior retained",f.includes("[11,6+9*u,4+2*a+9*v,2+3*a+2*b+9*w]"));
  test("growing low retained",f.includes("=[0,1,u,v,w]"));
  test("growing high retained",f.includes("=[1,u,v,w,t]"));
  test("growing width-six boundary",f.includes("(L=6→a=0∧b=1∧v=w∧t=u)"));
  test("growing width-seven boundary",f.includes("(L=7→w=a∧t=v)"));
  test("canonical predecessor selected once",(body.match(/actual_predecessor k W d/g)||[]).length===1);
  test("both proof branches retained",body.includes("Or.inl")&&body.includes("Or.inr"));
  test("all four original joins used",[0,1,2,3].every(i=>body.includes("(hjoin "+i+" (by omega)).trans h"+i)));
  test("growing terminal bit preserved",source.includes("let t := carry p (L-4)")&&source.includes("hback3 he3"));
  test("width-six carry overlap uses low2",source.includes("have hcarryIndex : L-4 = 2 := by omega")&&source.includes("simpa only [hcarryIndex] using hl2"));
  test("width-seven carry overlap uses low3",source.includes("have hcarryIndex : L-4 = 3 := by omega")&&source.includes("simpa only [hcarryIndex] using hl3"));
  const oldApi=json("task46_api"), oldName="actual196_four_seventeen_zero_five_incoming";
  const oldRaw=rawType(content("task46_source"),oldName), oldFq=oldApi.module+"."+oldName;
  test("Task46 complete interface literal",oldApi.raw_public_types[oldFq]===oldRaw&&oldApi.raw_expanded_types[oldFq]===oldRaw);
  test("Task46 same target retained",flat(oldRaw).includes("[2,8,10+2*a,6+5*a+2*b]"));
  test("Task46 source is a reference, not import",!source.includes("import "+oldApi.module));
  const review=json("task46_review");
  test("Task46 genuine status exact",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false);
  test("Task46 genuine current source",review.source.commit==="1b87c2835c4d1bd57554e52148f95df315c4db55"&&review.source.git_blob===input.refs.task46_source.hash.git_blob);
  test("Task46 genuine full interface",review.raw_public_types[oldFq]===oldRaw&&review.raw_expanded_types[oldFq]===oldRaw);
  test("bounded consultation attributed",dep.consultation.agent==="/root/native117_retry"&&dep.consultation.scope.includes("Only the new fourth growing scalar"));
  test("no native or original operations",Object.values(input.operations).every(x=>x===0));
  const auditRepair=json("audit_presentation_repair");
  test("audit presentation frames only",auditRepair.frames.length===2&&auditRepair.source_changed===false&&auditRepair.public_type_changed===false&&auditRepair.audit_full_type_changed===false&&auditRepair.audit_rhs_proof_changed===false);
  test("audit correction source unchanged",auditRepair.source.git_blob===H(source).git_blob&&auditRepair.current_audit.git_blob===H(audit).git_blob);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-source-author-check-v1",module:api.module,status:failed.length?"FAIL":"PASS_SOURCE_ONLY",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed,native_acceptance:false,qualification:"Source/API/provenance checks only. No Lean invocation or independent whole-module review."};
}

module.exports = {checkSource, hashText:H};
