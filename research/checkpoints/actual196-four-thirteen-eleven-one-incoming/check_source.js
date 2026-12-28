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
  const checks=[];
  const test=(name,pass)=>checks.push({name,pass:!!pass});
  const text=k=>input.refs[k].content;
  const json=k=>JSON.parse(text(k));
  const flat=s=>s.replace(/\s+/g,"");
  function rawType(s,n) {
    const re=new RegExp("^(?:private )?theorem "+n+"(?=\\s)","m"),m=re.exec(s);
    if(!m)throw Error("missing theorem "+n);
    const start=m.index+m[0].length,end=s.indexOf(":= by",start);
    if(end<0)throw Error("missing body "+n);
    return s.slice(start,end);
  }
  function declaration(s,n) {
    const ms=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)/gm)];
    const i=ms.findIndex(m=>m[1]===n);if(i<0)throw Error("missing declaration "+n);
    let end=i+1<ms.length?ms[i+1].index:s.length;
    const tail=s.slice(ms[i].index,end),print=tail.indexOf("\n#print ");
    if(print>=0)end=ms[i].index+print;
    return s.slice(ms[i].index,end).replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  }
  function binderNames(raw) {
    const names=[];let i=0;
    while(i<raw.length) {
      while(/\s/.test(raw[i]||"")&&i<raw.length)i++;
      if(raw[i]===":")return names;
      if(raw[i]!=="(")throw Error("unexpected binder syntax");
      const start=++i;let depth=1;
      while(i<raw.length&&depth){if(raw[i]==="(")depth++;if(raw[i]===")")depth--;i++;}
      if(depth)throw Error("unclosed binder");
      const inside=raw.slice(start,i-1),colon=inside.indexOf(":");
      if(colon<0)throw Error("binder type missing");
      names.push(...inside.slice(0,colon).trim().split(/\s+/));
    }
    throw Error("missing conclusion");
  }
  const s=text("source"),a=text("audit"),api=input.api,dep=input.dependency;
  for(const [key,r] of Object.entries(input.refs)) {
    const h=H(r.content);
    test("whole reference "+key,r.complete===true&&r.ref.length===40&&typeof r.path==="string");
    test("full pin "+key,["bytes","sha256","git_blob"].every(k=>h[k]===r.hash[k]));
  }
  test("subject source-only",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_accepted===false);
  test("actual subject commit",api.source_origin===input.source_commit.sha&&api.audit_origin===input.source_commit.sha);
  test("source alias string",typeof api.source_origin==="string"&&api.source.commit===api.source_origin);
  test("audit alias string",typeof api.audit_origin==="string"&&api.audit.commit===api.audit_origin);
  test("source path exact",api.source.path===input.refs.source.path&&api.source.git_blob===H(s).git_blob);
  test("audit path exact",api.audit.path===input.refs.audit.path&&api.audit.git_blob===H(a).git_blob);
  test("single Task50 genuine parent",input.source_commit.parents.length===1&&input.source_commit.parents[0].sha==="f6e4f62330bbcb7acac084924ab45cdc549771b2");
  const imports=[...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]);
  test("two accepted direct imports",JSON.stringify(imports)===JSON.stringify(dep.imports)&&imports.length===2);
  test("source namespace exact",s.includes("namespace "+api.module+"\n")&&s.endsWith("end "+api.module+"\n"));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
    test("source and audit option "+option,s.includes("set_option "+option)&&a.includes("set_option "+option));
  test("no holes/custom axioms",!/\b(sorry|admit|axiom|native_decide)\b/.test(s.replace(/#print axioms[^\n]*/g,"")));
  test("compatible tactics",!/\b(by_contra|norm_num)\b/.test(s)&&!/^\s*decide\s*$/m.test(s));
  test("public endpoint count",(s.match(/^theorem /gm)||[]).length===3&&api.endpoints.length===3);
  test("imported examples count",(a.match(/^example\b/gm)||[]).length===3&&api.explicit_imported_types===3);
  const examples=[...a.matchAll(/^example\b/gm)].map(m=>{const st=m.index+m[0].length;return a.slice(st,a.indexOf(":= by",st));});
  const sizes=[147,165,996],counts=[6,7,9];
  for(let i=0;i<api.endpoints.length;i++) {
    const fq=api.endpoints[i],n=fq.slice(fq.lastIndexOf(".")+1),raw=rawType(s,n);
    test("whole expanded type "+n,examples[i]===raw);
    test("full/raw maps "+n,api.raw_public_types[fq]===raw&&api.raw_expanded_types[fq]===raw&&api.full_public_types[fq]===raw.trim()&&api.full_expanded_types[fq]===raw.trim());
    test("raw UTF8 length "+n,H(raw).bytes===sizes[i]);
    test("complete argument order "+n,JSON.stringify(binderNames(raw))===JSON.stringify(api.argument_order[fq])&&api.explicit_argument_counts[fq]===counts[i]);
    test("exact imported application "+n,a.includes("  exact "+fq+" "+api.argument_order[fq].join(" ")+"\n"));
    test("source and imported axiom commands "+n,s.includes("#print axioms "+n+"\n")&&a.includes("#print axioms "+fq+"\n"));
  }
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
    test("exact map keys "+map,JSON.stringify(Object.keys(api[map]))===JSON.stringify(api.endpoints));
  for(const name of dep.literal_helpers.names)
    test("literal donor "+name,declaration(s,name)===declaration(text("donor"),name));
  let small=declaration(text("donor"),"actual_predecessor");
  for(const [before,after] of dep.adapted_helper.frames){test("unique small-width frame "+before,small.split(before).length===2);small=small.replace(before,after);}
  test("complete small-width adaptation",declaration(s,"actual_predecessor_four")===small);
  for(const [name,needle] of [
    ["physical pair width","(_hL : 2 ≤ L)"],
    ["actual pair width","(hW : 4 ≤ W)"],
    ["main width","(hW : 5 ≤ W)"]
  ])test(name,s.includes(needle));
  const local=declaration(s,"admissible_thirteen_eighteen_impossible");
  test("physical pair both widths",local.includes("by_cases hng : carry p L = 0")&&local.includes("have hg : carry p L = 1"));
  test("NG first pair carry",local.includes("change carry p 1 = 0 at hl1")&&local.includes("change carry p (L-1) = 1 at hh1"));
  test("NG impossible second exact",local.includes("ng_cell p L 1 0 1 18"));
  test("G delayed digit bound exact",local.includes("have hp0 : p 0 = 12")&&local.includes("(12+carry p (L-1))%10 ≤ 3"));
  const lift=declaration(s,"actual196_thirteen_eighteen_impossible");
  test("actual pair positive clock justified",lift.includes("canonical_clock_width_upper k W d hcanon")&&lift.includes("have hk : 0 < k"));
  test("actual pair SAME full join",lift.includes("actual_predecessor_four k W d hk hcanon hW")&&lift.includes("((hjoin 0 (by omega)).trans h0)")&&lift.includes("((hjoin 1 (by omega)).trans h1)"));
  const gp=declaration(s,"growing_four_thirteen_prefix");
  test("G candidate uses high quotient",gp.includes("change u = (p 1+v)/10 at hback")&&gp.includes("have hvb : v ≤ 1"));
  test("G candidate retains named high bit",gp.includes("have hu1 : u = 1")&&gp.includes("rw [hu1] at he1 hback")&&!gp.includes("subst u"));
  test("G candidate prefix exact",gp.includes("p 0 = 13 ∧ p 1 = 18")&&gp.includes("have hp1 : p 1 = 18"));
  for(const name of ["ng_zero_one_eighteen_impossible","ng_zero_one_eleven_scalar","ng_one_one_one_scalar"])
    test("explicit low-bit split "+name,declaration(s,name).includes("rcases haCases with ha0 | ha1"));
  const ng=declaration(s,"nongrowing_four_thirteen_profile");
  test("NG four cells correlated",["ng_cell p L 0 0 0 4","ng_cell p L 1 0 0 13","ng_cell p L 2 0 1 11","ng_cell p L 3 1 1 1"].every(x=>ng.includes(x)));
  test("NG source row exact",flat(ng).includes("[p0,p1,p2,p3]=[2,6,15,10]"));
  test("NG complete low ports",flat(ng).includes("[carryp0,carryp1,carryp2,carryp3,carryp4]=[0,0,0,1,1]"));
  test("NG complete high ports",flat(ng).includes("[carrypL,carryp(L-1),carryp(L-2),carryp(L-3),carryp(L-4)]=[0,0,1,1,0]"));
  for(const n of [4,5,6,7,8])test("width boundary "+n,ng.includes("have hnot"+n+" : L ≠ "+n+" := by"));
  test("small widths use SAME symmetry",ng.includes("have hs := ha.2.2.2.1 0")&&ng.includes("have hs := ha.2.2.2.1 1")&&ng.includes("have hs := ha.2.2.2.1 2"));
  test("width7 shared carry3",ng.includes("have hc3 : carry p 3 = 0")&&ng.includes("change carry p 3 = 1 at hl3"));
  test("width8 shared carry4",ng.includes("have hc4 : carry p 4 = 0")&&ng.includes("change carry p 4 = 1 at hl4"));
  const main=declaration(s,"actual196_four_thirteen_eleven_one_incoming"),raw=rawType(s,"actual196_four_thirteen_eleven_one_incoming");
  test("SAME actual predecessor selected",main.includes("actual_predecessor k W d hk hcanon hW"));
  test("growing excluded on actual predecessor",main.includes("actual196_thirteen_eighteen_impossible (k-1) L p hcanP hL hp0 hp1"));
  test("width equality transported",main.includes("simpa only [nextWidth,if_pos hng] using hnext")&&main.includes("subst L"));
  test("complete SAME return tuple",main.includes("⟨hW9,hk,by omega,p,hcanP,ha,hng,hnext,hjoin,hrow,hlo,hhi⟩"));
  test("main actual clock and width",raw.includes("Canonical (orbit 196 (k-1)) p W")&&raw.includes("(k-1) < k"));
  test("main full column transport",raw.includes("∀ i : Nat, i < W →")&&raw.includes("nextColumns (columnSum p W) W i = columnSum d W i"));
  test("main no extra branch guard",binderNames(raw).length===9);
  for(const n of ["folded_carry_transition","carry_bounded","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","value_injective","canonical_exists","representation_next","numeric196_width_bounds","decimalLength_of_canonical"])
    test("complete Foundation supplier "+n,new RegExp("(?:theorem|def) "+n+"\\b").test(text("foundation")));
  for(const row of dep.accepted_import_rows){
    const key=row.module===dep.imports[0]?"foundation":"prefix";
    test("accepted supplier source "+row.module,row.source.bytes===input.refs[key].hash.bytes&&row.source.sha256===input.refs[key].hash.sha256&&typeof row.accepted_key==="string");
  }
  const ctx=json("task50_api"),ctxName="actual196_nine_seven_three_four_incoming",ctxFq=ctx.module+"."+ctxName,ctxRaw=rawType(text("task50_source"),ctxName);
  test("Task50 full current raw API",ctx.raw_public_types[ctxFq]===ctxRaw&&ctx.raw_expanded_types[ctxFq]===ctxRaw);
  test("Task50 explicit full audit",text("task50_audit").includes("example"+ctxRaw+":= by"));
  test("Task50 same predecessor application",ctxRaw.includes("Canonical (orbit 196 (k-1)) p W")&&flat(ctxRaw).includes("[4,13,11,1]"));
  test("Task50 no uncompiled import",!imports.includes(ctx.module)&&dep.context.imported===false);
  const cr=json("task50_review");
  test("Task50 genuine separate status",cr.schema==="p196-independent-source-api-review-v1"&&cr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&cr.native_acceptance===false);
  test("Task50 genuine same source",cr.source.commit===input.refs.task50_source.ref&&cr.source.git_blob===input.refs.task50_source.hash.git_blob);
  test("Task50 genuine same full interface",cr.raw_public_types[ctxFq]===ctxRaw&&cr.raw_expanded_types[ctxFq]===ctxRaw);
  const historical=rawType(text("historical_dedup"),"phase49_thirteen_eighteen_impossible");
  test("historical result is phase49-specific",historical.includes("q∈terminalDomain 49")&&historical.includes("dst.getD 3 0=13")&&historical.includes("dst.getD 4 0=18"));
  test("historical result not imported",!s.includes("W20ScalarT240"));
  test("bounded consultation disclosed",dep.consultation.agent==="/root/verification_access"&&dep.consultation.scope.includes("Three direct bounded algebra"));
  test("no native/original/workflow actions",Object.values(input.operations).every(v=>v===0));
  const failures=checks.filter(c=>!c.pass);
  return {schema:"p196-source-author-check-v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY",module:api.module,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,native_acceptance:false,qualification:"Source/API/provenance checks only; no Lean execution or independent whole-module review."};
}

module.exports = {checkSource, hashText:H};
