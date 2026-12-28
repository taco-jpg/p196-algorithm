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
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass});
 const text=name=>input.refs[name].content,flat=s=>s.replace(/\s+/g,"");
 const S=text("source"),A=text("audit"),api=input.api,mod=api.module;
 const names=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 const fq=names.map(x=>mod+"."+x);
 const rawType=(s,n)=>{const at=s.indexOf("theorem "+n);if(at<0)throw Error("Missing theorem "+n);const start=at+8+n.length,end=s.indexOf(":= by",start);if(end<0)throw Error("Missing theorem body "+n);return s.slice(start,end);};
 function declaration(s,n){
   const all=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)],i=all.findIndex(x=>x[1]===n);if(i<0)throw Error("Missing declaration "+n);
   let body=s.slice(all[i].index,all[i+1]?.index??s.length);
   const stop=body.search(/\n(?:#print |end )/);if(stop>=0)body=body.slice(0,stop);
   return body.replace(/\n\/--[\s\S]*?-\/\s*$/,"").trim();
 }
 function binderNames(raw){
   const names=[];let i=0;
   while(i<raw.length){while(i<raw.length&&/\s/.test(raw[i]))i++;if(raw[i]===":")return names;if(raw[i]!=="(")throw Error("Unexpected binder");
    const start=++i;let depth=1;while(i<raw.length&&depth){if(raw[i]==="(")depth++;if(raw[i]===")")depth--;i++;}
    if(depth)throw Error("Unclosed binder");const body=raw.slice(start,i-1),colon=body.indexOf(":");if(colon<0)throw Error("Missing binder type");
    names.push(...body.slice(0,colon).trim().split(/\s+/));}
   throw Error("Missing conclusion");
 }
 for(const [name,r]of Object.entries(input.refs)){
   test("whole byte/SHA/Git "+name,JSON.stringify(H(r.content))===JSON.stringify(r.hash));
   test("ordinary immutable origin "+name,/^[0-9a-f]{40}$/.test(r.ref)&&typeof r.path==="string"&&r.complete===true);
 }
 test("exact two imports",JSON.stringify([...S.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(input.dependency.imports));
 test("direct accepted import closure",input.dependency.imports.length===2&&input.dependency.accepted_import_rows.every(x=>input.dependency.imports.includes(x.module)));
 test("single candidate audit import",A.startsWith("import "+mod+"\n"));
 test("two exact public names",JSON.stringify(names)===JSON.stringify(["actual196_one_three_seven_fifteen_incoming","actual196_two_six_fifteen_ten_return_frontier"]));
 test("numeric imported endpoint count",api.explicit_imported_types===2);
 test("exact endpoint inventory",JSON.stringify(api.endpoints)===JSON.stringify(fq));
 test("22 complete declarations",[...S.matchAll(/^(?:private )?(?:theorem|def|abbrev) /gm)].length===22);
 test("no proof gap or unsupported tactic",!/\b(?:sorry|admit|native_decide|by_contra|norm_num)\b/.test(S+A));
 test("no newly declared axiom or opaque",!/^\s*(?:axiom|opaque|constant)\s/m.test(S+A));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])test("literal source/audit option "+option,S.includes("set_option "+option)&&A.includes("set_option "+option));
 const examples=[...A.matchAll(/^example(?=\s)/gm)];
 test("two expanded examples",examples.length===2);
 for(let i=0;i<names.length;i++){
   const name=names[i],endpoint=fq[i],raw=rawType(S,name),trim=raw.trim(),x=examples[i],end=A.indexOf(":= by",x.index),araw=A.slice(x.index+7,end),args=binderNames(raw);
   test("full source/audit type "+name,raw===araw);
   for(const key of ["raw_public_types","raw_expanded_types"])test(key+" "+name,api[key][endpoint]===raw);
   for(const key of ["full_public_types","full_expanded_types"])test(key+" "+name,api[key][endpoint]===trim);
   test("nine actual caller binders "+name,args.length===9&&JSON.stringify(args)===JSON.stringify(api.argument_order[endpoint])&&api.explicit_argument_counts[endpoint]===9);
   test("complete exact caller "+name,A.includes("exact "+endpoint+" "+args.join(" ")+"\n"));
   test("explicit source/audit axiom commands "+name,S.includes("#print axioms "+name)&&A.includes("#print axioms "+endpoint));
 }
 test("source pin",JSON.stringify(H(S))===JSON.stringify(api.source_pin));
 test("audit pin",JSON.stringify(H(A))===JSON.stringify(api.audit_pin));
 for(const name of input.dependency.literal_helpers.names)test("literal whole helper "+name,declaration(S,name)===declaration(text("donor"),name));
 test("12 reused helper bodies",input.dependency.literal_helpers.names.length===12&&input.dependency.literal_helpers.new_proof_credit===false);
 const partialNames=[...text("partial").matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 test("19 partial declarations retained",partialNames.length===19&&partialNames.every(name=>declaration(S,name)===declaration(text("partial"),name)));
 const generic=rawType(S,names[0]),frontier=rawType(S,names[1]),G=flat(generic),F=flat(frontier);
 test("raw interface lengths",H(generic).bytes===1058&&H(frontier).bytes===1818);
 test("generic actual canonical hypothesis",G.includes("Canonical(orbit196k)dW"));
 test("generic SAME previous actual row",G.includes("Canonical(orbit196(k-1))pL"));
 test("generic width and bit relation",G.includes("9≤L∧L+1=W∧a≤1"));
 test("generic complete joined map",G.includes("∀i:Nat,i<W→nextColumns(columnSumpL)Li=columnSumdWi"));
 test("generic full row",G.includes("[10,2+9*a,5,9]"));
 test("generic low carry ports",G.includes("[0,1,a,0,0]"));
 test("generic reflected carry ports",G.includes("[1,a,0,1,1]"));
 test("frontier SAME first canonical row",F.includes("Canonical(orbit196(k-1))pW"));
 test("frontier literal second clock",F.includes("Canonical(orbit196((k-1)-1))qL"));
 test("frontier strict adjacent clocks",F.includes("(k-1)<k∧((k-1)-1)<(k-1)"));
 test("both full actual joins",F.includes("∀i:Nat,i<W→nextColumns(columnSumpW)Wi=columnSumdWi")&&F.includes("∀i:Nat,i<W→nextColumns(columnSumqL)Li=columnSumpWi"));
 test("both actual widths",F.includes("nextWidth(columnSumpW)W=W")&&F.includes("nextWidth(columnSumqL)L=W"));
 test("both admissibility statements",F.includes("AdmissibleW(columnSumpW)")&&F.includes("AdmissibleL(columnSumqL)"));
 for(const row of ["[1,3,7,15]","[0,0,0,0,1]","[0,0,0,1,0]","[10,2+9*a,5,9]","[0,1,a,0,0]","[1,a,0,1,1]"])test("retained full frontier row "+row,F.includes(row));
 test("both terminal bit choices remain",F.includes("a≤1")&&!F.includes("a=0")&&!F.includes("a=1"));
 const main=flat(declaration(S,names[1]));
 test("generic theorem applied to SAME p",main.includes("actual196_one_three_seven_fifteen_incoming(k-1)WphcanPhWhp0hp1hp2hp3"));
 test("nongrowing actual width transport",main.includes("simpaonly[nextWidth,if_poshng]usinghnext")&&main.includes("substM"));
 const force=flat(declaration(S,"two_six_fifteen_forces_nongrowing"));
 test("growing first branch excluded by third bound",force.includes("h2,hp1,hl2")&&force.includes("(4+9*a+b)%10≤5"));
 const profile=declaration(S,"growing_one_three_seven_fifteen_profile");
 for(const L of [4,5,6,7,8])test("actual-array width overlap "+L,profile.includes("have hnot"+L+" : L ≠ "+L));
 test("odd center retained",profile.includes("ha.2.2.2.2 3")&&profile.includes("rw [hp3] at hcentral"));
 test("width-eight carry collision retained",flat(profile).includes("havehh4:carryp(L-4)=1:=ht1")&&flat(profile).includes("havehc4:carryp4=1"));
 test("non-growing impossible for outer one",declaration(S,names[0]).includes("DecimalPrefixObstruction.no_overflow_outer_ge_two"));
 test("accepted prefix interface reused",text("prefix").includes("theorem no_overflow_outer_ge_two"));
 test("upstream full-source genuine distinct",JSON.parse(text("task51_review")).status==="SOURCE_API_PASS_NATIVE_PENDING"&&input.dependency.context.imported===false);
 test("new native acceptance absent",api.native_accepted===false&&input.dependency.native_acceptance===false);
 test("no current native or census operation",Object.values(input.operations).every(x=>x===0));
 return {schema:"p196-source-only-author-checks-v1",subject:input.task,source_commit:input.source_commit,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,lean_compiled:false,independent_review:false,native_accepted:false,scalar_census_count:0};
}
if(typeof module!=="undefined")module.exports={checkSource,H};
