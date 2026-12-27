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


function reviewW11(I,T,H) {
const a=[], C=(name,pass)=>a.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const api=JSON.parse(T.api),fr=JSON.parse(T.frames).frames,ns=api.module,before=T.before,after=T.after,audit=T.audit;
function publicTypes(t){const o={};for(const m of t.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){o[ns+"."+m[1]]=t.slice(m.index+m[0].length,t.indexOf(":=",m.index));}return o;}
function auditTypes(t){return [...t.matchAll(/^example\b/gm)].map(m=>t.slice(m.index+m[0].length,t.indexOf(":=",m.index)));}
function block(t,name){const b=t.indexOf("private theorem "+name),rest=t.slice(b+1),m=/\n(?:private )?theorem /.exec(rest),e=m?b+1+m.index:-1;return t.slice(b,e<0?t.length:e);}
const old=publicTypes(before),now=publicTypes(after),ex=auditTypes(audit),names=Object.keys(now);
C("actual_source_core",I.sourceActual.sha===api.source_origin_commit&&I.sourceActual.parents.length===1&&I.sourceActual.parents[0].sha==="2a56009dd7c9678f91238fe75a08ac169a6ff66d");
C("actual_source_leaf",I.sourceLeaf.sha===H(after).git_blob&&I.sourceLeaf.size===H(after).bytes&&I.sourceLeaf.type==="blob"&&I.sourceLeaf.mode==="100644");
C("original_audit_authority",api.audit_origin_commit==="0deb5686023c895e8702182f240da76c662602a9"&&api.audit_origin_path==="research/checkpoints/serotine95-actual196-width-eleven-profile/sources/ImportedAudit.lean.txt"&&I.auditSha===H(audit).git_blob);
C("current_source_pin",eq(H(after),api.source_pin));
C("original_audit_pin",eq(H(audit),api.audit_pin));
C("accepted_foundation_source",["bytes","sha256","git_blob"].every(k=>H(T.foundation)[k]===I.acceptedFoundation.source[k]));
C("actual_foundation_leaf",I.foundationLeaf.sha===H(T.foundation).git_blob&&I.foundationLeaf.size===H(T.foundation).bytes);
C("two_measured_frames",fr.length===2);
let fwd=before;for(const f of fr){C("unique_old_frame_"+f.id,fwd.split(f.before).length===2);fwd=fwd.replace(f.before,f.after);}C("entire_forward_source",fwd===after);
let inv=after;for(const f of [...fr].reverse()){C("unique_new_frame_"+f.id,inv.split(f.after).length===2);inv=inv.replace(f.after,f.before);}C("entire_inverse_source",inv===before);
C("two_original_endpoints",names.length===2&&eq(Object.keys(old),names)&&ex.length===2&&eq(api.endpoints.map(e=>e.name),names));
C("public_raw_literal",eq(old,now));
for(let j=0;j<names.length;j++){const n=names[j];C("full_audit_"+j,now[n]===ex[j]);C("four_complete_api_maps_"+j,api.raw_public_types[n]===now[n]&&api.raw_expanded_types[n]===ex[j]&&api.full_public_types[n]===now[n].trim()&&api.full_expanded_types[n]===ex[j].trim());C("exact_caller_"+j,audit.includes("exact "+n+"\n    "+api.endpoints[j].callers.join(" "))&&api.endpoints[j].callers.length===[3,5][j]);}
C("only_accepted_foundation_import",eq([...after.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
C("no_unjustified_proof_primitive",!/\b(?:sorry|admit|axiom|native_decide|unsafe|noncomputable)\b/.test(after));
C("ordinary_comment_before_scoped_option",!after.includes("/-- New")&&after.includes("-/\nset_option maxRecDepth 100000 in\nprivate theorem finite_width_eleven_window"));
C("finite_window_primitive_bounds",block(after,"finite_width_eleven_window").includes("10000000000 ≤ orbit 7436 (12 + (j : Nat)) ∧")&&!block(after,"finite_width_eleven_window").includes("decimalLength"));
C("same_nineteen_index_and_conclusion",block(after,"finite_width_eleven_window").includes("∀ j : Fin 19")&&block(after,"finite_width_eleven_window").includes("(j : Nat) = 4 ∨ (j : Nat) = 5 := by\n  decide"));
C("value_definition_used",T.foundation.includes("def value (d : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | L + 1 => value d L + d L * 10 ^ L"));
C("canonical_projection_contract",T.foundation.includes("0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"));
C("structural_reverse_and_orbit",T.foundation.includes("def reverse10 (n : Nat) : Nat := reverseFuel n n 0")&&T.foundation.includes("def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)"));
C("upper_bound_induction",block(after,"value_lt_ten_pow").includes("have hprev := ih (fun i hi => hd i (by omega))")&&block(after,"value_lt_ten_pow").includes("have hmul := Nat.mul_le_mul_right (10^L) htop")&&block(after,"value_lt_ten_pow").includes("rw [Nat.pow_succ]\n      omega"));
C("lower_bound_positive_top_digit",block(after,"canonical_width_eleven_bounds").includes("simpa only [Nat.reduceSub] using hc.2.2.1")&&block(after,"canonical_width_eleven_bounds").includes("Nat.mul_le_mul_right 10000000000 hlead"));
C("both_numeric_bounds_same_canonical",block(after,"canonical_width_eleven_bounds").includes("value_lt_ten_pow d 11 hc.2.1")&&block(after,"canonical_width_eleven_bounds").includes("simpa only [hc.2.2.2] using And.intro hl hu"));
C("same_clock_transport",fr[1].after.includes("rw [← orbit_from_three (12 + (j : Nat)), hclock]")&&fr[1].after.includes("exact canonical_width_eleven_bounds (orbit 196 k) d hcanon"));
C("width_window_from_accepted_api",T.foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&after.includes("have hklo : 15 ≤ k := by omega")&&after.includes("have hkhi : k ≤ 33 := by omega"));
for(const n of ["orbit_nineteen","orbit_twenty","canonical_nineteen","canonical_twenty","canonical_outer_eq"]){C("literal_unchanged_"+n,block(before,n)===block(after,n));}
const r=I.authorRows;C("author_nineteen_rows_only_qualified",r.length===19&&r.every((v,j)=>v.j===j&&v.clock196===15+j&&v.orbit7436_offset===12+j)&&eq(r.filter(v=>v.inside).map(v=>v.j),[4,5]));
C("source_not_native_accepted",api.native_acceptance===false&&I.originalFailure.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&I.originalFailure.partition.accepted.length===0);
C("axiom_prints_both_endpoints",names.every(n=>after.includes("#print axioms "+n)&&audit.includes("#print axioms "+n)));
return a;
}

export function assembleW11Review(staticInput,references,contents){
 const I=JSON.parse(JSON.stringify(staticInput)),T={};
 for(const r of references){const s=contents[r.key];if(typeof s!=="string")throw Error("Missing whole reference "+r.path);const h=H(s);if(!["bytes","sha256","git_blob"].every(k=>h[k]===r[k]))throw Error("Reference mismatch "+r.path);T[r.key]=s;}
 return {I,T};
}
export async function reproduceW11Review(staticInput,references,readWholeFile){
 const contents={};for(const r of references)contents[r.key]=await readWholeFile(r);
 const {I,T}=assembleW11Review(staticInput,references,contents);
 return reviewW11(I,T,H);
}
