function utf8Bytes(s) {
  const out=[];
  for (const ch of s) {
    const n=ch.codePointAt(0);
    if (n>=0xd800 && n<=0xdfff) throw Error("unpaired surrogate");
    if(n<0x80)out.push(n);
    else if(n<0x800)out.push(0xc0|(n>>>6),0x80|(n&63));
    else if(n<0x10000)out.push(0xe0|(n>>>12),0x80|((n>>>6)&63),0x80|(n&63));
    else out.push(0xf0|(n>>>18),0x80|((n>>>12)&63),0x80|((n>>>6)&63),0x80|(n&63));
  }
  return out;
}
function sha1Bytes(bytes){
  const data=bytes.slice(),bits=bytes.length*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(let n=24;n>=0;n-=8)data.push((hi>>>n)&255);
  for(let n=24;n>=0;n-=8)data.push((lo>>>n)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let pos=0;pos<data.length;pos+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++){const p=pos+4*i;w[i]=(data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3];}
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d);
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const z=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=z;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(n=>(n>>>0).toString(16).padStart(8,"0")).join("");
}
function gitIdentity(s) {
  const bytes=utf8Bytes(s);
  return {git_blob:sha1Bytes(utf8Bytes("blob "+bytes.length+"\0").concat(bytes)),bytes:bytes.length};
}

function verifyInactiveNineInverse(journal){
 const checks=[];
 for(const f of journal.files){
   checks.push({name:"Creation and deletion inverse "+f.path,
    pass:f.before===""&&f.stages.length===1&&f.stages[0].after===f.after
      &&gitIdentity(f.after).git_blob===f.after_identity.git_blob});
 }
 for(const h of journal.historical_draft_derivations){
   let out=h.before,back=h.after;
   for(const s of h.stages){
     if(out.split(s.before).length-1!==s.occurrences)throw Error("span count "+h.name);
     out=out.replace(s.before,s.after);
   }
   for(const s of [...h.stages].reverse()){
     if(back.split(s.after).length-1!==s.occurrences)throw Error("inverse count "+h.name);
     back=back.replace(s.after,s.before);
   }
   checks.push({name:"Whole draft forward/inverse "+h.name,pass:out===h.after&&back===h.before,
     before_identity:gitIdentity(h.before),after_identity:gitIdentity(h.after)});
 }
 return {schema:"p196-inactive-native-nine-inverse-checks-v1",
   status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,total:checks.length,checks};
}
