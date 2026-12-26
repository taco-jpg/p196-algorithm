
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function verifyRetainedHypotheses(i){const checks=[];function c(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}for(const[k,v]of Object.entries(i.files))c("identity:"+k,gitBlob(v.body)===v.sha);const b=i.files.before.body,a=i.files.after.body,r=JSON.parse(i.files.inverse.body),api=JSON.parse(i.files.api.body),audit=i.files.audit.body;let t=b;for(const x of r.changes){c("exact-old-position:"+x.label,t.slice(x.position,x.position+x.before.length)===x.before);t=t.slice(0,x.position)+x.after+t.slice(x.position+x.before.length);}c("complete-forward",t===a);for(const x of [...r.changes].reverse()){c("exact-new-position:"+x.label,t.slice(x.position,x.position+x.after.length)===x.after);t=t.slice(0,x.position)+x.before+t.slice(x.position+x.after.length);}c("complete-inverse",t===b);c("exact-three-spans",r.changes.length===3);c("full23-header",api.explicit_arguments===23&&b.includes(api.full_public_type+" := by")&&a.includes(api.full_public_type+" := by"));const publicStart=b.indexOf("theorem four_incoming_ten_four_eighteen_nine_return\n");c("all-definitions-private-proofs-imports-literal",a.slice(0,publicStart)===b.slice(0,publicStart));c("seven-support-six-private",b.slice(0,publicStart).match(/^def /gm).length===7&&b.slice(0,publicStart).match(/^private theorem /gm).length===6);c("retain-nearest-exact-proof",a.includes("have haProfileRetained : NearestProfile a A := haProfile\n  obtain"));c("retain-clock-exact-proof",a.includes("have hClockRetained := hClock\n  obtain"));c("retention-before-destructuring",a.indexOf("have haProfileRetained")<a.indexOf("⟩ := haProfile")&&a.indexOf("have hClockRetained")<a.indexOf("⟩ := hClock"));c("same-nine-output-conjuncts",a.includes("exact ⟨hBA', hCB', hClockRetained, haProfileRetained, hbProfile, hcProfile, hV8, hThird, hFourth⟩"));c("audit-exact-full-type",audit.includes(api.full_public_type.replace("theorem four_incoming_ten_four_eighteen_nine_return","example")));c("no-proof-hole-or-new-axiom",!/\b(sorry|admit|axiom|native_decide)\b/.test(a));c("axiom-print-unchanged",a.slice(a.indexOf("#print axioms"))===b.slice(b.indexOf("#print axioms")));return{schema:"p196-retained-hypotheses-repair-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,check_count:checks.length,changes:3,scope:"Actual missing hypothesis identifiers repaired; complete public and support statements unchanged. No Lean result asserted."};}
