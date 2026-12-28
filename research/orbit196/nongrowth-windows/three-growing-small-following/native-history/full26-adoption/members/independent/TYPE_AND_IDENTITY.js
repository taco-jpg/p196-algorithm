function bytesOf(s){return Uint8Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));}
function padWords(b){const n=((b.length+9+63)>>6)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;let z=BigInt(b.length)*8n;for(let i=0;i<8;i++){a[n-1-i]=Number(z&255n);z>>=8n;}const w=[];for(let i=0;i<n;i+=4)w.push(((a[i]<<24)|(a[i+1]<<16)|(a[i+2]<<8)|a[i+3])|0);return w;}
function hash1(b){const ws=padWords(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let j=0;j<ws.length;j+=16){const w=ws.slice(j,j+16);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}for(const[i,x]of[a,b,c,d,e].entries())h[i]=(h[i]+x)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function hash256(b){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],ws=padWords(b),ror=(x,n)=>(x>>>n)|(x<<(32-n));for(let j=0;j<ws.length;j+=16){const w=ws.slice(j,j+16);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=ror(x,7)^ror(x,18)^(x>>>3),s1=ror(y,17)^ror(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[a,b,c,d,e,f,g,hh]=h;for(let i=0;i<64;i++){const s1=ror(e,6)^ror(e,11)^ror(e,25),ch=(e&f)^(~e&g),t1=(hh+s1+ch+k[i]+w[i])|0,s0=ror(a,2)^ror(a,13)^ror(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)|0;hh=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}for(const[i,x]of[a,b,c,d,e,f,g,hh].entries())h[i]=(h[i]+x)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function identity(s){const b=bytesOf(s),h=bytesOf("blob "+b.length+"\0"),c=new Uint8Array(h.length+b.length);c.set(h);c.set(b,h.length);return {bytes:b.length,sha256:hash256(b),git_blob:hash1(c)};}

function stripComments(s){
 let out="",i=0,depth=0,str=false;
 while(i<s.length){
  if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}
  else if(str){out+=s[i];if(s[i]==="\\"&&i+1<s.length){out+=s[i+1];i+=2;}else{if(s[i]==='"')str=false;i++;}}
  else if(s[i]==='"'){str=true;out+=s[i++];}
  else if(s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;}
  else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}
  else out+=s[i++];
 }
 if(depth||str)throw Error("unclosed comment/string");
 return out;
}
function tok(s){return stripComments(s).match(/[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|:=|=>|<;>|<=|>=|≠|≤|≥|∧|∨|→|∀|∃|[^\s]/gu)||[];}
function tsame(a,b){return JSON.stringify(tok(a))===JSON.stringify(tok(b));}
const braceOpen={"(":")","[":"]","{":"}","⦃":"⦄","⟨":"⟩"};
const braceClose=new Set(Object.values(braceOpen));
function topFind(t,p,start=0){
 let st=[];
 for(let i=start;i<t.length;i++){
  if(!st.length&&p(t[i],i))return i;
  if(braceOpen[t[i]])st.push(braceOpen[t[i]]);
  else if(braceClose.has(t[i])&&st.pop()!==t[i])throw Error("bracket mismatch");
 }
 if(st.length)throw Error("unclosed bracket");
 return -1;
}
function peel(t){
 while(t[0]==="("){
  let d=0,end=-1;for(let i=0;i<t.length;i++){if(t[i]==="(")d++;else if(t[i]===")")d--;if(d===0){end=i;break;}}
  if(end!==t.length-1)break;t=t.slice(1,-1);
 }return t;
}
function formula(t){
 t=peel(t);
 if(t[0]==="∀"||t[0]==="∃"){
  const i=topFind(t,x=>x===",",1);if(i<0)throw Error("quantifier comma absent");
  return [t[0],t.slice(1,i),formula(t.slice(i+1))];
 }
 for(const op of ["→","∨","∧"]){const i=topFind(t,x=>x===op);if(i>=0)return [op,formula(t.slice(0,i)),formula(t.slice(i+1))];}
 return ["atom",t];
}
function hparse(s,name){
 const clean=stripComments(s);const escaped=name.replaceAll(".","\\.");
 const m=new RegExp("\\b(?:theorem|lemma)\\s+"+escaped+"\\b").exec(clean);if(!m)throw Error("missing theorem "+name);
 const rest=tok(clean.slice(m.index));const end=topFind(rest,x=>x===":=");if(end<0)throw Error("missing proof "+name);
 const h=rest.slice(0,end);let i=2,args=[],groups=[];
 while(braceOpen[h[i]]){
  let close=braceOpen[h[i]],st=[close],j=i+1;for(;j<h.length&&st.length;j++){if(braceOpen[h[j]])st.push(braceOpen[h[j]]);else if(braceClose.has(h[j])&&st.pop()!==h[j])throw Error("binder bracket");}
  const ins=h.slice(i+1,j-1),c=topFind(ins,x=>x===":");if(c<0)throw Error("binder colon");
  const names=ins.slice(0,c);args.push(...names);groups.push({open:h[i],names,type:ins.slice(c+1)});i=j;
 }
 if(h[i]!==":")throw Error("result colon "+name);
 return {name,header:h,groups,args,result:h.slice(i+1),ast:formula(h.slice(i+1))};
}
function examples(s){
 const clean=stripComments(s),re=/^example\b/gm;let m,out=[];
 while((m=re.exec(clean))){const rest=tok(clean.slice(m.index));const end=topFind(rest,x=>x===":=");if(end<0)throw Error("example proof");const fake="theorem _review "+rest.slice(1,end).join(" ")+" := by trivial";const p=hparse(fake,"_review");const tail=rest.slice(end+1),next=tail.findIndex(x=>x==="#");p.proof=tail.slice(0,next<0?tail.length:next);out.push(p);}
 return out;
}
function fqnDeclarations(s){
 const clean=stripComments(s),stack=[],names=[];
 for(const line of clean.split("\n")){
  let m;if((m=/^\s*namespace\s+(\S+)/.exec(line))){stack.push({kind:"namespace",name:m[1]});}
  else if(/^\s*section(?:\s|$)/.test(line)){stack.push({kind:"section",name:""});}
  else if(/^\s*end(?:\s|$)/.test(line)){stack.pop();}
  else if((m=/^\s*(?:private\s+)?(?:protected\s+)?(?:theorem|lemma|def|abbrev|inductive|structure)\s+([A-Za-z_][A-Za-z0-9_'.]*)/.exec(line))){
   const ns=stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");names.push({name:(ns?ns+".":"")+m[1],short:m[1]});
  }
 }return names;
}


