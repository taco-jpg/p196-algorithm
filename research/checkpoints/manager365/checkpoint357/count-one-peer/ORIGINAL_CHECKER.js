// Pure-JS source/API custody comparator. No Lean, host, provider or native execution.
// Reused immutable hash/contract reader 7b7f9e41d49ca38178671ffe932442f2ed7db15c.
// Reused comment/boundary parser from ba8068d50b24f06283e11e07ac3be9cef34e2255.
const R = Function("const H=Function(\"\\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\\\"0\\\")).join(\\\"\\\")}\\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\\\"blob \\\"+b.length+\\\"\\\\0\\\").concat(b))}}, identBytes:b=>{if(!Array.isArray(b)||b.some(x=>!Number.isInteger(x)||x<0||x>255))throw Error(\\\"Invalid byte array\\\");return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\\\"blob \\\"+b.length+\\\"\\\\0\\\").concat(b))}}};\\n\")();\nconst P=Function(\"\\nfunction decl(s,n){\\n const name=n.replace(/[.*+?^${}()|[\\\\]\\\\\\\\]/g,\\\"\\\\\\\\$&\\\");\\n const m=new RegExp(\\\"^(?:private )?(?:protected )?(?:noncomputable )?(?:def|theorem|structure|abbrev|lemma) \\\"+name+\\\"(?=[\\\\\\\\s(:{])\\\",\\\"m\\\").exec(s);\\n if(!m)return null;\\n const tail=s.slice(m.index+m[0].length);\\n const e=/\\\\n(?:private |protected |noncomputable )?(?:def|theorem|structure|abbrev|lemma) |\\\\n#print |\\\\nend(?:\\\\s|$)/.exec(tail);\\n return s.slice(m.index,e?m.index+m[0].length+e.index:s.length).trim();\\n}\\nfunction scanLean(text){\\n let out=\\\"\\\",i=0,block=0,str=false;\\n while(i<text.length){\\n  if(block){if(text.slice(i,i+2)===\\\"/-\\\"){block++;i+=2;}else if(text.slice(i,i+2)===\\\"-/\\\"){block--;i+=2;}else{out+=text[i]===\\\"\\\\n\\\"?\\\"\\\\n\\\":\\\" \\\";i++;}continue;}\\n  if(str){if(text[i]===\\\"\\\\\\\\\\\"&&i+1<text.length){out+=\\\"  \\\";i+=2;continue;}if(text[i]==='\\\"')str=false;out+=\\\" \\\";i++;continue;}\\n  if(text.slice(i,i+2)===\\\"/-\\\"){block=1;out+=\\\"  \\\";i+=2;continue;}\\n  if(text.slice(i,i+2)===\\\"--\\\"){while(i<text.length&&text[i]!==\\\"\\\\n\\\"){out+=\\\" \\\";i++;}continue;}\\n  if(text[i]==='\\\"'){str=true;out+=\\\" \\\";i++;continue;}\\n  out+=text[i++];\\n }\\n return out;\\n}\\nfunction binderArgs(binders){\\n const s=scanLean(binders),ans=[];let i=0;\\n while(i<s.length){\\n  if(/\\\\s/.test(s[i])){i++;continue;}\\n  if(!\\\"([{\\\".includes(s[i]))throw Error(\\\"unexpected binder \\\"+s.slice(i,i+40));\\n  const start=i,stack=[s[i]];i++;let colon=-1;\\n  while(i<s.length&&stack.length){const c=s[i];if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c)){const t=stack.pop();if(\\\"([{\\\".indexOf(t)!==\\\")]}\\\".indexOf(c))throw Error(\\\"mismatched binder\\\");}else if(c===\\\":\\\"&&stack.length===1&&colon<0)colon=i;i++;}\\n  if(stack.length)throw Error(\\\"unterminated binder\\\");\\n  if(colon<0)throw Error(\\\"binder without type\\\");\\n  ans.push(...s.slice(start+1,colon).trim().split(/\\\\s+/));\\n }\\n return ans;\\n}\\nfunction balanced(s){\\n s=scanLean(s);const stack=[];\\n for(const c of s){if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c)){if(!stack.length||\\\"([{\\\".indexOf(stack.pop())!==\\\")]}\\\".indexOf(c))return false;}}\\n return !stack.length;\\n}\\nfunction topAssign(s){\\n const t=scanLean(s),stack=[];\\n for(let i=0;i<t.length-1;i++){const c=t[i];if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c))stack.pop();else if(!stack.length&&t.slice(i,i+2)===\\\":=\\\")return i;}\\n return -1;\\n}\\nfunction examples(audit){\\n const starts=[...audit.matchAll(/^example\\\\b/gm)].map(m=>m.index);return starts.map((p,i)=>audit.slice(p,starts[i+1]??audit.length).trim());\\n}\\n\\nfunction trimOwnerDecl(s,n){\\n const d=decl(s,n); if(!d)throw Error(\\\"missing declaration \\\"+n);\\n const e=d.indexOf(\\\"\\\\n\\\\n/--\\\"); return (e<0?d:d.slice(0,e)).trim();\\n}\\nfunction topColon(s){\\n const t=scanLean(s),stack=[];\\n for(let i=0;i<t.length;i++){const c=t[i];if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c))stack.pop();else if(!stack.length&&c===\\\":\\\"&&t[i+1]!==\\\"=\\\")return i;}\\n return -1;\\n}\\nfunction apiDecl(s,n,owner,kindOverride){\\n const d=trimOwnerDecl(s,n),start=s.indexOf(d);\\n if(start<0)throw Error(\\\"nonliteral declaration \\\"+n);\\n const ns=[...s.slice(0,start).matchAll(/^namespace\\\\s+([^\\\\n]+)$/gm)].at(-1)?.[1].trim()||\\\"\\\";\\n const kind=kindOverride||(/^(?:private )?(\\\\w+)/.exec(d)?.[1]);\\n let p=topAssign(d),header=p<0?d:d.slice(0,p).trim();\\n if(kind===\\\"structure\\\")header=d.slice(0,d.indexOf(\\\" where\\\")).trim();\\n if(n===\\\"carry\\\")header=\\\"def carry (q : Nat → Nat) : Nat → Nat\\\";\\n const rest=header.replace(new RegExp(\\\"^(?:private )?(?:def|theorem|structure)\\\\\\\\s+\\\"+n+\\\"\\\\\\\\b\\\"),\\\"\\\").trim();\\n const c=topColon(rest);if(c<0)throw Error(\\\"missing type colon \\\"+n);\\n const binders=rest.slice(0,c).trim(),type=rest.slice(c+1).trim(),args=binderArgs(binders);\\n const opens=[...s.matchAll(/^open .+$/gm)].map(m=>m[0]);\\n return {name:n,qualified:ns+\\\".\\\"+n,namespace:ns,kind,header,binders,type,args,arity:args.length,\\n  body:p<0?null:d.slice(p+2).trim(),declaration:d,owner,offset:start,opens:[...new Set(opens)]};\\n}\\nfunction publicExample(d){\\n if(d.kind===\\\"theorem\\\")return d.header.replace(new RegExp(\\\"^theorem\\\\\\\\s+\\\"+d.name+\\\"\\\\\\\\b\\\"),\\\"example\\\")+\\\" := by\\\\n  exact \\\"+d.qualified+\\\" \\\"+d.args.join(\\\" \\\");\\n const op=d.type===\\\"Prop\\\"?\\\"↔\\\":\\\"=\\\";\\n return \\\"example \\\"+d.binders+\\\" :\\\\n    \\\"+d.qualified+\\\" \\\"+d.args.join(\\\" \\\")+\\\" \\\"+op+\\\"\\\\n    (\\\"+d.body+\\\") := by\\\\n  exact \\\"+(op===\\\"↔\\\"?\\\"Iff.rfl\\\":\\\"rfl\\\");\\n}\\n\\n\\n\\nfunction combine(list){let all=[];const bods=list.map(b=>{all.push(...[...b.matchAll(/^import (.+)$/gm)].map(m=>m[1]));return b.replace(/^import .+\\\\n/gm,\\\"\\\").replace(/^\\\\n+/,\\\"\\\")});return [...new Set(all)].map(x=>\\\"import \\\"+x).join(\\\"\\\\n\\\")+\\\"\\\\n\\\\n\\\"+bods.join(\\\"\\\\n\\\");}\\n\\nfunction assertionBlocks(s){\\n const starts=[...s.matchAll(/^example\\\\b/gm)].map(m=>m.index);\\n return starts.map((p,i)=>{\\n  let b=s.slice(p,starts[i+1]??s.length);\\n  const e=/\\\\n(?:#print\\\\b|open\\\\b|set_option\\\\b|namespace\\\\b|end\\\\b)/.exec(b);\\n  if(e)b=b.slice(0,e.index);\\n  return b.trim();\\n });\\n}\\n\\nreturn {apiDecl,publicExample,scanLean,assertionBlocks,binderArgs,topColon};\")();\n\nreturn {H,P};")();
const AP = Function("const H=Function(\"\\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\\\"0\\\")).join(\\\"\\\")}\\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\\\"blob \\\"+b.length+\\\"\\\\0\\\").concat(b))}}};\\n\")();\nconst P=Function(\" function mask(s){\\n  let out=s.split(\\\"\\\"),b=0,line=false,str=false;\\n  for(let i=0;i<s.length;i++){\\n   if(line){if(s[i]===\\\"\\\\n\\\")line=false;else out[i]=\\\" \\\";continue;}\\n   if(b){if(s.slice(i,i+2)===\\\"/-\\\"){out[i]=out[i+1]=\\\" \\\";b++;i++;}else if(s.slice(i,i+2)===\\\"-/\\\"){out[i]=out[i+1]=\\\" \\\";b--;i++;}else if(s[i]!==\\\"\\\\n\\\")out[i]=\\\" \\\";continue;}\\n   if(str){if(s[i]===\\\"\\\\\\\\\\\"&&i+1<s.length){out[i]=out[i+1]=\\\" \\\";i++;}else if(s[i]==='\\\"'){out[i]=\\\" \\\";str=false;}else if(s[i]!==\\\"\\\\n\\\")out[i]=\\\" \\\";continue;}\\n   if(s.slice(i,i+2)===\\\"--\\\"){out[i]=out[i+1]=\\\" \\\";line=true;i++;}\\n   else if(s.slice(i,i+2)===\\\"/-\\\"){out[i]=out[i+1]=\\\" \\\";b=1;i++;}\\n   else if(s[i]==='\\\"'){out[i]=\\\" \\\";str=true;}\\n  }\\n  if(b||str)throw Error(\\\"Unterminated bounded lexical input\\\");return out.join(\\\"\\\");\\n }\\n function top(s,needle,start=0){\\n  let depth=0;const z=mask(s);\\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\\n   if(\\\"([{\\\".includes(z[i]))depth++;else if(\\\")]}\\\".includes(z[i]))depth--;\\n   if(depth<0)throw Error(\\\"Unbalanced top-level input\\\");\\n  }return -1;\\n }\\n function args(b){\\n  const z=mask(b),a=[];let i=0;\\n  while(i<z.length){if(/\\\\s/.test(z[i])){i++;continue;}\\n   if(!\\\"({[\\\".includes(z[i]))throw Error(\\\"Unexpected binder: \\\"+z.slice(i,i+25));\\n   let start=i,depth=0;do{if(\\\"({[\\\".includes(z[i]))depth++;else if(\\\")}]\\\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\\\"Unclosed binder\\\");}while(depth);\\n   const group=z.slice(start+1,i-1),colon=top(group,\\\":\\\");\\n   if(colon<0)throw Error(\\\"Unnamed bounded binder \\\"+group);\\n   a.push(...group.slice(0,colon).trim().split(/\\\\s+/).filter(Boolean));\\n  }return a;\\n }\\n function scan(s){\\n  const z=mask(s),ns=/^namespace ([^\\\\s]+)$/m.exec(z)?.[1];\\n  if(!ns)throw Error(\\\"No owner namespace\\\");\\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\\n  return marks.map((d,i)=>{\\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\\\":=\\\");\\n   if(pos<0)throw Error(\\\"Missing declaration assignment \\\"+d[3]);\\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\\n   const rest=header.slice(intro.length),colon=top(rest,\\\":\\\");\\n   if(colon<0)throw Error(\\\"Missing return type \\\"+d[3]);\\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\\\".\\\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\\n  });\\n }\\n\\nreturn {mask,top,args,scan};\")();\nconst A=Function(\"function audits(s,P){\\n const out=[],qs=[...s.matchAll(/^#print axioms\\\\s+(\\\\S+)\\\\s*$/gm)].map(m=>m[1]);\\n for(const m of s.matchAll(/^example\\\\b/gm)){\\n  const rest=s.slice(m.index+7);\\n  const end=/^(?:example\\\\b|#print\\\\b|#check\\\\b|open\\\\b|set_option\\\\b|namespace\\\\b|section\\\\b|end\\\\b|import\\\\b)/m.exec(rest);\\n  const block=rest.slice(0,end?end.index:rest.length).trim();\\n  const marks=[...block.matchAll(/:=\\\\s*by\\\\b/g)], mark=marks[marks.length-1];\\n  if(!mark)throw Error(\\\"Missing final proof boundary at \\\"+m.index);\\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\\\":\\\");\\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\\n  const opens=[...prefix.matchAll(/^open\\\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\\\s+/));\\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\\n }\\n return out;\\n};return audits;\")();\nconst F=Function(\"function fields(s){\\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\\\"([{\\\".includes(str[i]))depth++;else if(\\\")]}\\\".includes(str[i]))depth--;else if(str[i]===\\\",\\\"&&depth===0)return i;}return -1;};\\n function split(x){x=x.trim();if(x.startsWith(\\\"∀\\\"))return[{kind:\\\"fact\\\",text:x}];if(x.startsWith(\\\"∃\\\")){const c=comma(x);if(c<0)throw Error(\\\"existential boundary\\\");return x.slice(1,c).trim().split(/\\\\s+/).map(name=>({kind:\\\"witness\\\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\\\"([{\\\".includes(x[i]))d++;else if(\\\")]}\\\".includes(x[i]))d--;else if(x[i]===\\\"∧\\\"&&d===0)return [{kind:\\\"fact\\\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\\\"fact\\\",text:x}];}return split(z);\\n};return fields;\")();\n\n\n;return P;")();
function checkCountOneSource(I, manifest) {
  const {H,P}=R, checks=[];
  const norm=s=>AP.mask(String(s)).replace(/\s+/g," ").trim();
  const clean=s=>s.slice(0,AP.mask(s).trimEnd().length).trimEnd();
  function check(id,ok,detail){checks.push({id,pass:!!ok,...(!ok&&detail!==undefined?{detail}: {})});}
  function eq(id,a,b){
    const left=typeof a==="string"?a:JSON.stringify(a),right=typeof b==="string"?b:JSON.stringify(b);
    check(id,left===right,left===right?undefined:{actual:H.ident(String(left)),expected:H.ident(String(right))});
  }
  function identity(id,body,want) {
    check(id+".present",typeof body==="string"); if(typeof body!=="string")return;
    const got=H.ident(body);for(const field of ["bytes","sha256","git_blob"])eq(id+"."+field,got[field],want[field]);
  }
  const byPin={};
  for(const [role,pin]of Object.entries(manifest.inputs)){identity("input."+role,I[role],pin);if(typeof I[role]==="string")byPin[pin.git_blob]=I[role];}
  const api=JSON.parse(I.API),g=JSON.parse(I.GENERATOR),sourcePin=manifest.inputs.SOURCE.git_blob;
  eq("selection.source",api.selected,manifest.inputs.SOURCE);
  eq("selection.parent_full",g.parent_full,manifest.inputs.PARENT_FULL);
  eq("contract.own_count",api.declarations.length,11);
  eq("contract.imported_count",api.used_contracts.length,193);
  eq("contract.total_count",api.declarations.length+api.used_contracts.length,204);
  eq("contract.owner_count",new Set(api.used_contracts.map(x=>x.owner)).size,53);
  function declaration(x) {
    const source=byPin[x.owner];check("owner."+x.qualified+".available",typeof source==="string");
    if(typeof source!=="string")return null;
    const actual=P.apiDecl(source,x.name,x.owner);
    actual.declaration=clean(actual.declaration);
    if(typeof actual.body==="string")actual.body=clean(actual.body);
    return actual;
  }
  const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
  for(const [group,list]of [["own",api.declarations],["imported",api.used_contracts]]){
    for(const expected of list){const actual=declaration(expected);if(!actual)continue;
      for(const field of fields)eq(group+"."+expected.qualified+"."+field,actual[field],expected[field]);
    }
  }
  const ownNames=[...AP.mask(I.SOURCE).matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z_][A-Za-z_0-9]*)/gm)].map(m=>m[1]);
  eq("source.complete_declaration_inventory",ownNames,api.declarations.map(d=>d.name));
  const pub=api.declarations.filter(d=>!/^private\b/.test(d.header));
  eq("source.public_counts",[pub.length,pub.reduce((n,d)=>n+d.arity,0),pub.filter(d=>d.kind==="def").length],[3,39,2]);
  eq("source.private_count",api.declarations.filter(d=>/^private\b/.test(d.header)).length,8);
  eq("source.direct_import_count",[...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].length,1);
  check("source.direct_parent_import",I.SOURCE.startsWith("import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountTwoPredecessor\n"));
  eq("source.copied_private_count",api.copied_private.length,6);
  for(const copy of api.copied_private){
    eq("copy."+copy.name+".owner",copy.owner,"94390417ecc1b8eaf782924e61a9d34c0afe3bbf");
    const mine=api.declarations.find(d=>d.name===copy.name),donor=clean(P.apiDecl(byPin[copy.owner],copy.name,copy.owner).declaration);
    eq("copy."+copy.name+".literal",mine.declaration,donor);
    eq("copy."+copy.name+".record",copy.declaration,donor);
  }
  const parent=P.apiDecl(byPin["c728086b4d78034e81956d5b961bc714833aa6cd"],"seventeen_high_eighteen_kappa_zero_count_two_predecessor","c728086b4d78034e81956d5b961bc714833aa6cd");
  const main=api.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_one");
  eq("endpoint.original17_binders",main.binders,parent.binders);
  eq("endpoint.original17_args",main.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  eq("endpoint.whole_parent_first",norm(main.type),norm("("+parent.type+") ∧\n    SeventeenHighEighteenKappaZeroCountOneData L W P a r u v q h p g b"));
  eq("endpoint.parent_call_once",(main.body.match(/have retained := seventeen_high_eighteen_kappa_zero_count_two_predecessor/g)||[]).length,1);
  check("endpoint.same_supplied_count",main.body.includes("supplied.2 count positive bounded walk eighteen"));
  check("endpoint.retained_first",main.body.includes("refine ⟨retained, ?_⟩"));
  const actual=api.declarations.find(d=>d.name==="actual_before_kappa_zero_first");
  const supply=api.declarations.find(d=>d.name==="supplied_count_one_entry");
  const anchors=[
    ["actual.currentR",actual.body,"actual_ng_cell W r (s - 2) ar endR"],
    ["actual.previousR",actual.body,"actual_ng_cell W r (s - 3) ar endR"],
    ["actual.previousU",actual.body,"actual_ng_cell W u (s - 3) au endU"],
    ["actual.previousV",actual.body,"actual_ng_cell W v (s - 3) av endV"],
    ["actual.currentQ",actual.body,"actual_growing_cell W q (s - 2) aq endQ"],
    ["actual.previousQ",actual.body,"actual_growing_cell W q (s - 3) aq endQ"],
    ["actual.previousQuotients",actual.body,"folded_carry_transition q W (s - 3)"],
    ["actual.farQuotients",actual.body,"folded_carry_transition q W (s - 4)"],
    ["actual.Hlower",actual.body,"have previousHLower : 7 ≤ h (s - 3)"],
    ["actual.previousG",actual.body,"have previousG : g (s - 3) = 9 := priorNine.1.1.1"],
    ["actual.fullFlat",actual.body,"exact ⟨previousHNine, previousPNine, priorNine.1.1,"],
    ["actual.fullResult",actual.body,"exact ⟨flat, farChoices, profiles⟩"],
    ["supply.eight",supply.body,"have eight : 8 ≤ s := by omega"],
    ["supply.four",supply.body,"have four : 4 ≤ i := by omega"],
    ["supply.originalSeven",supply.body,"original_high_index_seven L W P J a r u v q h p g b c e f"],
    ["supply.oldSystem",supply.body,"have system := old.1.1.1"],
    ["supply.lastA",supply.body,"have lastA := incoming.1.1.2.2.1"],
    ["supply.room",supply.body,"have room := lastA.2.1"],
    ["supply.lastStep",supply.body,"have last := incoming.2.1"],
    ["supply.Rprofile",supply.body,"incoming.2.2.2.2.2 regularNine uOutZero vOutOne nextVFourteen"],
    ["supply.originalBefore",supply.body,"have beforeMiddle := before (i - 4) (by omega)"],
    ["supply.indexEquality",supply.body,"have beforeIndex : 3 + (i - 4) = s - 3 := by omega"],
    ["supply.callSameRows",supply.body,"system eight room last.1 beforeMiddle (by omega) lowRTwo (by omega)"]
  ];
  for(const [id,body,fragment]of anchors)check(id,norm(body).includes(norm(fragment)));
  check("scope.no_unproved_tactic",!/\b(?:sorry|admit|by_contra|native_decide)\b/.test(AP.mask(I.SOURCE)));
  for(const field of ["native","lean","admission_delta"]){
    check("execution."+field+".required",Object.prototype.hasOwnProperty.call(api.execution,field));
    check("execution."+field+".numeric_zero",typeof api.execution[field]==="number"&&api.execution[field]===0);
  }
  const expectedPublic=g.public_prefix+g.public_examples.map((x,i)=>x.text+"\n\n"+g.public_suffix_queries[i]).join("\n\n")+"\n";
  eq("generator.public_exact",expectedPublic,I.PUBLIC);
  eq("generator.full_exact",g.full_prefix+I.PARENT_FULL+g.full_suffix,I.FULL);
  const pubBlocks=P.assertionBlocks(I.PUBLIC),fullBlocks=P.assertionBlocks(I.FULL),parentBlocks=P.assertionBlocks(I.PARENT_FULL);
  eq("audit.public_count",pubBlocks.length,3);eq("audit.parent_count",parentBlocks.length,606);eq("audit.full_count",fullBlocks.length,609);
  for(let i=0;i<parentBlocks.length;i++)eq("audit.parent_literal."+i,fullBlocks[i],parentBlocks[i]);
  for(let i=0;i<pub.length;i++){
    const expected=P.publicExample(pub[i]);eq("audit.own_public."+pub[i].name,pubBlocks[i],expected);
    eq("audit.own_full."+pub[i].name,fullBlocks[parentBlocks.length+i],expected);
    eq("generator.own."+pub[i].name,g.public_examples[i].text,expected);
    eq("generator.query."+pub[i].name,g.public_suffix_queries[i],"#print axioms "+pub[i].qualified);
    for(const [role,body]of [["public",I.PUBLIC],["full",I.FULL]]){
      const offset=body.lastIndexOf(expected),ns="open "+pub[i].namespace;
      check("namespace."+role+"."+pub[i].name,offset>=0&&body.slice(0,offset).split("\n").includes(ns));
    }
  }
  const parentNs="open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountTwoPredecessor";
  const parentOwn=I.PARENT_FULL.lastIndexOf("example (W P : Nat)");
  check("namespace.corrected_parent",I.PARENT_FULL.includes(parentNs+"\n"));
  function rows(body){return P.assertionBlocks(body).map(block=>{
    const marks=[...block.matchAll(/:=\s*by\b/g)],mark=marks.at(-1);if(!mark)throw Error("missing full assertion proof boundary");
    const header=block.slice(7,mark.index).trim(),colon=P.topColon(header);
    return {block,binders:header.slice(0,colon).trim(),type:header.slice(colon+1).trim(),proof:block.slice(mark.index+mark[0].length).trim()};
  });}
  function counts(body){const list=rows(body),terminal=list.filter(x=>/^exact\s+(?:Iff\.)?rfl$/.test(x.proof)).length;
    const recursive=list.filter(x=>/^funext\s/.test(x.proof)&&/cases[\s\S]*<;>\s*rfl$/.test(x.proof)).length;
    const ctor=list.filter(x=>/^constructor\b/.test(x.proof)&&x.type.startsWith("Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits ")).length;
    return {assertions:list.length,arguments:list.reduce((n,x)=>n+P.binderArgs(x.binders).length,0),terminal,recursive,constructor:ctor,complete_bodies:terminal+recursive+ctor};
  }
  const fullCounts=counts(I.FULL),publicCounts=counts(I.PUBLIC),parentCounts=counts(I.PARENT_FULL);
  eq("counts.public",[publicCounts.assertions,publicCounts.arguments,publicCounts.complete_bodies],[3,39,2]);
  eq("counts.full",[fullCounts.assertions,fullCounts.arguments,fullCounts.complete_bodies],[609,6695,356]);
  eq("counts.terminal",fullCounts.terminal,350);eq("counts.recursive",fullCounts.recursive,5);eq("counts.constructor",fullCounts.constructor,1);
  eq("counts.parent",[parentCounts.assertions,parentCounts.arguments,parentCounts.complete_bodies,parentCounts.terminal],[606,6656,354,348]);
  eq("counts.api_public",api.counts.public,[3,39,2]);eq("counts.api_full",api.counts.full,[609,6695,356]);eq("counts.api_terminal",api.counts.terminal_rfl,350);
  const queries=new Set([...I.FULL.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1])),normalized=new Set(fullBlocks.map(norm));
  for(const d of api.used_contracts.filter(x=>!/^private\b/.test(x.header))){
    check("audit.imported_query."+d.qualified,queries.has(d.qualified));
    if(d.qualified==="DecimalDigits.carry")continue;
    const expected=norm(P.publicExample(d)),explicit=expected.replace("exact "+d.qualified+" ","exact @"+d.qualified+" ");
    const closeSpace=s=>s.replace(/\s+([)\]}])/g,"$1");
    check("audit.imported_contract."+d.qualified,normalized.has(expected)||normalized.has(explicit)||
      Array.from(normalized).some(s=>closeSpace(s)===closeSpace(expected)||closeSpace(s)===closeSpace(explicit)));
  }
  const carry=api.primitive_carry,foundation=byPin[carry.source.git_blob];
  eq("carry.exact_source_span",foundation.slice(carry.offset_utf16,carry.end_utf16),carry.body);
  identity("carry.body_identity",carry.body,carry.identity);
  check("carry.owner_namespace",carry.declared_namespace==="DecimalDigits");
  check("carry.recursive_full",I.FULL.includes("DecimalDigits.carry q = (fun n => match n with\n      | 0 => 0\n      | i + 1 => (q i + DecimalDigits.carry q i) / 10)"));
  return {schema:"p196.root_count_one.independent_source_report.v1",status:"SOURCE_API_COMPARISONS_ONLY_UNCOMPILED",source:manifest.inputs.SOURCE,
    total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),counts:{public:publicCounts,full:fullCounts,parent:parentCounts},
    contracts:{own:11,imported:193,owners:53},checks,execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}
return checkCountOneSource;
