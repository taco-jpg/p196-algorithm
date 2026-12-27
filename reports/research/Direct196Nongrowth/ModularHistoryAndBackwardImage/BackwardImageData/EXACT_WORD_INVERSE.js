const H=(()=>{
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

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);




function invertWholeWord(I){
 const checks=[],C=(name,ok,evidence)=>{checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(raw,p,n)=>{const q=H.textPin(raw);for(const k of["bytes","sha256","git_blob"])C(n+" "+k,q[k]===p[k]);};
 pin(I.target.source_raw,I.target.source,"target source");pin(I.foundation.raw,I.foundation.pin,"Foundation");
 const T=I.target.width,x=I.target.word;
 C("target width29 and complete symmetric word",T===29&&x.length===T&&x.every((v,i)=>Number.isInteger(v)&&0<=v&&v<=18&&v===x[T-1-i])&&x[0]>0&&x[14]%2===0);
 const srcRows=I.target.source_raw.match(/private theorem rowX[\s\S]*?\(List\.range 29\)\.map qX = (\[[0-9,\s]+\])/);
 C("target is exact public certificate qX",!!srcRows&&same(JSON.parse(srcRows[1]),x));
 for(const api of I.foundation.apis)C("literal Foundation API "+api.name,I.foundation.raw.includes(api.body.trimEnd()));
 const cases=[];
 const val=ds=>{let n=0n,p=1n;for(const d of ds){n+=BigInt(d)*p;p*=10n;}return n;};
 function verifyWitness(word,g,trace){
  const L=word.length,c=[0];for(const p of word)c.push(Math.floor((p+c[c.length-1])/10));
  const output=word.map((p,i)=>(p+c[i])%10);if(g)output.push(c[L]);
  const qNext=output.map((d,i)=>d+output[output.length-1-i]);
  const ds=word.map((p,i)=>i<L-1-i?Math.max(p-9,0):L-1-i<i?Math.min(p,9):p/2);
  const n=val(ds),nNext=val(output),reversed=BigInt(n.toString().split("").reverse().join(""));
  C("witness full admissibility width"+L,word[0]>0&&word.every((p,i)=>p>=0&&p<=18&&p===word[L-1-i]&&(i!==L-1-i||p%2===0)));
  C("witness global actual carry width"+L,c[L]===g&&same(trace.low,c.slice(0,trace.low.length))&&same(trace.high,trace.high.map((_,i)=>c[L-i])));
  C("witness exact whole folded output width"+L,output.length===T&&same(qNext,x)&&output[T-1]>0);
  C("witness Foundation realizingDigit width"+L,ds.every(d=>Number.isInteger(d)&&0<=d&&d<=9)&&ds[L-1]>0&&same(ds.map((d,i)=>d+ds[L-1-i]),word));
  C("witness actual one numeric step width"+L,n+reversed===nNext&&val(word)===nNext);
  return{predecessor_width:L,overflow:g,word,carry:c,back:c.slice().reverse(),digits_little_endian:ds,integer:n.toString(),successor_digits_little_endian:output,successor_integer:nNext.toString(),successor_folded_word:qNext,successor_mod3:Number(nNext%3n),successor_mod9:Number(nNext%9n),successor_mod11:Number(nNext%11n),successor_mod99:Number(nNext%99n),trace};
 }
 for(const spec of I.cases){
  const L=spec.predecessor_width,g=spec.overflow,k=Math.floor(L/2),key=s=>g?[s.a,s.b,s.d].join(","):[s.a,s.b].join(",");
  C("only width-compatible branch "+L,L+g===T&&k===14&&(g===0||g===1));
  const initial={a:0,b:g,d:g?1:null,count:1n,first:{word:[],low:[0],high:[g],delay:g?[1]:[]}};
  let states=new Map([[key(initial),initial]]);const layers=[],transitions=[];let firstEmpty=null,totalLocalTrials=0;
  for(let i=0;i<k;i++){
   const ordered=[...states.entries()].sort((a,b)=>a[0].localeCompare(b[0]));
   layers.push({depth:i,target:x[i],states:ordered.map(([key,s])=>({key,a:s.a,b:s.b,...(g?{delay:s.d}:{}),prefix_count:s.count.toString(),first_prefix:s.first.word}))});
   const next=new Map(),edges=[];
   for(const[from,s]of ordered)for(let p=0;p<=18;p++)for(let bp=0;bp<=1;bp++){
    totalLocalTrials++;if(i===0&&p===0)continue;
    const ap=Math.floor((p+s.a)/10),high=Math.floor((p+bp)/10),lo=(p+s.a)%10,hi=(p+bp)%10,emission=lo+(g?s.d:hi);
    if(high!==s.b||emission!==x[i])continue;
    const ns={a:ap,b:bp,d:g?hi:null},to=key(ns);
    edges.push({from,to,coefficient:p,inner_high:bp,next_low:ap,low_digit:lo,high_digit:hi,emission,multiplicity:s.count.toString()});
    if(!next.has(to))next.set(to,{...ns,count:0n,first:{word:s.first.word.concat(p),low:s.first.low.concat(ap),high:s.first.high.concat(bp),delay:g?s.first.delay.concat(hi):[]}});
    next.get(to).count+=s.count;
   }
   transitions.push({depth:i,edges});states=next;if(states.size===0&&firstEmpty===null)firstEmpty=i;
  }
  const finals=[...states.entries()].sort((a,b)=>a[0].localeCompare(b[0]));layers.push({depth:k,target_center:x[k],states:finals.map(([key,s])=>({key,a:s.a,b:s.b,...(g?{delay:s.d}:{}),prefix_count:s.count.toString(),first_prefix:s.first.word}))});
  const accepted=[];let total=0n,firstWitness=null;
  for(const[stateKey,s]of finals){
   if(g){if(s.a!==s.b||2*s.d!==x[k])continue;total+=s.count;accepted.push({state:stateKey,center_coefficient:null,count:s.count.toString()});if(!firstWitness)firstWitness=verifyWitness(s.first.word.concat([...s.first.word].reverse()),g,s.first);}
   else for(let p=0;p<=18;p+=2){if(Math.floor((p+s.a)/10)!==s.b||2*((p+s.a)%10)!==x[k])continue;total+=s.count;accepted.push({state:stateKey,center_coefficient:p,count:s.count.toString()});if(!firstWitness)firstWitness=verifyWitness(s.first.word.concat(p,[...s.first.word].reverse()),g,s.first);}
  }
  cases.push({predecessor_width:L,overflow:g,layers,transitions,center_acceptances:accepted,number_predecessor_words:total.toString(),first_empty_target_column:firstEmpty,local_trials:totalLocalTrials,first_witness:firstWitness});
 }
 const found=cases.some(c=>c.number_predecessor_words!=="0");
 return{schema:"p196-fixed-new-qX-whole-predecessor-data-v1",status:found?"WHOLE_WORD_PREDECESSOR_EXISTS_DATA":"NO_WHOLE_WORD_PREDECESSOR_DATA",input:H.textPin(U.json(I)),target:I.target.word,target_width:T,cases,checks,passed:checks.length,qualification:"Complete finite coupled-carry inversion of this one whole target word. Counts are DATA-only until an independent completeness review and Lean certificate; any listed witness is separately checked by full actual carry/output arithmetic.",operations:{native:0,host:0,provider_original:0,ref:0,old_graph:0,source_builder:0,thirteen_row_history:0,fixed_whole_word_inverse_queries:1}};
}
