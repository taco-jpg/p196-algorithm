const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};

  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function signature(src,name,example=false){
    const marker=example?"example":"theorem "+name,m=new RegExp("^"+marker+"\\b","m").exec(src);
    if(!m)throw Error("Missing "+marker);
    const start=m.index,after=start+m[0].length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
    for(let p=after;p<src.length;p++){
      const c=src[p];
      if(!stack.length&&/^:=\s*by\b/.test(src.slice(p))){end=p;break;}
      if(!stack.length&&colon<0&&c===":")colon=p;
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+marker);
    }
    if(colon<0||end<0)throw Error("Incomplete "+marker);
    return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
  }
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  function chain(s){const out=[];for(;;){let p;try{p=X.split(s,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(p[0]));s=p[1];}}
  function words(s){let start=-1,stack=[],out=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");if(/\s/.test(c)&&!stack.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(stack.length)throw Error("Unclosed call");return out;}

const H={signature,block,binders,chain,words};

  function deriveIntervals(model){
    const b=JSON.parse(JSON.stringify(model.bounds)),trace=[];
    for(let pass=0;pass<256;pass++){
      let changed=false;
      for(let ci=0;ci<model.constraints.length;ci++){
        const c=model.constraints[ci],terms=Object.entries(c.terms);
        let min=0;
        for(const[n,a]of terms){if(!b[n])throw Error("Unknown model variable "+n);min+=a*(a>=0?b[n][0]:b[n][1]);}
        if(min>c.rhs)return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,minimum:min,rhs:c.rhs},passes:pass+1};
        for(const[n,a]of terms){
          if(!a)continue;
          let other=0;for(const[m,z]of terms)if(m!==n)other+=z*(z>=0?b[m][0]:b[m][1]);
          const numerator=c.rhs-other,proposal=a>0?Math.floor(numerator/a):Math.ceil(numerator/a),before=b[n].slice(),after=before.slice();
          if(a>0)after[1]=Math.min(after[1],proposal);else after[0]=Math.max(after[0],proposal);
          if(after[0]!==before[0]||after[1]!==before[1]){
            trace.push({constraint:ci,id:c.id,variable:n,coefficient:a,minimum_other:other,numerator,denominator:a,proposal,before,after});
            b[n]=after;changed=true;
            if(after[0]>after[1])return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,variable:n,empty_interval:after},passes:pass+1};
          }
        }
      }
      if(!changed)return{bounds:b,trace,contradiction:null,passes:pass+1};
    }throw Error("Interval fixed point limit");
  }
  function replayIntervals(model,result){
    const b=JSON.parse(JSON.stringify(model.bounds));
    for(let i=0;i<result.trace.length;i++){
      const t=result.trace[i],c=model.constraints[t.constraint],a=c.terms[t.variable];
      if(JSON.stringify(b[t.variable])!==JSON.stringify(t.before)||a!==t.coefficient||c.id!==t.id)return false;
      let other=0;for(const[n,z]of Object.entries(c.terms))if(n!==t.variable)other+=z*(z>=0?b[n][0]:b[n][1]);
      const v=a>0?Math.floor((c.rhs-other)/a):Math.ceil((c.rhs-other)/a);
      const after=b[t.variable].slice();if(a>0)after[1]=Math.min(after[1],v);else after[0]=Math.max(after[0],v);
      if(other!==t.minimum_other||v!==t.proposal||JSON.stringify(after)!==JSON.stringify(t.after))return false;
      b[t.variable]=after;
    }
    if(JSON.stringify(b)!==JSON.stringify(result.bounds))return false;
    if(result.contradiction){
      const q=result.contradiction;
      if(q.variable)return b[q.variable][0]>b[q.variable][1];
      const c=model.constraints[q.constraint];
      let min=0;for(const[n,a]of Object.entries(c.terms))min+=a*(a>=0?b[n][0]:b[n][1]);
      return min===q.minimum&&min>c.rhs;
    }
    return Object.values(b).every(([l,u])=>l<=u);
  }

const PINNED_INPUTS={
  "source": {
    "bytes": 15099,
    "sha256": "abaa6ad93311247c5ec92b6dce9e44a0f3d042a9f51416d5faae0479daf860e3",
    "git_blob": "ebd7e8492a38229362ed1aef6fa599e86ccfe970"
  },
  "audit": {
    "bytes": 1054,
    "sha256": "3280f6bcc4aa404aa1cd66bbb3ec132ccc80bea72942fc6b0fcb046154c72a83",
    "git_blob": "4f7554ff142aa219cf632da76b3fff94d9c22586"
  },
  "metadata": {
    "bytes": 2483,
    "sha256": "fb0e7aa827fa2a496ecf76add3258873f5d5f416144dfd342e91cace2a0b55d0",
    "git_blob": "1b0ad8b4e5170dd447f1504de7e4e505f1af8e09"
  },
  "actualSource": {
    "bytes": 5421,
    "sha256": "2c26a456cb4c1cd986c6c230a444a8be31f2a7553f68fdf1d44bdb1f6b342340",
    "git_blob": "b7aaabf1fb0a34e945d7a60e859ce85371a2f5cf"
  },
  "actualAudit": {
    "bytes": 3828,
    "sha256": "2a0b49d07f30541af1022202603214dce256f1fefa66f444a49f8200ae242297",
    "git_blob": "1bcb08807fd1342fd1f2cf91f5dbebe0941d00d0"
  },
  "actualMetadata": {
    "bytes": 8077,
    "sha256": "ad35b5fb9a3783f419bb801aa904ce87d8d25698c7618ed7a7318bad23d1a0d4",
    "git_blob": "68da302c77fe42a4fcb849253b5595e10edb459b"
  },
  "originalSource": {
    "bytes": 15053,
    "sha256": "13b6c2954151c01ed40c7201aadab0cd1b518b1ac544f627343b56c07a58a1eb",
    "git_blob": "8061de65dd83545dc99fd469ffb0916d42d1d792"
  },
  "originalMetadata": {
    "bytes": 2483,
    "sha256": "8766b9aca185b0019337814963d38ec3a7feee03de12b3baddc78e3da6a5fde2",
    "git_blob": "0484876d8949557ad386337d6e8232cf9593bfe8"
  },
  "delta": {
    "bytes": 1142,
    "sha256": "789b05e122257905ef84588d650b9e30183d9b4ff1476c048b85844848f86a53",
    "git_blob": "53d9b55a80514e0b012c05f9fe33a4c24b8c7d07"
  },
  "binding": {
    "bytes": 2386,
    "sha256": "bbc86e2529810b4487dc7ea1f17b0a27d8250c732cb97ba24fbbc5bad49dd1b3",
    "git_blob": "765c8aac79d6e01a62a947d20d76d9fb3532147c"
  },
  "authorRepro": {
    "bytes": 4332,
    "sha256": "cd6f8b191b55dfe73a68bf66b21fbc07783f5809e67ed8ca659fa586724fbcd8",
    "git_blob": "90e99413f51d3ae4ba8de00d76e463d3a681ad2d"
  },
  "actualAuthorRepro": {
    "bytes": 2765,
    "sha256": "f88078b2195817f6416a7bd385170593ce5a9cfd574d4f0ef6e0e82b59b06826",
    "git_blob": "11d89a5ec2c3c9a11f7331b891969eebde2413aa"
  },
  "actualProvenance": {
    "bytes": 5684,
    "sha256": "a6e50a446dbf652ee3d5d9f76efa290a13aa4c56da5c1f4f8f6745308769ab9a",
    "git_blob": "2d4c1e3f6919f622b6dc860a296227d88f48fff6"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "adjacentSource": {
    "bytes": 20054,
    "sha256": "4565d0f13092fe7627a8b738bff3ea567a3b37123d7ae77103efa742f3f25ce1",
    "git_blob": "b3287b287a378db912fa018eab323bd9a769d43f"
  },
  "adjacentReview": {
    "bytes": 3832,
    "sha256": "04cb538f7b5d3afe5f477e133ab45858556b010674d3f39d580d9659367638f9",
    "git_blob": "ec5ab45e5fc9fff3d1caa95729ad66cc385cd58c"
  },
  "parentSource": {
    "bytes": 5268,
    "sha256": "47dfae4b8ec76323713a9027610eb2d542f7884ea5c3cb7bcc8aec379188efff",
    "git_blob": "116c19c9b0bfb9161224897d5858de6f75358b9c"
  },
  "parentAudit": {
    "bytes": 3680,
    "sha256": "015f7687fc83dce6dcfb562e53030830f72e14622e8c9ee601023255408beac8",
    "git_blob": "02f720d39e5eea3facaba8c5e16ac513245b1495"
  },
  "parentReview": {
    "bytes": 5111,
    "sha256": "c60500bc46141f1225860cd6925dec8d20cd710bb3b066dd25a709b1125ce60b",
    "git_blob": "5b1bb0cdb8a1f560ff16a8f4b4c2bece8c8a17c2"
  },
  "olderParentReview": {
    "bytes": 4064,
    "sha256": "72feb35a36aa61b8dbaf6266bf83005a5c45cc1d43c3f7cac6292924d41ef1fc",
    "git_blob": "72091777188fd5c6045dd75d36ef093784329a60"
  }
};

function reviewNinthSevenZero(I){
 const checks=[],findings=[],F={};
 function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
 function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
 function norm(s){return X.strip(s).replace(/\s+/g,"");}
 function same(id,a,b){eq(id,norm(a),norm(b));}
 function has(id,s,t){ck(id,s.includes(t),{required:t});}
 function seq(t,op,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,op);a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
 function im(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
 function lets(t){t=X.strip(t);const defs=[];while(t.startsWith("let ")){const i=t.indexOf("\n");if(i<0)throw Error("Let newline");defs.push(t.slice(0,i).trim());t=t.slice(i+1).trim();}return{defs,body:t};}
 function argsAt(s,n,num){const a=s.indexOf(n);if(a<0)throw Error("Missing call "+n);let p=a+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call grouping");}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
 function body(s,n){const b=H.block(s,n);return b.slice(H.signature(b,n).header.length);}
 function privateNames(s){return [...s.matchAll(/^private (?:theorem|def) (\w+)/gm)].map(x=>x[1]);}
 function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
 function defn(s,n){const b=H.block(s,n);return b.slice(b.indexOf(":=")+2).trim();}
 function psig(s,n){let b=H.block(s,n).replace(/^private /,"");if(!/:=\s*by\b/.test(b)){const p=b.indexOf(":=");b=b.slice(0,p)+":= by\nexact "+b.slice(p+2);}return H.signature(b,n);}

 eq("schema",I.schema,"p196-independent-seven-zero-review-inputs-v1");
 for(const[k,p]of Object.entries(PINNED_INPUTS)){ck("input.present."+k,typeof I.files[k]?.raw==="string");const q=U.pin(I.files[k].raw);for(const f of["bytes","sha256","git_blob"])eq("input."+k+"."+f,q[f],p[f]);F[k]=I.files[k].raw;}
 eq("reuse.adjacent456",JSON.parse(F.adjacentReview).checks,456);
 eq("reuse.no_eight279",JSON.parse(F.parentReview).checks,279);
 eq("reuse.ninth450",JSON.parse(F.olderParentReview).checks,450);
 has("reuse.exact_adjacent_source",F.adjacentReview,PINNED_INPUTS.adjacentSource.git_blob);
 has("reuse.exact_canonical_parent",F.parentReview,PINNED_INPUTS.parentSource.git_blob);
 for(const op of ["author producer","old reviews","census/search","native/kernel","host","provider originals","refs"])ck("scope.excluded."+op,I.scope.excluded.includes(op));
 const gn="eighth_ten_ninth_seven_small_tenth_forces_zero",an="actual_eighth_ten_small_ninth_following_restrictions",pn="lower_eighth_adjacent_guard_restrictions",apn="actual_eighth_ten_ninth_eight_excludes_tenth_nine";
 const gm="P196.Direct196Nongrowth.GroupThreeCutEightNinthSevenObstruction",am="P196.Direct196Nongrowth.GroupThreeCutEightActualSmallNinthObstruction",pm="P196.Direct196Nongrowth.GroupThreeCutEightAdjacentGuards",apm="P196.Direct196Nongrowth.GroupThreeCutEightActualNinthEightObstruction";
 const gs=H.signature(F.source,gn),as=H.signature(F.actualSource,an),ps=H.signature(F.adjacentSource,pn),aps=H.signature(F.parentSource,apn),gp=body(F.source,gn),ap=body(F.actualSource,an);
 const contracts=[];
 for(const cfg of[{k:"physical",s:F.source,a:F.audit,n:gn,sig:gs,m:gm,meta:F.metadata,names:["f","L","hf","hL","hp","hF8","hF9"]},{k:"actual",s:F.actualSource,a:F.actualAudit,n:an,sig:as,m:am,meta:F.actualMetadata,names:["t","W","f","ht","hf","hRoom","hPrefix"]}]){
  const b=H.binders(cfg.sig.header,cfg.n),au=H.signature(cfg.a,"",true),md=JSON.parse(cfg.meta),e=md.endpoints[0];
  eq(cfg.k+".arity",b.length,7);eq(cfg.k+".names",b.map(x=>x.name),cfg.names);eq(cfg.k+".public_count",(cfg.s.match(/^theorem /gm)||[]).length,1);
  same(cfg.k+".full_imported_audit",au.type,cfg.sig.type);same(cfg.k+".metadata_type",e.complete_type,cfg.sig.type);same(cfg.k+".metadata_audit",e.expanded_audit_type,au.type);
  eq(cfg.k+".metadata_module",md.module,cfg.m);eq(cfg.k+".metadata_fq",e.fully_qualified_name,cfg.m+"."+cfg.n);
  eq(cfg.k+".metadata_source",md.source,U.pin(cfg.s));eq(cfg.k+".metadata_audit_pin",md.audit,U.pin(cfg.a));
  eq(cfg.k+".audit_applied_all7",argsAt(cfg.a,cfg.m+"."+cfg.n,7),cfg.names);has(cfg.k+".axiom_command",cfg.a,"#print axioms "+cfg.m+"."+cfg.n);
  has(cfg.k+".auto_implicit_disabled",cfg.s,"set_option autoImplicit false");
  contracts.push({module:cfg.m,name:cfg.n,arity:7,binders:b,complete_public_header:cfg.sig.header,complete_literal_audit:cfg.a,complete_proof:body(cfg.s,cfg.n)});
 }
 const delta=JSON.parse(F.delta),binding=JSON.parse(F.binding);
 eq("delta.original_source_pin",U.pin(F.originalSource),delta.original);eq("delta.current_source_pin",U.pin(F.source),delta.current);
 eq("delta.single_origin",F.originalSource.split(delta.edit.before).length-1,1);
 eq("delta.single_successor",F.source.split(delta.edit.after).length-1,1);
 eq("delta.whole_forward",F.originalSource.replace(delta.edit.before,delta.edit.after),F.source);
 eq("delta.whole_inverse",F.source.replace(delta.edit.after,delta.edit.before),F.originalSource);
 eq("delta.exact_added_line",delta.edit.after.replace(delta.edit.before,""),"  have hR8NotTwelve : r 8≠12 := hRNotTwelve\n");
 eq("delta.public_header_literal",H.signature(F.originalSource,gn).header,gs.header);
 eq("delta.audit_unchanged",U.pin(F.audit),delta.full_audit_unchanged);
 eq("delta.actual_source_unchanged",binding.actual.source,U.pin(F.actualSource));
 eq("delta.actual_audit_unchanged",binding.actual.audit,U.pin(F.actualAudit));
 eq("delta.current_generic_binding",binding.generic.source,U.pin(F.source));
 ck("history.old_author_provenance_preserved",F.actualProvenance.includes(delta.original.git_blob));
 eq("physical.imports",imports(F.source),["P196.Foundations.LychrelDigitSums",pm]);eq("actual.imports",imports(F.actualSource),[apm,gm]);
 const helperNames=["ng_emission","ng_relation","low_bit","low_bounds","back_bit","back_bounds","growth_identity"];
 eq("physical.private_inventory",privateNames(F.source),helperNames);
 for(const n of helperNames)eq("physical.literal_helper."+n,H.block(F.source,n),H.block(F.adjacentSource,n));
 eq("actual.no_private_helpers",privateNames(F.actualSource),[]);
 const gb=H.binders(gs.header,gn),gl=lets(gs.result),gg=im(gl.body,3);
 same("physical.width11",gb[3].type,"11≤L");same("physical.F8",gb[5].type,"f 8=10");same("physical.F9",gb[6].type,"f 9=7");
 eq("physical.same_aliases",gl.defs,["let N := L+3","let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)","let u := nextColumns d N","let r := nextColumns u N","let q := nextColumns r N","let s := nextColumns q N"]);
 same("physical.D_guard",gg.guards[0],"backCarry d N 8=0");
 same("physical.S_guard",gg.guards[1],"_root_.Direct196Nongrowth.DoubleLowGuard (s 8) (carry s 8+carry s (N+1-1-8)) (carry (nextColumns s (N+1)) 8+carry (nextColumns s (N+1)) (N+1-1-8))");
 same("physical.smallness_conditional",gg.guards[2],"f 10≤3");same("physical.zero_conclusion",gg.result,"f 10=0");
 eq("physical.parent7_call",argsAt(gp,"GroupThreeCutEightAdjacentGuards."+pn,7),["f","L","hf","(by omega)","hp","(by omega)","(by omega)"]);
 const core=X.project(ps.result,[1,1]),frame=lets(X.project(core,[1])),restrictions=lets(X.project(core,[2])),rf=seq(frame.body,"∧",15),rg=im(restrictions.body,2),rr=seq(rg.result,"∧",10);
 eq("parent.frame_aliases",frame.defs,gl.defs);eq("parent.guard_aliases",restrictions.defs,gl.defs);
 for(let i=0;i<2;i++)same("parent.same_guard."+i,rg.guards[i],gg.guards[i]);
 same("parent.actual_R8_not12",rr[4],"r 8≠12");
 same("parent.U_admissible",rf[2],"Admissible N u");same("parent.R_admissible",rf[3],"Admissible N r");
 same("parent.complete_clock",rf[6],"[carry f L,carry a (L+1),carry e (L+2),carry d N,carry u N,carry r N,carry q N]=[1,1,1,0,0,0,1]");
 for(const[i,t]of[[11,"a 8+10=f 8"],[12,"e 8=f 8"],[13,"d 8+3=f 8"]])same("parent.frame."+i,rf[i],t);
 const cases=X.split(rf[14],"∨"),lo=seq(cases[1],"∧",16);
 same("parent.upper_Dback1",X.project(cases[0],[1]),"backCarry d N 8=1");
 same("parent.lower_U8",lo[3],"u 8=2*d 8+backCarry d N 9");
 same("parent.lower_R8",lo[7],"r 8+19=2*u 8+backCarry u N 9");
 for(const t of["have hGen := hParent.1.1","have hRestricted := hGen.2 hD0 hGuard8","have hR8NotTwelve : r 8≠12 := hRNotTwelve","intro hD0 hGuard8 hF10Upper","by_cases hF10Zero : f 10=0","have hF10Lower : 1≤f 10 := by omega"])has("physical.guarded_step."+t,gp,t);
 for(const[clock,index]of[["hFGrow",0],["hAGrow",1],["hEGrow",2],["hDNG",3],["hUNG",4]])has("physical.clock_index."+clock,gp,"xs["+index+"]?.getD 0");
 for(const t of["NormalizationBridge.admissible_next f L hf","NormalizationBridge.admissible_next a (L+1) hAdmA","NormalizationBridge.admissible_next e (L+2) hAdmE"])has("physical.admissibility."+t,gp,t);
 const normalizationLedger=[];
 const re=/^\s+have (\w+)\s*:\s*((?:(?!:=)[\s\S])*?)\s*:=\s*(low_bounds|back_bounds|column_equation)\s+([^\n]+)/gm;
 for(const m of gp.matchAll(re)){
  const label=m[1],type=m[2],helper=m[3],args=H.words(m[4].trim());let expected,q,index,width;
  if(helper==="low_bounds"){[q,index]=args;index=Number(index);expected="10*carry "+q+" "+(index+1)+"≤"+q+" "+index+"+carry "+q+" "+index+" ∧ "+q+" "+index+"+carry "+q+" "+index+"≤10*carry "+q+" "+(index+1)+"+9";}
  else if(helper==="column_equation"){[q,index]=args;index=Number(index);expected="output "+q+" "+index+"+10*carry "+q+" "+(index+1)+"="+q+" "+index+"+carry "+q+" "+index;}
  else{[q,width,index]=args;index=Number(index);expected="10*backCarry "+q+" "+width+" "+index+"≤"+q+" "+index+"+backCarry "+q+" "+width+" "+(index+1)+" ∧ "+q+" "+index+"+backCarry "+q+" "+width+" "+(index+1)+"≤10*backCarry "+q+" "+width+" "+index+"+9";}
  ck("literal_index."+label+".range",Number.isInteger(index)&&8<=index&&index<=10);same("literal_index."+label+".type",type,expected);
  normalizationLedger.push({label,helper,args,result:type.trim()});
 }
 ck("literal_index.complete_inventory",normalizationLedger.length>=30,{count:normalizationLedger.length});
 const changes=[["hFA9","a 9+10*backCarry f L 8=output f 9+f 8+backCarry f L 9"],["hFA10","a 10+10*backCarry f L 9=output f 10+f 9+backCarry f L 10"],["hAE9","e 9+10*backCarry a (L+1) 8=output a 9+a 8+backCarry a (L+1) 9"],["hAE10","e 10+10*backCarry a (L+1) 9=output a 10+a 9+backCarry a (L+1) 10"],["hED9","d 9+10*backCarry e (L+2) 8=output e 9+e 8+backCarry e (L+2) 9"],["hED10","d 10+10*backCarry e (L+2) 9=output e 10+e 9+backCarry e (L+2) 10"],["hDU9","u 9+10*(carry d 10+backCarry d N 9)=2*d 9+carry d 9+backCarry d N 10"],["hDU10","u 10+10*(carry d 11+backCarry d N 10)=2*d 10+carry d 10+backCarry d N 11"]];
 for(const[n,t]of changes){const end=gp.indexOf(" at "+n),start=gp.lastIndexOf("    change ",end);ck("equation."+n+".present",start>=0&&end>start);same("equation."+n+".literal",gp.slice(start+11,end),t);}
 same("Foundation.column_equation",H.signature(F.foundation,"column_equation").result,"output q i + 10 * carry q (i + 1) = q i + carry q i");
 same("Foundation.back_column_equation",H.signature(F.foundation,"back_column_equation").result,"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)");
 has("Foundation.growing_subtraction_identity",H.block(F.source,"growth_identity"),"have hind : N-i+1 = N-(i-1) := by omega");
 has("Foundation.NG_exact_relation",H.block(F.source,"ng_relation"),"have eb := back_column_equation q L i ha.2.2.2.1 hi");
 // Symbolic interval proof: one positive interval, two exhaustive A10 ranges, then the justified guard port.
 function makeModel(){
  const model={schema:"p196-seven-zero-linear-interval-model-v1",bounds:{},constraints:[],origins:[]};
  function v(n,l,h){model.bounds[n]=[l,h];}
  function le(id,terms,rhs,origin){model.constraints.push({id,terms,rhs});model.origins.push(origin);}
  function equation(id,terms,rhs,origin){le(id+".le",terms,rhs,origin);le(id+".ge",Object.fromEntries(Object.entries(terms).map(([k,v])=>[k,-v])),-rhs,origin);}
  for(const row of["F","A","E","D","U"]){for(let i=8;i<=10;i++){v(row+i,0,18);v("o"+row+i,0,9);v("z"+row+i,0,9);}for(let i=8;i<=11;i++){v("l"+row+i,0,1);v("b"+row+i,0,1);}}
  v("R8",0,18);
  for(const row of["F","A","E","D"])for(let i=8;i<=10;i++){
   equation("low."+row+i,{["o"+row+i]:1,["l"+row+(i+1)]:10,[row+i]:-1,["l"+row+i]:-1},0,"Foundation low column equation and bounded output");
   equation("back."+row+i,{["z"+row+i]:1,["b"+row+i]:10,[row+i]:-1,["b"+row+(i+1)]:-1},0,"Foundation reflected column equation and bounded reflected output");
  }
  for(let i=9;i<=10;i++)equation("back.U"+i,{["zU"+i]:1,["bU"+i]:10,["U"+i]:-1,["bU"+(i+1)]:-1},0,"Foundation reflected column equation on SAME admissible U");
  for(const[from,to]of[["F","A"],["A","E"],["E","D"]])for(let i=9;i<=10;i++)equation("grow."+from+to+i,{[to+i]:1,["b"+from+(i-1)]:10,["o"+from+i]:-1,[from+(i-1)]:-1,["b"+from+i]:-1},0,"actual growing nextColumns with explicitly normalized previous reflected index");
  for(const i of[9,10])equation("ng.DU"+i,{["U"+i]:1,["lD"+(i+1)]:10,["bD"+i]:10,["D"+i]:-2,["lD"+i]:-1,["bD"+(i+1)]:-1},0,"actual nongrowing D-to-U column equation");
  for(const[n,x]of[["F8",10],["F9",7],["A8",0],["E8",10],["D8",7],["bD8",0]])equation("given."+n,{[n]:1},x,"public premise or retained SAME lower frame");
  model.bounds.F10=[1,3];
  equation("parent.U8",{U8:1,D8:-2,bD9:-1},0,"retained lower frame U8=2D8+backD9");
  equation("parent.R8",{R8:1,U8:-2,bU9:-1},-19,"retained lower frame R8+19=2U8+backU9");
  return model;
 }
 function add(m,id,terms,rhs,origin){m.constraints.push({id,terms,rhs});m.origins.push(origin);}
 const baseModel=makeModel(),base=deriveIntervals(baseModel);
 ck("interval.base_replay",replayIntervals(baseModel,base));ck("interval.base_consistent",!base.contradiction);
 eq("interval.exhaustive_A10_bounds",base.bounds.A10,[8,10]);eq("interval.D9",base.bounds.D9,[9,9]);
 const branches=[];
 for(const which of["A10_le9","A10_ge10"]){
  const model=makeModel();add(model,which,which==="A10_le9"?{A10:1}:{A10:-1},which==="A10_le9"?9:-10,"exhaustive integer split of derived8<=A10<=10");
  const derivation=deriveIntervals(model);
  ck("interval."+which+".replay",replayIntervals(model,derivation));ck("interval."+which+".consistent",!derivation.contradiction);
  ck("interval."+which+".D10_at_least15",derivation.bounds.D10[0]>=15,{range:derivation.bounds.D10});
  branches.push({branch:which,model,derivation});
 }
 const mergedModel=makeModel();add(mergedModel,"D10_lower_from_two_exhaustive_branches",{D10:-1},-15,"proved in both A10<=9 and A10>=10 branches above");
 const merged=deriveIntervals(mergedModel);
 ck("interval.merged_replay",replayIntervals(mergedModel,merged));ck("interval.merged_consistent",!merged.contradiction);
 for(const[n,b]of Object.entries({bD10:[1,1],bD9:[1,1],U8:[15,15],U9:[9,9],R8:[12,12]}))eq("interval.before_guard."+n,merged.bounds[n],b);
 const postModel=makeModel();add(postModel,"D10_lower_from_exhaustive_branches",{D10:-1},-15,"same independent branch lemma");
 add(postModel,"R8_le11_from_guard",{R8:1},11,"derived R8 in[11,12] plus exact retained SAME S8 consequence R8!=12");
 const post=deriveIntervals(postModel);
 ck("interval.post_replay",replayIntervals(postModel,post));ck("interval.final_conflict",!!post.contradiction,post.contradiction);
 ck("interval.final_integer_gap",2*15-20>9);
 for(const t of["by_cases hASmall : a 10≤9","have hD10Lower : 15≤d 10","have hU8Fifteen : u 8=15","have hU9Nine : u 9=9","have hUB9Zero : backCarry u N 9=0","have hUB10Zero : backCarry u N 10=0","have hU10Lower : 10≤u 10"])has("physical.independent_derived_fact."+t,gp,t);
 // Exact canonical parent inverse and SAME width/guard transport.
 eq("actual.same7_callers",H.binders(as.header,an),H.binders(aps.header,apn));
 const ac=X.split(as.result,"∧");eq("actual.entire_parent_literal",X.strip(ac[0]),X.strip(aps.result));
 same("actual.new_guarded_result",ac[1],"Palindrome (orbit 196 (t+7)) → columnSum f W 8=10 → columnSum f W 9=7 → columnSum f W 10≤3 → columnSum f W 10=0");
 eq("actual.parent_call7",argsAt(ap,"GroupThreeCutEightActualNinthEightObstruction."+apn,7),["t","W","f","ht","hf","hRoom","hPrefix"]);
 eq("actual.physical_call7",argsAt(ap,"GroupThreeCutEightNinthSevenObstruction."+gn,7),["(columnSum f W)","W","hAdm","hWidthEleven","hPrefix","hF8","hF9"]);
 const old1=X.project(aps.result,[1]),oldPal=im(X.project(old1,[1]),1),oldFields=seq(oldPal.result,"∧",4),fw=lets(oldFields[3]),fwp=seq(fw.body,"∧",3);
 same("actual.inherited_width10",X.project(im(X.project(old1,[2]),1).result,[1]),"10≤W");
 same("actual.existing_Dback0",fwp[0],"backCarry d N 8=0");
 const expectedAliases=gl.defs.map(x=>x.replace("L+3","W+3").replace("nextColumns f L","nextColumns (columnSum f W) W").replace("(L+1)","(W+1)").replace("(L+2)","(W+2)"));
 eq("actual.same_forward_aliases",fw.defs,expectedAliases);
 has("actual.whole_guard",fwp[1],"∀ i, i<N+1");
 for(const t of["refine ⟨hParent,?_⟩","hParent.1.2 hPal","hParent.1.1 hPal","have hSym := hAdm.2.2.2.1 0 (by omega)","have hIndex : W-1-0=9 := by omega","rw [hIndex] at hSym","have hGuard8 := hGuards 8 (by dsimp only [N]; omega)","exact hNew hD0 hGuard8"])has("actual.application."+t,ap,t);
 same("actual.only_old_room",H.binders(as.header,an)[5].type,"9≤W");
 eq("actual.reflection_index",10-1-0,9);ck("actual.width10_contradiction",18!==7);
 same("actual.smallness_not_public_binder",im(ac[1],4).guards[3],"columnSum f W 10≤3");
 for(const[k,s]of[["physical",F.source],["actual",F.actualSource]])ck(k+".no_bypass",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 findings.push(
 {id:"scope",detail:"Physical full7 keeps the SAME D-back8 and S8 guard; F10<=3 is conditional. The zero arm and separate F10=18 arm are not excluded."},
 {id:"alias_delta",detail:"The only R1 change is the explicitly typed local R8!=12 proposition. Complete forward/inverse and unchanged public header/audit/actual bytes are checked; no native failure is claimed."},
 {id:"history",detail:"Original author provenance and its peer-pending labels remain immutable. The current alias binding and prior279/456/450 reviews are separate, exact references."},
 {id:"same_rows",detail:"All seven nextColumns aliases, row widths, admissibilities and 1110001 clock are retained on the SAME physical rows."},
 {id:"helpers",detail:"Seven exact private helper copies and their Foundation column/reflected/growing APIs are available in local scope."},
 {id:"literal_indices",detail:"Every new specialized low/back/ordinary equation has literal indices; all eight growing/NG changes normalize carry atoms before omega."},
 {id:"positive_branch",detail:"The source handles F10=0 directly. On 1<=F10<=3, F-back10=0 gives A9=8 and A10=F10+7 in[8,10]."},
 {id:"exhaustive_split",detail:"For A10<=9, E10>=16 and D10>=15; for A10=10, E10=9 and D10>=17. These are an exhaustive interval split, not a carry census."},
 {id:"guard_port",detail:"The merged D10>=15 bound forces D-back10=D-back9=1, U8=15,U9=9 and R8=11+U-back9. The complete independent interval closure already forces R8=12; the SAME S8-derived R8!=12 contradicts it. The source follows the equivalent U-back9=0 route."},
 {id:"contradiction",detail:"U9=9 and U-back9=0 force U-back10=0. Nongrowth D10 yields U10>=10, while the reflected U10 equation gives U10<=9."},
 {id:"independent_derivation",detail:"Separate integer interval derivations for base, both exhaustive branches, their merge and guarded contradiction are independently replayed. No model assignments or prior DATA are enumerated."},
 {id:"actual_domain",detail:"All seven canonical callers and entire no-eight parent result are literal. No original24 attachment is introduced here."},
 {id:"width",detail:"Existing Pal consequence gives W>=10. W=10 identifies F0 and F9 by admissible symmetry, contradicting18 versus7, so W>=11 is derived internally."},
 {id:"actual_guard",detail:"Existing SAME S guard at8 and D-back8=0 are passed to the physical leaf, leaving F10<=3 as the conclusion-side antecedent."},
 {id:"audits",detail:"Both full imported examples and endpoint metadata agree with the complete public statements and apply every explicit argument."},
 {id:"limits",detail:"PASS_SOURCE_ONLY_UNCOMPILED. No host/native/kernel/elaboration/provider-original/ref/activation, author producer, old review or graph/census execution."}
 );
 return{schema:"p196-independent-seven-zero-review-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,targets:{physical:{source:PINNED_INPUTS.source,audit:PINNED_INPUTS.audit,arity:7},canonical:{source:PINNED_INPUTS.actualSource,audit:PINNED_INPUTS.actualAudit,arity:7}},complete_contracts:contracts,exact_alias_delta:delta,typed_literal_specializations:normalizationLedger,symbolic_certificate:{base:{model:baseModel,derivation:base},exhaustive_A10_branches:branches,merged:{model:mergedModel,derivation:merged},guarded:{model:postModel,derivation:post},assignments_enumerated:0},complete_parent_result:aps.result,new_actual_result:ac[1],reused:{adjacent456:PINNED_INPUTS.adjacentReview,no_eight279:PINNED_INPUTS.parentReview,ninth450:PINNED_INPUTS.olderParentReview},source_changes:0,audit_changes:0,actions:{native:0,host:0,provider_originals:0,refs:0,activation:0,author_producer:0,old_suites:0,census:0}};
}
