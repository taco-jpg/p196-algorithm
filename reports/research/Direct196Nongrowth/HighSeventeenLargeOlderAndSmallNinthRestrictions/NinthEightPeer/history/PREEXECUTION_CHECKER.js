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
    "bytes": 14556,
    "sha256": "74700da9ca7e76fa975bb5060c3eec61cacdb90123afeb70186939370a529951",
    "git_blob": "a4a872decae0dc58f9d7390ec656731ea66b1df6"
  },
  "audit": {
    "bytes": 1037,
    "sha256": "82f274bf9de740202f56f48c2af6d684283da8b90f6b9cdc7dad955d0f2cb723",
    "git_blob": "d9619547d48d921a10650b295f95078ae4ad4dfc"
  },
  "repro": {
    "bytes": 2770,
    "sha256": "57b0507cd22c1521352c49e35ef844302ffb8f26ea2ed430488a6b9118531b8f",
    "git_blob": "6f5b2f7c29b7164b78b97a7109b087913af553fd"
  },
  "actualSource": {
    "bytes": 5268,
    "sha256": "47dfae4b8ec76323713a9027610eb2d542f7884ea5c3cb7bcc8aec379188efff",
    "git_blob": "116c19c9b0bfb9161224897d5858de6f75358b9c"
  },
  "actualAudit": {
    "bytes": 3680,
    "sha256": "015f7687fc83dce6dcfb562e53030830f72e14622e8c9ee601023255408beac8",
    "git_blob": "02f720d39e5eea3facaba8c5e16ac513245b1495"
  },
  "actualRepro": {
    "bytes": 2765,
    "sha256": "434c3d3290ad3577a213b5d61a05bbbf771dac1e0d5a20a5efc35345cb1e5aef",
    "git_blob": "da5e966d5b2f7f6669926ba8003bae8bab6c5b66"
  },
  "metadata": {
    "bytes": 2925,
    "sha256": "8670140768c1e22a1b13a7e6778ef15bd376af9a55bbabec2c01b98db58f040d",
    "git_blob": "db48eed78f9f0b3315f71027698a0dec6f7b59f9"
  },
  "actualMetadata": {
    "bytes": 7776,
    "sha256": "68cdd8e8a677d0a027d9003f8a0700772727f98391b0fd9c9c8207f2016e4bdc",
    "git_blob": "70a4bcdbfe5b2bfa0bde870591e521afac9756c4"
  },
  "provenance": {
    "bytes": 4887,
    "sha256": "5cf9f4fbfd693077740af47d811c8e9113641e40d7904f5fc905c60a88f6156f",
    "git_blob": "b86a3bfe1c247724ed5d57822ac5ea2e1791d04c"
  },
  "actualProvenance": {
    "bytes": 5110,
    "sha256": "4820684b85640aaf77d8adcaee5e66133d26c06119dc701773d07939ceb936d0",
    "git_blob": "7b90ff7cefed7ad38123ed3020d162915796f3f3"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "parentSource": {
    "bytes": 20054,
    "sha256": "4565d0f13092fe7627a8b738bff3ea567a3b37123d7ae77103efa742f3f25ce1",
    "git_blob": "b3287b287a378db912fa018eab323bd9a769d43f"
  },
  "actualParentSource": {
    "bytes": 5051,
    "sha256": "4e3d1ad8afce2a982b39eca4e4596e02447c7011ce420fa611092fb29021081a",
    "git_blob": "1fa58a1e507c2aade5c42ae102b74111729b0572"
  },
  "actualParentAudit": {
    "bytes": 3915,
    "sha256": "3b881f94871b89d9e76b09a0eb326f4513bbb28f6e6bc65d34c68c1f5d2698aa",
    "git_blob": "70a344adca3fc1bfcb0eae07a8ade8f5728ec386"
  },
  "parentReview": {
    "bytes": 3832,
    "sha256": "04cb538f7b5d3afe5f477e133ab45858556b010674d3f39d580d9659367638f9",
    "git_blob": "ec5ab45e5fc9fff3d1caa95729ad66cc385cd58c"
  },
  "actualParentReview": {
    "bytes": 4064,
    "sha256": "72feb35a36aa61b8dbaf6266bf83005a5c45cc1d43c3f7cac6292924d41ef1fc",
    "git_blob": "72091777188fd5c6045dd75d36ef093784329a60"
  }
};

function reviewNinthEightObstruction(I){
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
 eq("schema",I.schema,"p196-independent-ninth-eight-obstruction-input-v1");
 for(const[k,p]of Object.entries(PINNED_INPUTS)){ck("input.present."+k,typeof I.files[k]?.raw==="string");const q=U.pin(I.files[k].raw);for(const f of["bytes","sha256","git_blob"])eq("input."+k+"."+f,q[f],p[f]);F[k]=I.files[k].raw;}
 eq("reuse.parent456.count",JSON.parse(F.parentReview).checks,456);eq("reuse.actual450.count",JSON.parse(F.actualParentReview).checks,450);
 has("reuse.parent456.source",F.parentReview,PINNED_INPUTS.parentSource.git_blob);has("reuse.actual450.source",F.actualParentReview,PINNED_INPUTS.actualParentSource.git_blob);
 for(const k of["parent_review_replays","author_builder_runs","old_census_or_graph_runs","model_searches"])eq("scope."+k,I.scope[k],0);
 const gn="eighth_ten_ninth_eight_forces_tenth_ne_nine",an="actual_eighth_ten_ninth_eight_excludes_tenth_nine",pn="lower_eighth_adjacent_guard_restrictions",apn="actual_lower_ninth_three_twelve_excluded";
 const gm="P196.Direct196Nongrowth.GroupThreeCutEightNinthEightObstruction",am="P196.Direct196Nongrowth.GroupThreeCutEightActualNinthEightObstruction",pm="P196.Direct196Nongrowth.GroupThreeCutEightAdjacentGuards",apm="P196.Direct196Nongrowth.GroupThreeCutEightActualNinthObstruction";
 const gs=H.signature(F.source,gn),as=H.signature(F.actualSource,an),ps=H.signature(F.parentSource,pn),aps=H.signature(F.actualParentSource,apn),gp=body(F.source,gn),ap=body(F.actualSource,an);
 const contracts=[];
 for(const cfg of[{k:"physical",s:F.source,a:F.audit,n:gn,sig:gs,m:gm,meta:F.metadata,names:["f","L","hf","hL","hp","hF8","hF9"]},{k:"actual",s:F.actualSource,a:F.actualAudit,n:an,sig:as,m:am,meta:F.actualMetadata,names:["t","W","f","ht","hf","hRoom","hPrefix"]}]){
   const b=H.binders(cfg.sig.header,cfg.n),au=H.signature(cfg.a,"",true),md=JSON.parse(cfg.meta),e=md.endpoints[0];
   eq(cfg.k+".arity",b.length,7);eq(cfg.k+".names",b.map(x=>x.name),cfg.names);eq(cfg.k+".public_count",(cfg.s.match(/^theorem /gm)||[]).length,1);
   same(cfg.k+".full_imported_audit",au.type,cfg.sig.type);same(cfg.k+".metadata_full_type",e.complete_type,cfg.sig.type);
   eq(cfg.k+".metadata_fq",e.fully_qualified_name,cfg.m+"."+cfg.n);
   eq(cfg.k+".audit_applies_all7",argsAt(cfg.a,cfg.m+"."+cfg.n,7),cfg.names);has(cfg.k+".audit_axioms",cfg.a,"#print axioms "+cfg.m+"."+cfg.n);
   has(cfg.k+".explicit_scope",cfg.s,"open");has(cfg.k+".no_auto_implicit",cfg.s,"set_option autoImplicit false");
   contracts.push({module:cfg.m,name:cfg.n,arity:7,binders:b,complete_header:cfg.sig.header,complete_literal_audit:cfg.a,complete_proof:body(cfg.s,cfg.n)});
 }
 eq("physical.imports",imports(F.source),["P196.Foundations.LychrelDigitSums",pm]);eq("actual.imports",imports(F.actualSource),[apm,gm]);
 const expectedHelpers=["ng_emission","ng_relation","low_bit","low_bounds","back_bit","back_bounds","growth_identity"];
 eq("physical.private_inventory",privateNames(F.source),expectedHelpers);
 for(const h of expectedHelpers)eq("physical.literal_parent_helper."+h,H.block(F.source,h),H.block(F.parentSource,h));
 eq("actual.no_private_helpers",privateNames(F.actualSource),[]);
 const gb=H.binders(gs.header,gn);
 same("physical.width11_public",gb[3].type,"11≤L");same("physical.exactF8",gb[5].type,"f 8=10");same("physical.exactF9",gb[6].type,"f 9=8");
 const gl=lets(gs.result),gg=im(gl.body,2);
 eq("physical.same_seven_joins",gl.defs,["let N := L+3","let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)","let u := nextColumns d N","let r := nextColumns u N","let q := nextColumns r N","let s := nextColumns q N"]);
 same("physical.actual_Dback_guard",gg.guards[0],"backCarry d N 8=0");
 same("physical.same_S8_guard",gg.guards[1],"_root_.Direct196Nongrowth.DoubleLowGuard (s 8) (carry s 8+carry s (N+1-1-8)) (carry (nextColumns s (N+1)) 8+carry (nextColumns s (N+1)) (N+1-1-8))");
 same("physical.exact_conclusion",gg.result,"f 10≠9");
 eq("physical.parent7_application",argsAt(gp,"GroupThreeCutEightAdjacentGuards."+pn,7),["f","L","hf","(by omega)","hp","(by omega)","(by omega)"]);
 const oldCore=X.project(ps.result,[1,1]),frame=lets(X.project(oldCore,[1])),restriction=lets(X.project(oldCore,[2])),rf=seq(frame.body,"∧",15),rg=im(restriction.body,2),restr=seq(rg.result,"∧",10);
 eq("physical.parent_same_aliases",frame.defs,gl.defs);eq("physical.restriction_same_aliases",restriction.defs,gl.defs);
 for(let i=0;i<2;i++)same("physical.parent_guard."+i,rg.guards[i],gg.guards[i]);
 same("physical.parent_U_admissible",rf[2],"Admissible N u");same("physical.parent_R_admissible",rf[3],"Admissible N r");
 same("physical.parent_clock",rf[6],"[carry f L,carry a (L+1),carry e (L+2),carry d N,carry u N,carry r N,carry q N]=[1,1,1,0,0,0,1]");
 for(const[i,t]of[[11,"a 8+10=f 8"],[12,"e 8=f 8"],[13,"d 8+3=f 8"]])same("physical.parent_frame."+i,rf[i],t);
 const cases=X.split(rf[14],"∨"),lo=seq(cases[1],"∧",16);
 same("physical.upper_excluded_by_D0",X.project(cases[0],[1]),"backCarry d N 8=1");
 same("physical.lower_U8_balance",lo[3],"u 8=2*d 8+backCarry d N 9");
 same("physical.lower_R8_balance",lo[7],"r 8+19=2*u 8+backCarry u N 9");
 const rn=im(restr[5],1);
 same("physical.guard_R9_inlet",rn.guards[0],"r 8=9");
 same("physical.guard_backR9",X.project(rn.result,[2,2,2,1]),"backCarry r N 9=0");
 for(const t of["have hGen := hParent.1.1","have hRestricted := hGen.2 hD0 hGuard8","hRNine hR8Nine","have hRB9Zero : backCarry r N 9=0 := hRNineAt.2.2.2.1","intro hD0 hGuard8 hF10"])has("physical.guarded_projection."+t,gp,t);
 for(const [clock,index]of[["hFGrow",0],["hAGrow",1],["hEGrow",2],["hDNG",3],["hUNG",4]])has("physical.clock_index."+clock,gp,"xs["+index+"]?.getD 0");
 for(const t of["NormalizationBridge.admissible_next f L hf","NormalizationBridge.admissible_next a (L+1) hAdmA","NormalizationBridge.admissible_next e (L+2) hAdmE","have hN : 11≤N := by dsimp only [N]; omega"])has("physical.actual_admissibility."+t,gp,t);
 // Check every newly specialized low/back/ordinary column result at literal indices.
 const normalizationLedger=[];
 const re=/^\s+have (\w+)\s*:\s*((?:(?!:=)[\s\S])*?)\s*:=\s*(low_bounds|back_bounds|column_equation)\s+([^\n]+)/gm;
 for(const m of gp.matchAll(re)){
   const label=m[1],type=m[2],helper=m[3],call=m[4].trim(),args=H.words(call);let expected,q,index,width;
   if(helper==="low_bounds"){[q,index]=args;index=Number(index);expected="10*carry "+q+" "+(index+1)+"≤"+q+" "+index+"+carry "+q+" "+index+" ∧ "+q+" "+index+"+carry "+q+" "+index+"≤10*carry "+q+" "+(index+1)+"+9";}
   else if(helper==="column_equation"){[q,index]=args;index=Number(index);expected="output "+q+" "+index+"+10*carry "+q+" "+(index+1)+"="+q+" "+index+"+carry "+q+" "+index;}
   else{[q,width,index]=args;index=Number(index);expected="10*backCarry "+q+" "+width+" "+index+"≤"+q+" "+index+"+backCarry "+q+" "+width+" "+(index+1)+" ∧ "+q+" "+index+"+backCarry "+q+" "+width+" "+(index+1)+"≤10*backCarry "+q+" "+width+" "+index+"+9";}
   ck("literal_index."+label+".range",Number.isInteger(index)&&8<=index&&index<=10,{index,helper});
   same("literal_index."+label+".exact_type",type,expected);normalizationLedger.push({label,helper,args,result:type.trim()});
 }
 ck("literal_index.complete_inventory",normalizationLedger.length>=30,{count:normalizationLedger.length});
 const growthChanges=[
   ["hFA9","a 9+10*backCarry f L 8=output f 9+f 8+backCarry f L 9"],
   ["hFA10","a 10+10*backCarry f L 9=output f 10+f 9+backCarry f L 10"],
   ["hAE9","e 9+10*backCarry a (L+1) 8=output a 9+a 8+backCarry a (L+1) 9"],
   ["hAE10","e 10+10*backCarry a (L+1) 9=output a 10+a 9+backCarry a (L+1) 10"],
   ["hED9","d 9+10*backCarry e (L+2) 8=output e 9+e 8+backCarry e (L+2) 9"],
   ["hED10","d 10+10*backCarry e (L+2) 9=output e 10+e 9+backCarry e (L+2) 10"],
   ["hDU9","u 9+10*(carry d 10+backCarry d N 9)=2*d 9+carry d 9+backCarry d N 10"],
   ["hUR9","r 9+10*(carry u 10+backCarry u N 9)=2*u 9+carry u 9+backCarry u N 10"],
   ["hDU10","u 10+10*(carry d 11+backCarry d N 10)=2*d 10+carry d 10+backCarry d N 11"]
 ];
 for(const[n,t]of growthChanges){const re=new RegExp("change ([\\s\\S]*?) at "+n+"\\b","g");let found;for(const m of gp.matchAll(re)){if(!m[1].includes("\n    have "))found=m[1];}ck("equation."+n+".explicit_change",typeof found==="string");same("equation."+n+".literal",found,t);}
 same("Foundation.low_bounds",psig(F.source,"low_bounds").result,"10*carry q (i+1)≤q i+carry q i ∧ q i+carry q i≤10*carry q (i+1)+9");
 same("Foundation.back_bounds",psig(F.source,"back_bounds").result,"10*backCarry q L i≤q i+backCarry q L (i+1) ∧ q i+backCarry q L (i+1)≤10*backCarry q L i+9");
 same("Foundation.column_equation",H.signature(F.foundation,"column_equation").result,"output q i + 10 * carry q (i + 1) = q i + carry q i");
 same("Foundation.back_column_equation",H.signature(F.foundation,"back_column_equation").result,"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)");
 has("Foundation.growing_interior",F.foundation,"theorem next_column_overflow_interior");
 has("Foundation.literal_subtraction_bridge",H.block(F.source,"growth_identity"),"have hind : N-i+1 = N-(i-1) := by omega");
 has("Foundation.ng_relation_derivation",H.block(F.source,"ng_relation"),"have eb := back_column_equation q L i ha.2.2.2.1 hi");
 // Independent interval proof over all actual carry values; no assignments/census are enumerated.
 function makeModel(){
   const model={schema:"actual-linear-column-model-v1",bounds:{},constraints:[],rule_origins:[]};
   function v(n,l,h){model.bounds[n]=[l,h];}
   function le(id,terms,rhs,origin){model.constraints.push({id,terms,rhs});model.rule_origins.push(origin);}
   function equation(id,terms,rhs,origin){le(id+".le",terms,rhs,origin);le(id+".ge",Object.fromEntries(Object.entries(terms).map(([k,v])=>[k,-v])),-rhs,origin);}
   for(const row of["F","A","E","D","U","R"]){for(let i=8;i<=10;i++){v(row+i,0,18);v("o"+row+i,0,9);v("z"+row+i,0,9);}for(let i=8;i<=11;i++){v("l"+row+i,0,1);v("b"+row+i,0,1);}}
   for(const row of["F","A","E","D","U","R"])for(let i=8;i<=10;i++){
     equation("low."+row+i,{["o"+row+i]:1,["l"+row+(i+1)]:10,[row+i]:-1,["l"+row+i]:-1},0,"Foundation column_equation and output_bounded");
     equation("back."+row+i,{["z"+row+i]:1,["b"+row+i]:10,[row+i]:-1,["b"+row+(i+1)]:-1},0,"Foundation back_column_equation, symmetry, and reflected output_bounded");
   }
   for(const [from,to]of[["F","A"],["A","E"],["E","D"]])for(let i=9;i<=10;i++)equation("grow."+from+to+i,{[to+i]:1,["b"+from+(i-1)]:10,["o"+from+i]:-1,[from+(i-1)]:-1,["b"+from+i]:-1},0,"actual growing nextColumns at index"+i+"; explicit previous reflected index"+(i-1));
   for(const[from,to,indices]of[["D","U",[9,10]],["U","R",[9]]])for(const i of indices)equation("ng."+from+to+i,{[to+i]:1,["l"+from+(i+1)]:10,["b"+from+i]:10,[from+i]:-2,["l"+from+i]:-1,["b"+from+(i+1)]:-1},0,"actual nongrowing nextColumns at index"+i);
   for(const[n,x]of[["F8",10],["F9",8],["F10",9],["A8",0],["E8",10],["D8",7],["bD8",0]])equation("given."+n,{[n]:1},x,n==="F10"?"contradiction assumption":"public values or retained SAME parent equations");
   equation("parent.U8",{U8:1,D8:-2,bD9:-1},0,"retained lower frame U8=2D8+backD9");
   equation("parent.R8",{R8:1,U8:-2,bU9:-1},-19,"retained lower frame R8+19=2U8+backU9");
   return model;
 }
 const preModel=makeModel(),pre=deriveIntervals(preModel);
 ck("arithmetic.pre_guard_trace",replayIntervals(preModel,pre));ck("arithmetic.pre_guard_no_conflict",!pre.contradiction,pre.contradiction);
 eq("arithmetic.forced_R8_before_guard",pre.bounds.R8,[9,9]);
 const expectedPre={F9:[8,8],F10:[9,9],A9:[9,9],A10:[17,18],E9:[10,10],E10:[7,8],D9:[2,2],D10:[8,9],U8:[14,14],U9:[4,5],bU9:[0,0],R8:[9,9]};
 for(const[n,b]of Object.entries(expectedPre))eq("arithmetic.pre."+n,pre.bounds[n],b);
 const postModel=makeModel();
 postModel.constraints.push({id:"S8_guard_R8_nine.backR9_le_zero",terms:{bR9:1},rhs:0});
 postModel.rule_origins.push("Earlier reviewed exact S8 restriction applied only after independently derived R8=9.");
 const post=deriveIntervals(postModel);
 ck("arithmetic.post_guard_trace",replayIntervals(postModel,post));
 ck("arithmetic.complete_contradiction",!!post.contradiction,post.contradiction);
 const finalAlgebra={R9:"9+2*backD10+backU10",R9_upper:9,forced_nonnegative_terms_zero:["backD10","backU10"],D10_lower:8,U10_lower:16,U10_upper_from_reflected_carry_zero:9};
 eq("arithmetic.positive_coefficient_D",2*1,2);eq("arithmetic.final_lower",2*8,16);ck("arithmetic.final_gap",16>9);
 for(const t of["have hDB10Zero : backCarry d N 10=0 := by omega","have hUB10Zero : backCarry u N 10=0 := by omega","have hU10Lower : 16≤u 10 := by omega","have hUBack10 : 10*backCarry u N 10≤u 10+backCarry u N 11"])has("physical.final_trace."+t,gp,t);
 // Actual delta: no new caller, no selected stop, and no stronger public width.
 eq("actual.same7_binders",H.binders(as.header,an),H.binders(aps.header,apn));
 const actualParts=X.split(as.result,"∧");
 same("actual.entire_parent_result",actualParts[0],aps.result);
 eq("actual.parent_result_literal",X.strip(actualParts[0]),X.strip(aps.result));
 same("actual.new_conclusion",actualParts[1],"Palindrome (orbit 196 (t+7)) → columnSum f W 8=10 → columnSum f W 9=8 → columnSum f W 10≠9");
 eq("actual.parent_call7",argsAt(ap,"GroupThreeCutEightActualNinthObstruction."+apn,7),["t","W","f","ht","hf","hRoom","hPrefix"]);
 eq("actual.physical_call7",argsAt(ap,"GroupThreeCutEightNinthEightObstruction."+gn,7),["(columnSum f W)","W","hAdm","hWidthEleven","hPrefix","hF8","hF9"]);
 has("actual.whole_parent_pair",ap,"refine ⟨hParent,?_⟩");has("actual.existing_width10",ap,"hParent.2 hPal");
 const par=X.split(aps.result,"∧"),parPal=im(par[0],1),parFields=seq(parPal.result,"∧",4),fw=lets(parFields[3]),fwp=seq(fw.body,"∧",3);
 same("actual.inherited_width10",X.project(im(par[1],1).result,[1]),"10≤W");
 same("actual.same_Dback8",fwp[0],"backCarry d N 8=0");
 const expectedAliases=gl.defs.map(x=>x.replace("L+3","W+3").replace("nextColumns f L","nextColumns (columnSum f W) W").replace("(L+1)","(W+1)").replace("(L+2)","(W+2)"));
 eq("actual.exact_iterated_aliases",fw.defs,expectedAliases);
 has("actual.same_full_guard",fwp[1],"∀ i, i<N+1");has("actual.same_guard_8_application",ap,"have hGuard8 := hGuards 8 (by dsimp only [N]; omega)");
 has("actual.no_reselected_S",ap,"exact hNew hD0 hGuard8");
 has("actual.canonical_admissible",ap,"NormalizationBridge.canonical_admissible\n    (orbit 196 (t-3)) f W hf");
 has("actual.width10_symmetry",ap,"have hSym := hAdm.2.2.2.1 0 (by omega)");
 has("actual.width10_index",ap,"have hIndex : W-1-0=9 := by omega");
 has("actual.width10_rewrite",ap,"rw [hIndex] at hSym");
 has("actual.prefix_F0",ap,"have hF0 : columnSum f W 0=18");
 eq("actual.reflected_index_at_width10",10-1-0,9);ck("actual.symmetry_conflict",18!==8,{F0:18,F9:8,at_width:10});
 same("actual.F8_guard_after_palindrome",im(actualParts[1],3).guards[1],"columnSum f W 8=10");
 same("actual.F9_guard_after_palindrome",im(actualParts[1],3).guards[2],"columnSum f W 9=8");
 eq("actual.no_new_width_binder",H.binders(as.header,an).filter(x=>/W/.test(x.type)&&/[≤≥]/.test(x.type)).map(x=>x.type),["9≤W"]);
 for(const[k,s]of[["physical",F.source],["actual",F.actualSource]])ck(k+".no_proof_bypass",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 findings.push(
  {id:"scope",detail:"Physical full7 keeps D-back8=0 and SAME S8 guard as explicit conditional conclusions. No later S9/S10 guard or arbitrary finite-word contradiction is asserted."},
  {id:"parent_reuse",detail:"Exact reviewed adjacent456 and canonical ninth450 sources are hash-bound and their consumed projections checked; no prior suite, author producer, table, graph, or census is executed."},
  {id:"literal_helpers",detail:"All seven private helpers are literal copies from the exact parent and have available Foundation APIs and correct local scopes."},
  {id:"same_rows",detail:"All seven nextColumns aliases, widths, admissibilities and clocks1110001 refer to the SAME physical rows."},
  {id:"index_types",detail:"Every specialized low/back/ordinary column equation uses explicit literal8/9/10/11 result indices; growing and NG equations explicitly change the relevant carry atoms."},
  {id:"forward_assumption",detail:"Assuming F10=9 under F8=10,F9=8 gives A9=9,A10=17+gamma; E9=10,E10=7+gamma; D9=2,D10=8+gamma with actual gamma=backF10 in[0,1]."},
  {id:"R8_before_guard",detail:"The independent interval derivation forces U8=14,U9 in[4,5],backU9=0 and R8=9 before adding the S8-derived reflected restriction."},
  {id:"guard_use",detail:"The exact parent R8=9 implication gives backR9=0. The source uses projection.2.2.2.1 of that complete correlated result."},
  {id:"analytic_conflict",detail:"R9=9+2backD10+backU10<=9 forces both nonnegative carries zero. D10>=8 then gives U10>=16, while backU10=0 gives U10<=9."},
  {id:"independent_certificate",detail:"The new proof is checked with one symbolic integer-interval model and independently replayed derivation traces, first without and then with the justified guard consequence. No individual carry assignments or words are searched."},
  {id:"actual_domain",detail:"All seven canonical callers are byte-identical to the parent; its entire result remains a literal first conjunct."},
  {id:"actual_width",detail:"Parent Pal consequence supplies W>=10. At W=10, admissible symmetry identifies F0 with F9, contradicting18 versus8; hence W>=11 without a public room strengthening."},
  {id:"actual_guard",detail:"The existing full SAME S guard at index8 and D-back8=0 are passed directly to the new physical leaf."},
  {id:"audits",detail:"Both complete imported examples match all public types and explicitly apply all seven arguments; metadata and exact source/audit pins agree."},
  {id:"ownership",detail:"This full7 canonical adapter adds no original24 attachment and does not alter the separately preserved finite corridor. Direct owns any original24 composition."},
  {id:"status",detail:"SOURCE_ONLY_UNCOMPILED. No host/native/elaboration/kernel/provider-original/ref/activation or actual196 admission claim."}
 );
 return{schema:"p196-independent-ninth-eight-obstruction-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,targets:{physical:{source:PINNED_INPUTS.source,audit:PINNED_INPUTS.audit,arity:7},actual:{source:PINNED_INPUTS.actualSource,audit:PINNED_INPUTS.actualAudit,arity:7}},complete_contracts:contracts,typed_literal_specializations:normalizationLedger,symbolic_certificate:{pre_guard:{model:preModel,derivation:pre},post_guard:{model:postModel,derivation:post},final_algebra:finalAlgebra,individual_assignments_enumerated:0},parent_result:aps.result,new_actual_conclusion:actualParts[1],reused:{adjacent456:PINNED_INPUTS.parentReview,ninth450:PINNED_INPUTS.actualParentReview,prior_suite_replays:0},reviewer_history:I.reviewer_history,source_changes:0,audit_changes:0,limits:{native_calls:0,host_calls:0,provider_original_intake:0,ref_actions:0,activation_actions:0,author_builder_runs:0,prior_suite_replays:0,old_data_or_census_runs:0,graph_or_model_searches:0}};
}
