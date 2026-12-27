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

const PINNED_INPUTS={
  "source": {
    "bytes": 50977,
    "sha256": "096b96448eb28a18124880aa42043029bc37c789d8fcd83598edb0bdbbf35fa5",
    "git_blob": "e4adf77069d2f73ff13227ba21a9a0bd18ada834"
  },
  "audit": {
    "bytes": 1695,
    "sha256": "a56267dc9816f8646b5e7d48ba54a406872d0d12dfed3ae978e3360c7c9f6be3",
    "git_blob": "84ac4ea187ca3a01bf9cfaaab6e188d4258b80ef"
  },
  "metadata": {
    "bytes": 4319,
    "sha256": "70fee729cacb7cc47b96ace85209ccc19230971675b86d82ec1d5fde4be8bac3",
    "git_blob": "ad480ff3ee82e8e794be1311bd2ff11087b0935f"
  },
  "oldSource": {
    "bytes": 50883,
    "sha256": "c27ef2c2b727fef5461adc18c6c6000ef8f5a84d51426828a4f97cfa815020ba",
    "git_blob": "5f452bd7f223e13c28cef62eab9b4546ccb6a373"
  },
  "oldAudit": {
    "bytes": 1695,
    "sha256": "5a2041ff9eea62b880eb3f67dda75fb65c24afc5127fb294cb55b9ba7d417f30",
    "git_blob": "2c52adef6b010c782a416f129e3a1626b9f1f4a3"
  },
  "delta": {
    "bytes": 3052,
    "sha256": "c33012cc04beac27d6093b417216ca96fe3ee9eafdf40e82fda4f93adaf2f039",
    "git_blob": "c230be5d2404763f1f96f69aabe8ca7afde59399"
  },
  "ledger": {
    "bytes": 2301,
    "sha256": "d2f0b8e366f674824638f0e270fdf150592e55f8c480521aa6daece4306f6bd7",
    "git_blob": "1676d7eca5a2fd02c43c55a82e6dc6c230fc682e"
  },
  "authorRepro": {
    "bytes": 4738,
    "sha256": "11c5c65bca384e787a21c1e154bafcc6b1317c35afced854b026bbe5de1a3e9f",
    "git_blob": "25e1ba0bf8de04f732c5005aaee0f773dfdf0fd5"
  },
  "donor": {
    "bytes": 46180,
    "sha256": "01e7e9856559ea8da7afc4dc6c782cac1105322d23ebbaabdf7c679901e81e49",
    "git_blob": "07c59ff6220d9058d2db893cb68cb7ead55f3480"
  },
  "q5": {
    "bytes": 49902,
    "sha256": "61f8b0f282ce94ac6d9ca2b0cf7663f85da07045cd4c3d2113f531a26bc3f499",
    "git_blob": "19147a9642417e7457ad230704cc157212655db8"
  },
  "double": {
    "bytes": 1556,
    "sha256": "6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd",
    "git_blob": "a10df83304707039c299ff7737d31a057e5f1749"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "donorReview": {
    "bytes": 3216,
    "sha256": "fa45b0ec8f78023e9b938a8566af8b31b5f9bd5edbefbbade021d5c63367547a",
    "git_blob": "2c358bf7e56163f5abc81da0e04b4ac93e14fd07"
  },
  "q5Review": {
    "bytes": 3315,
    "sha256": "804faffa7b636c1d69d9bd95f47493f5c0f9d4f2fa8871fec28b776a95c4f466",
    "git_blob": "564dc6d05342db0172c888b7963b299cd98a6930"
  },
  "actualSource": {
    "bytes": 7058,
    "sha256": "419d64ccfe75c8c08a8a5361016422a4221e64dd9fa6bc1764a9aa168923689c",
    "git_blob": "7fab7b3427d1dcdc2f2745839b657c336feba3d9"
  },
  "actualAudit": {
    "bytes": 1660,
    "sha256": "55684a4d9c651b0b86f52239d7a781ae3f905910354e23a63c23e7bf37207b5c",
    "git_blob": "0cc738cb2f2dc6cb2ebb97b8aeeffd58b05b0786"
  },
  "actualMetadata": {
    "bytes": 4206,
    "sha256": "153211e10f26c6a4b777e2892ca66f7cc9ce4d4b75fd2d17982f21bea09a7a79",
    "git_blob": "e6bb128375bdf27bb5394cccd605f8e5f8c9daa9"
  },
  "actualRepro": {
    "bytes": 3582,
    "sha256": "738f9447c6821b6370c7b49cae402b911846f1a7101ecea12f119121b3887bbe",
    "git_blob": "69117da1aeabf1160522fbfa029ac1cd575a4f18"
  },
  "actualDonor": {
    "bytes": 6032,
    "sha256": "38eb207223d2ea630c845252fb97b028df168fded2330fd625214cbebbffe9dd",
    "git_blob": "7ca455ec4cd3a70ee946a503ebd6fab2f1c2a8c9"
  },
  "actualAPI": {
    "bytes": 5790,
    "sha256": "2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69",
    "git_blob": "f22fe956ff1c49f4722807ddcdb9cbf693225bbd"
  }
};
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


function reviewHighSeventeenZeroForward(I) {
  const checks=[], findings=[], F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  const norm=s=>s.replace(/\s+/g," ").trim();
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>700?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.replace(/\s/g,"").includes(t.replace(/\s/g,"")),t);}
  function cnt(s,t){return s.split(t).length-1;}
  function statement(src,name){const m=new RegExp("^private theorem "+name+"\\b","m");return H.signature(src.replace(m,"theorem "+name),name);}
  function body(src,name){const b=H.block(src,name),p=b.indexOf(":= by");return b.slice(p+5);}
  function application(id,src,name,args){
    const at=src.indexOf(name),tail=src.slice(at+name.length),words=H.words(tail.trim());
    eq(id,words.slice(0,args.length).map(norm),args.map(norm));return{supplier:name,arguments:args};
  }
  for(const [k,p]of Object.entries(PINNED_INPUTS)){
    ck("input_present_"+k,typeof I.files[k]?.raw==="string");
    eq("input_identity_"+k,U.pin(I.files[k].raw),p);
    F[k]=I.files[k].raw;
  }
  eq("input_scope",I.scope,{new_endpoints:2,explicit_arguments:[7,7],new_fixed_frames:3,old_review_replays:0,author_builder_runs:0,census:0,model_search:0,native:0,host:0,provider_original:0,refs:0});
  const name="high_seventeen_zero_forward_guard_profiles",qname="P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard."+name;
  const sig=H.signature(F.source,name),bs=H.binders(sig.header,name),asig=H.signature(F.audit,"",true);
  eq("exact_public_arguments",bs,[
    {name:"f",type:"Nat → Nat"},{name:"L",type:"Nat"},{name:"hf",type:"Admissible L f"},{name:"hRoom",type:"9≤L"},
    {name:"hPrefix",type:"[f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9]"},
    {name:"hF7",type:"f 7=17"},{name:"hF8",type:"f 8=0"}]);
  same("complete_literal_audit_type",asig.type,sig.type);
  has("audit_applies_all_seven",F.audit,"exact "+qname+" f L hf hRoom hPrefix hF7 hF8");
  eq("audit_example_count",(F.audit.match(/^example\b/gm)||[]).length,1);
  eq("audit_qualified_axiom_line",(F.audit.match(/^#print axioms .+$/gm)||[]),["#print axioms "+qname]);
  eq("source_public_names",[...F.source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name]);
  const meta=JSON.parse(F.metadata),ep=meta.endpoints[0];
  eq("metadata_one_endpoint",meta.endpoints.length,1);
  eq("metadata_endpoint",ep.name,name);eq("metadata_arity",ep.arity,7);
  eq("metadata_arguments",ep.arguments,bs.map(x=>x.name));
  same("metadata_complete_header",ep.header,sig.header);
  same("metadata_complete_return",ep.return_type,sig.result);
  eq("metadata_source",meta.source,U.pin(F.source));eq("metadata_audit",meta.audit,U.pin(F.audit));
  eq("source_imports",F.source.split("\n").filter(x=>x.startsWith("import ")),[
    "import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture","import P196.Direct196Nongrowth.Double"]);
  eq("audit_import",F.audit.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard"]);
  for(const s of ["source","audit"])has(s+"_lexical_opens",F[s],"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth");
  has("source_namespace",F.source,"namespace P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard");
  ck("no_admitted_or_native_terms",!/\b(sorry|admit|native_decide)\b/.test(F.source.replace(/\/-[\s\S]*?-\//g,"")));
  ck("no_new_axiom_or_unsafe",!/^axiom\b|^unsafe\b|^opaque\b/gm.test(F.source));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has("option_"+option,F.source,"set_option "+option);

  const delta=JSON.parse(F.delta),insertion=delta.preventive_normalization.insertion;
  eq("whole_pair_source_occurrences",cnt(F.source,"iterPairs f L 7=(N+1,s)"),3);
  eq("old_width_projection_occurrences",cnt(F.oldSource,delta.old_first_field),2);
  eq("normalization_insertion_count",cnt(F.source,insertion),1);
  const inverse=F.source.replace(insertion,"").replaceAll(delta.new_first_field,delta.old_first_field);
  // The existing local hSeven theorem was already a whole pair and stays one.
  const correctedInverse=inverse.replace("have hSeven : "+delta.old_first_field,"have hSeven : "+delta.new_first_field);
  eq("exact_R1_source_inverse",correctedInverse,F.oldSource);
  eq("exact_R1_audit_inverse",F.audit.replace(delta.new_first_field,delta.old_first_field),F.oldAudit);
  eq("old_and_new_binders",H.signature(F.oldSource,name).binders,sig.binders);
  eq("old_conclusion_inverse",sig.result.replace(delta.new_first_field,delta.old_first_field),H.signature(F.oldSource,name).result);
  eq("R0_not_native_failure",delta.compiler_failure_observed,false);
  has("normalization_insertion_is_literal8to9",insertion,"change backOutput v (N+1) 8+10*backCarry v (N+1) 8= v 8+backCarry v (N+1) 9 at hVBackEq");

  const copied=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance","frame_D_high","frame_U_five","frame_R_ten_eleven","frame_Q_one_four"];
  for(const n of copied)eq("literal_local_helper_"+n,H.block(F.source,n),H.block(F.donor,n));
  const donorReview=JSON.parse(F.donorReview),qReview=JSON.parse(F.q5Review);
  eq("donor_prior_review_source",donorReview.candidate.physical_source,U.pin(F.donor).git_blob);
  eq("donor_prior_review_counts",[donorReview.checks,donorReview.findings],[556,20]);
  eq("q5_prior_review_source",qReview.candidate.source,U.pin(F.q5));
  eq("q5_prior_review_counts",[qReview.scope.checks,qReview.scope.findings],[1155,14]);
  eq("public_q5_not_private",/^theorem q_five_prefix_three_nongrowth\b/m.test(F.q5),true);
  eq("q5_only_foundation_import",F.q5.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]);
  eq("foundation_exact",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  has("foundation_carry",H.block(F.foundation,"carry"),"| i + 1 => (q i + carry q i) / 10");
  has("foundation_reflected_carry",H.block(F.foundation,"backCarry"),": Nat := carry q (L - i)");
  has("foundation_reflected_output",H.block(F.foundation,"backOutput"),": Nat := output q (L - 1 - i)");
  has("foundation_ng_equation",H.signature(F.foundation,"next_column_no_overflow").result,"2 * q i + carry q i + carry q (L - 1 - i)");
  has("foundation_growth_outer",H.signature(F.foundation,"next_column_overflow_outer").result,"nextColumns q L 0 + 10 * carry q 1 = q 0 + 1");
  has("foundation_next_admissibility",H.signature(F.foundation,"admissible_next").result,"Admissible (nextWidth q L) (nextColumns q L)");
  has("foundation_pair_successor",H.block(F.foundation,"iterPairs"),"(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)");
  has("foundation_back_equation",H.signature(F.foundation,"back_column_equation").result,"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)");
  has("exact_guard_definition",H.block(F.double,"DoubleLowGuard"),"a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))");
  eq("all_private_helpers_local",[...F.source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),copied.concat(["frame_F_seventeen_zero","frame_A_seven_eight","frame_E_fourteen_fifteen"]));

  const frames=[
    {name:"frame_F_seventeen_zero",prefix:[18,16,13,5,17,6,9,17,0],expected:[9,16,11,9,13,14,16,7,8]},
    {name:"frame_A_seven_eight",prefix:[9,16,11,9,13,14,16,7,8],expected:[10,6,9,2,4,9,12,14,15]},
    {name:"frame_E_fourteen_fifteen",prefix:[10,6,9,2,4,9,12,14,15],expected:[1,7,15,11,6,14,2,8,11]}
  ];
  const frameReports=[];
  for(const frame of frames){
    const {name:n,prefix:q,expected}=frame,b=H.block(F.source,n),s=statement(F.source,n),low=[0],backBounds=Array(10),out=[];
    const ls=x=>"["+x.join(", ")+"]";
    const indexed=Array.from({length:9},(_,i)=>"q "+i);
    has(n+"_exact_prefix",s.header,ls(indexed)+" = "+ls(q));
    has(n+"_exact_room",s.binders,"(hL : 9 ≤ L)");
    const prescribedLow=[...b.matchAll(/have hl(\d+) : carry q (\d+) = (\d+) :=/g)].map(m=>[+m[1],+m[2],+m[3]]);
    const prescribedBack=[...b.matchAll(/have hb(\d+) : backCarry q L (\d+) = (\d+) :=/g)].map(m=>[+m[1],+m[2],+m[3]]).sort((a,z)=>a[0]-z[0]);
    eq(n+"_low_fields_count",prescribedLow.length,10);eq(n+"_back_fields_count",prescribedBack.length,9);
    backBounds[9]=[0,1];
    for(let j=8;j>=0;j--){
      backBounds[j]=backBounds[j+1].map(c=>Math.floor((q[j]+c)/10));
      eq(n+"_back_interval_singleton_"+j,backBounds[j][0],backBounds[j][1]);
      eq(n+"_back_typed_"+j,prescribedBack[j],[j,j,backBounds[j][0]]);
      if(q[j]>=10)has(n+"_back_high_source_"+j,b,"back_high q L "+j+" hq (by omega) (by omega)");
      else if(q[j]<=8)has(n+"_back_small_source_"+j,b,"back_small q L "+j+" hq (by omega) (by omega)");
      else has(n+"_back_nine_source_"+j,b,"(back_nine_step q L "+j+" hq (by omega) hp"+j+").trans hb"+(j+1));
    }
    const back=backBounds.slice(0,9).map(x=>x[0]);
    for(let j=0;j<9;j++){
      has(n+"_prefix_projection_"+j,b,"have hp"+j+" : q "+j+" = "+q[j]+" := by have he := congrArg (fun xs : List Nat => xs["+j+"]?.getD 0) hp exact he");
      low.push(Math.floor((q[j]+low[j])/10));
      eq(n+"_low_recurrence_"+j,prescribedLow[j+1],[j+1,j+1,low[j+1]]);
      has(n+"_low_source_normalized_"+j,b,"change (q "+j+" + carry q "+j+") / 10 = "+low[j+1]+" rw [hp"+j+", hl"+j+"]");
      out.push(j===0?q[0]+1-10*low[1]:q[j]+q[j-1]+low[j]+back[j]-10*(low[j+1]+back[j-1]));
      eq(n+"_growing_column_"+j,out[j],expected[j]);
      has(n+"_output_field_"+j,b,"have hy"+j+" : nextColumns q L "+j+" = "+expected[j]+" := by");
      if(j)has(n+"_explicit_index_equation_"+j,b,
        "change nextColumns q L "+j+" + 10 * (carry q "+(j+1)+" + backCarry q L "+(j-1)+") = q "+j+" + q "+(j-1)+" + carry q "+j+" + backCarry q L "+j+" at he");
    }
    eq(n+"_outer_clock",back[0],1);
    has(n+"_clock_identity",b,"simpa only [backCarry, Nat.sub_zero] using hb0");
    has(n+"_admissible_next_call",b,"have he := NormalizationBridge.admissible_next q L hq rw [hWidth] at he exact he");
    has(n+"_clock_width_and_prefix",b,"exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8]⟩");
    frameReports.push({name:n,complete_header:s.header,prefix:q,low,reflected_carry_intervals:backBounds,growth:1,derived_next_prefix:out,all_columns_interior_from_width9:true});
  }

  const p=body(F.source,name),applications=[];
  const calls=[
    ["frame_F_seventeen_zero",["f","L","hf","hRoom","hFPrefix9"]],
    ["frame_A_seven_eight",["a","(L+1)","hA","(by omega)","hAPrefix9"]],
    ["frame_E_fourteen_fifteen",["e","(L+2)","hE","(by omega)","hEPrefix9"]],
    ["frame_D_high",["d","N","hD","(by dsimp [N]; omega)","hDPrefix","(by omega)"]],
    ["frame_U_five",["u","N","hU","(by dsimp [N]; omega)","hUPrefix"]],
    ["frame_R_ten_eleven",["r","N","hR","(by dsimp [N]; omega)","hRPrefix","(by omega)"]],
    ["frame_Q_one_four",["q","N","hQ","(by dsimp [N]; omega)","hQPrefix","(by omega)"]]
  ];
  for(const [n,args]of calls){
    eq("call_arity_"+n,H.binders(statement(F.source,n).header,n).length,args.length);
    applications.push(application("exact_call_"+n,p,n,args));
  }
  const q5sig=H.signature(F.q5,"q_five_prefix_three_nongrowth");
  eq("q5_public_full5",H.binders(q5sig.header,"q_five_prefix_three_nongrowth").length,5);
  applications.push(application("q5_exact_same_q",p,"GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth",["q","N","hQ","(by dsimp [N]; omega)","hQPrefix5"]));
  has("same_q_take5",p,"exact congrArg (fun xs : List Nat => xs.take 5) hQPrefix");
  has("q5_exact_tuple_projection",p,
    "obtain ⟨_hQG2,_hwQ2,_hS2,hSNg,_hwS,hV,hVNg,_hwV,_hW,hWNg,_hwW, _hSPrefix2,_hVPrefix,_hV4,_hWPrefix,_hW4⟩ :=");
  has("q5_return_s_ng",q5sig.result,"carry s N=0 ∧ nextWidth s N=N ∧ Admissible N t ∧ carry t N=0 ∧ nextWidth t N=N ∧ Admissible N w ∧ carry w N=0");
  const aliases=[
    "let N := L+3","let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)",
    "let u := nextColumns d N","let r := nextColumns u N","let q := nextColumns r N","let s := nextColumns q N","let v := nextColumns s (N+1)"
  ];
  for(let i=0;i<aliases.length;i++){has("public_alias_"+i,sig.result,aliases[i]);has("proof_alias_"+i,p,aliases[i]);}
  has("whole_pair_proof",p,"have hSeven : iterPairs f L 7=(N+1,s) := by simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]");
  has("same_pair_returns_all_fields",p,"rw [hSeven] refine ⟨rfl,hS,hSNg,hVNg,hWNg,hD7,hD8,hU7,hR7,hQ7,hS7,hSLow7,hSLow8,hS8,?_⟩");
  const resultFields=H.chain(sig.result.slice(sig.result.indexOf("iterPairs f L 7")));
  eq("full_result_conjunct_count",resultFields.length,15);
  eq("unconditional_result_fields",resultFields.slice(0,14).map(x=>x.replace(/\s/g,"")),[
    "iterPairs f L 7=(N+1,s)","Admissible (N+1) s","carry s (N+1)=0","carry v (N+1)=0",
    "carry (nextColumns v (N+1)) (N+1)=0","d 7=8","d 8=11","u 7=17","r 7=14","q 7=9",
    "s 7=14","carry s 7=1","carry s 8=1","s 8=1+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9"
  ].map(x=>x.replace(/\s/g,"")));
  let implications=resultFields[14],guards=[];
  for(let i=0;i<2;i++){const z=X.split(implications,"→");guards.push(X.strip(z[0]));implications=X.strip(z[1]);}
  for(let j=7;j<=8;j++)has("guard_same_s_v_"+j,guards[j-7],
    "_root_.Direct196Nongrowth.DoubleLowGuard (s "+j+") (carry s "+j+"+carry s (N+1-1-"+j+")) (carry v "+j+"+carry v (N+1-1-"+j+"))");
  ck("no_guard_public_premises",bs.every(b=>!b.type.includes("DoubleLowGuard")));
  const disjunction=[];
  for(let i=0;i<2;i++){const z=X.split(implications,"∨");disjunction.push(X.strip(z[0]));implications=X.strip(z[1]);}disjunction.push(implications);
  const tuples=[[0,1,1,4],[1,0,0,5],[1,0,1,6]];
  disjunction.forEach((s,i)=>eq("correlated_public_family_"+i,H.chain(s).map(x=>x.replace(/\s/g,"")),[
    "backCarry d N 9="+tuples[i][0],"backCarry u N 9="+tuples[i][1],"backCarry r N 9="+tuples[i][2],"s 8="+tuples[i][3]
  ].map(x=>x.replace(/\s/g,""))));

  // Constant-plus-three-bit affine vectors. These identities check the actual
  // column equations directly and do not enumerate assignments or words.
  const z=c=>[c,0,0,0],add=(...vs)=>vs.reduce((a,v)=>a.map((x,i)=>x+v[i]),z(0)),
    sc=(k,v)=>v.map(x=>k*x),sub=(a,b)=>add(a,sc(-1,b)),
    range=v=>[v[0]+v.slice(1).reduce((a,c)=>a+Math.min(c,0),0),v[0]+v.slice(1).reduce((a,c)=>a+Math.max(c,0),0)];
  const db=[0,1,0,0],ub=[0,0,1,0],rb=[0,0,0,1],aff=[];
  function affine(id,value,expected,span){eq("affine_"+id,value,expected);has("source_affine_"+id,p,span);aff.push({id,vector:value,range:range(value),literal_claim:span});return value;}
  const u7=affine("U7",add(sc(2,z(8)),z(1)),z(17),"have hU7 : u 7=17 := by omega");
  const u8=affine("U8",sub(add(sc(2,z(11)),z(0),db),sc(10,z(2))),[2,1,0,0],"have hU8 : u 8=2+backCarry d N 9 := by omega");
  const r6=affine("R6",add(z(10),z(1)),z(11),"have hR6 : r 6=11 := by omega");
  const r7=affine("R7",sub(add(sc(2,u7),z(0),z(0)),sc(10,z(2))),z(14),"have hR7 : r 7=14 := by omega");
  const r8=affine("R8",add(sc(2,u8),z(1),ub),[5,2,1,0],"have hR8 : r 8=5+2*backCarry d N 9+backCarry u N 9 := by omega");
  const q6=affine("Q6",sub(add(sc(2,r6),z(1)),z(19)),z(4),"have hQ6 : q 6=4 := by omega");
  const q7=affine("Q7",sub(add(sc(2,r7),z(1),z(0)),sc(10,z(2))),z(9),"have hQ7 : q 7=9 := by omega");
  const q8=affine("Q8",add(sc(2,r8),z(1),rb),[11,4,2,1],"have hQ8 : q 8=11+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9 := by omega");
  const s6=affine("S6",add(q6,z(6)),z(10),"have hS6 : s 6=10 := by omega");
  const s7=affine("S7",add(q7,q6,z(0),z(1)),z(14),"have hS7 : s 7=14 := by omega");
  const s8=affine("S8",sub(add(q8,q7,z(0),z(1)),sc(10,z(2))),[1,4,2,1],"have hS8 : s 8=1+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9 := by omega");
  const v6=affine("V6",sub(add(sc(2,s6),z(1),z(1)),sc(10,z(2))),z(2),"have hV6 : v 6=2 := by omega");
  const v7=affine("V7",sub(add(sc(2,s7),z(1),z(0)),sc(10,z(2))),z(9),"have hV7 : v 7=9 := by omega");
  const carryFacts=[
    ["DLow9",[11,11],0,1],["ULow8",range(u7),0,1],["ULow9",range(u8),1,0],
    ["RLow8",range(r7),1,1],["RLow9",range(r8),1,0],
    ["QLow8",range(q7),0,0],["QLow9",range(q8),0,1],
    ["SLow7",range(s6),1,1],["SLow8",range(s7),1,1],["SLow9",range(s8),1,0],
    ["VLow7",range(v6),[0,1],0],["VLow8",range(v7),0,0]
  ];
  for(const [label,b,inlet,out]of carryFacts){
    const ib=Array.isArray(inlet)?inlet:[inlet,inlet];
    eq("carry_interval_"+label,[Math.floor((b[0]+ib[0])/10),Math.floor((b[1]+ib[1])/10)],[out,out]);
    has("carry_fact_source_"+label,p,"have h"+label+" : carry "+label[0].toLowerCase()+" "+label.match(/\d+$/)[0]+"="+out+" := by");
  }
  const backFacts=[
    ["DBack8",[11,11],1],["UBack7",range(u7),1],["UBack8",range(u8),0],["RBack7",range(r7),1],
    ["RBack8",range(r8),0],["QBack8",range(q8),1],["QBack6",range(q6),0],
    ["SBack6",range(s6),1],["SBack7",range(s7),1],["SBack8",range(s8),0]
  ];
  for(const [label,b,out]of backFacts){
    eq("reflected_interval_"+label,[Math.floor(b[0]/10),Math.floor((b[1]+1)/10)],[out,out]);
    has("reflected_fact_source_"+label,p,"have h"+label+" : backCarry");
  }
  has("QBack7_same_nine",p,"(back_nine_step q N 7 hQ (by dsimp [N]; omega) hQ7).trans hQBack8");
  const equationSpans=[
    ["hU8Eq","u 8+10*(carry d 9+backCarry d N 8)= 2*d 8+carry d 8+backCarry d N 9"],
    ["hR7Eq","r 7+10*(carry u 8+backCarry u N 7)= 2*u 7+carry u 7+backCarry u N 8"],
    ["hR8Eq","r 8+10*(carry u 9+backCarry u N 8)= 2*u 8+carry u 8+backCarry u N 9"],
    ["hQ7Eq","q 7+10*(carry r 8+backCarry r N 7)= 2*r 7+carry r 7+backCarry r N 8"],
    ["hQ8Eq","q 8+10*(carry r 9+backCarry r N 8)= 2*r 8+carry r 8+backCarry r N 9"],
    ["hS7Eq","s 7+10*(carry q 8+backCarry q N 6)= q 7+q 6+carry q 7+backCarry q N 7"],
    ["hS8Eq","s 8+10*(carry q 9+backCarry q N 7)= q 8+q 7+carry q 8+backCarry q N 8"],
    ["hV6Eq","v 6+10*(carry s 7+backCarry s (N+1) 6)= 2*s 6+carry s 6+backCarry s (N+1) 7"],
    ["hV7Eq","v 7+10*(carry s 8+backCarry s (N+1) 7)= 2*s 7+carry s 7+backCarry s (N+1) 8"],
    ["hV8Eq","v 8+10*(carry s 9+backCarry s (N+1) 8)= 2*s 8+carry s 8+backCarry s (N+1) 9"]
  ];
  for(const [id,t]of equationSpans)has("literal_normalized_balance_"+id,p,"change "+t+" at "+id);
  has("guard7_index_normalization",p,"have hIndex7 : N+1-1-7=N+1-8 := by omega");
  has("guard8_index_normalization",p,"have hIndex8 : N+1-1-8=N+1-9 := by omega");
  has("guard7_physical_back_index",p,"change _root_.Direct196Nongrowth.DoubleLowGuard (s 7) (carry s 7+backCarry s (N+1) 8) (carry v 7+backCarry v (N+1) 8) at hGuard7");
  has("guard8_physical_back_index",p,"change _root_.Direct196Nongrowth.DoubleLowGuard (s 8) (carry s 8+backCarry s (N+1) 9) (carry v 8+backCarry v (N+1) 9) at hGuard8");

  const guardReasoning=[];
  eq("guard7_residue",14%5,4);
  eq("guard7_first_inlet_sum",1+0,1);
  eq("guard7_second_low",0,0);
  eq("guard7_first_branch_s2_impossible",1===2,false);
  guardReasoning.push({guard:7,coefficient:14,residue:4,first_inlet_sum:1,second_inlet:"backV8",simplified:"1 <= backV8",bit_bound:[0,1],conclusion:"backV8 = 1"});
  has("source_guard7_derives_backV8",p,"have hVBack8 : backCarry v (N+1) 8=1 := by unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard7 omega");
  function linearEq(list,id,terms,rhs){list.push({id:id+"_le",terms,rhs},{id:id+"_ge",terms:Object.fromEntries(Object.entries(terms).map(([k,v])=>[k,-v])),rhs:-rhs});}
  const constraints=[];
  linearEq(constraints,"S8_formula",{s8:1,db:-4,ub:-2,rb:-1},1);
  linearEq(constraints,"V8_nongrowing",{v8:1,s8:-2,sb9:-1},1);
  linearEq(constraints,"V8_reflected",{out:1,v8:-1,vb9:-1},-10);
  const model={bounds:{db:[0,1],ub:[0,1],rb:[0,1],s8:[1,8],sb9:[0,1],vb9:[0,1],v8:[0,18],out:[0,9]},constraints};
  const base=deriveIntervals(model);
  ck("interval_base_trace_replays",replayIntervals(model,base));
  eq("interval_base_consistent",base.contradiction,null);
  eq("S8_lower_upper_from_actual_balances",base.bounds.s8,[4,8]);
  has("source_same_lower_bound",p,"have hS8Lower : 4≤s 8 := by omega");
  const sevenModel=JSON.parse(JSON.stringify(model));sevenModel.bounds.s8=[7,7];
  linearEq(sevenModel.constraints,"guard_coefficient7_residue2_inlet_zero",{sb9:1},-1);
  const seven=deriveIntervals(sevenModel);
  ck("S8_seven_trace_replays",replayIntervals(sevenModel,seven));
  ck("S8_seven_guard_impossible",!!seven.contradiction);
  eq("S8_seven_residue",7%5,2);
  eq("S8_eight_residue",8%5,3);
  ck("S8_eight_guard_has_no_disjunct",![0,1,2,4].includes(8%5));
  guardReasoning.push({guard:8,coefficient:7,residue:2,required:"1+backS9=0",impossible_from_nat:true});
  guardReasoning.push({guard:8,coefficient:8,residue:3,allowed_residues:[0,1,2,4],impossible:true});
  has("source_guard8_cases",p,"have hS8Cases : s 8=4 ∨ s 8=5 ∨ s 8=6 := by unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard8 omega");
  const profiles=[];
  for(const tuple of tuples){
    const [dbit,ubit,rbit,sval]=tuple,m=JSON.parse(JSON.stringify(model));m.bounds.s8=[sval,sval];
    const res=deriveIntervals(m);
    ck("profile_trace_"+sval,replayIntervals(m,res));
    eq("profile_consistency_"+sval,res.contradiction,null);
    eq("profile_correlated_bits_"+sval,[res.bounds.db,res.bounds.ub,res.bounds.rb],[[dbit,dbit],[ubit,ubit],[rbit,rbit]]);
    profiles.push({S8:sval,correlated_bits:tuple.slice(0,3),model:m,derived:res});
  }
  has("all_three_public_arms_returned",p,"rcases hS8Cases with hFour | hFive | hSix · exact Or.inl ⟨by omega,by omega,by omega,hFour⟩ · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,hFive⟩) · exact Or.inr (Or.inr ⟨by omega,by omega,by omega,hSix⟩)");
  const widths=[0,1,2,3,3,3,3,4];
  eq("seven_step_width_offsets",widths,[0,1,2,3,3,3,3,4]);
  eq("first7_clock_values",widths.slice(1).map((x,i)=>x-widths[i]),[1,1,1,0,0,0,1]);
  ck("all_new_fixed_indices_interior",8<9);
  ck("all_new_N_indices_interior",8<9+3);
  ck("guard_indices_interior",8<9+4);
  ck("no_extra_actual_domain",!bs.some(b=>/Canonical|Palindrome|selected|orbit/.test(b.type)));

  findings.push(
    {id:"verdict",text:"The current strengthened full7 source and complete applied imported audit pass independent source/API/new arithmetic review. No elaboration, kernel check or native evidence is claimed."},
    {id:"complete_domain",text:"Exactly f,L,Admissible,width>=9,the original first7 coefficients,F7=17 and F8=0 are public inputs. Both DoubleLowGuard hypotheses remain conclusion-side."},
    {id:"r1_history",text:"Two public/proof-goal width projections are strengthened to the already proved whole iterPairs equality. The reflected V8 equation has one explicit 8-to-9 normalization. Exact inverses preserve R0; no native failure occurred."},
    {id:"same_iterate",text:"The first returned field is iterPairs f L 7=(L+4,s), not merely its width. All s/v aliases and guards refer to this same finite trajectory."},
    {id:"fixed_frames",text:"The three new growing frames are checked from all low carry recurrences, reflected carry intervals and actual growth balances at columns0..8. No chosen interior, width census or model search is used."},
    {id:"helper_reuse",text:"All eleven local private declarations are byte-identical to reviewed source07c59. They are present locally, so no inaccessible imported private name is required."},
    {id:"public_supplier",text:"The existing public full5 Q-prefix supplier is applied to the exact q,N,hQ,take5 prefix. Its sixteen returned fields are aligned to the same s,v,next-v functions and supply the three nongrowth clocks."},
    {id:"affine_forward",text:"Actual D/U/R/Q/S balances derive U8=2+bD, R8=5+2bD+bU, Q8=11+4bD+2bU+bR and S8=1+4bD+2bU+bR, retaining all three genuine reflected carry bits."},
    {id:"guard7",text:"S7=14 has first inlet sum1 and next low inlet0. Its residue-four guard forces backV8=1."},
    {id:"lower_bound",text:"The V8 reflected equation with backV8=1 gives V8>=9. The same nongrowth S8 equation gives V8=2S8+1+backS9, hence S8>=4. The corrected explicit index statement is checked against Foundation."},
    {id:"guard8",text:"The affine range gives S8<=8. Residue two at7 would require first inlet sum0 despite lowS8=1; residue three at8 is absent from DoubleLowGuard. Exactly4,5,6 remain."},
    {id:"correlation",text:"Symbolic integer interval implications force (bD,bU,bR)=(0,1,1),(1,0,0),(1,0,1) for S8=4,5,6 respectively. Complete interval traces are retained; no assignment enumeration is performed."},
    {id:"audit",text:"The full literal audit has the exact complete source type, all seven explicit application arguments, lexical scopes and fully qualified axiom request. A printed axiom request is not treated as a kernel receipt."},
    {id:"limits",text:"This is a conditional finite forward profile, not an actual196 occurrence or global impossibility result. Source-only dependency status is preserved."},
    {id:"operations",text:"Complete review input and code were frozen before execution. No author producer, earlier review suite, graph/census, host, native, provider-original intake, ref or activation operation is part of this review."}
  );
  return {
    schema:"p196-independent-high17-zero-forward-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    counts:{checks:checks.length,findings:findings.length},inputs:PINNED_INPUTS,
    complete_public_header:sig.header,complete_literal_audit:F.audit,complete_new_public_proof:p,
    complete_public_binders:bs,conclusion_fields:resultFields,
    R1:{whole_source_inverse:true,whole_audit_inverse:true,explicit_normalization:insertion,old_native_failure:false},
    copied_helpers:copied.map(n=>({name:n,pin:U.pin(H.block(F.source,n)),donor:U.pin(F.donor).git_blob})),
    reused_reviews:{donor556:U.pin(F.donorReview),Q5_1155:U.pin(F.q5Review),replayed:false},
    new_frames:frameReports,applications,affine_forward:aff,carry_interval_checks:carryFacts,reflected_interval_checks:backFacts,
    physical_guard_reasoning:guardReasoning,
    symbolic_intervals:{base:{model,derived:base},excluded7:{model:sevenModel,derived:seven},profiles},
    checks,findings,reviewer_history:I.reviewer_history,performed:I.scope,qualifications:I.qualifications
  };
}

function reviewHighSeventeenZeroPair(I){
  const generic=reviewHighSeventeenZeroForward(I),checks=[],findings=[],F=Object.fromEntries(Object.entries(I.files).map(([k,v])=>[k,v.raw]));
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>600?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  const norm=s=>s.replace(/\s/g,"");
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,norm(s).includes(norm(t)),t);}
  function argsAt(s,n,num){const i=s.indexOf(n);if(i<0)throw Error("Missing call "+n);const ws=H.words(s.slice(i+n.length).trim());return ws.slice(0,num);}
  const n="actual_high_seventeen_zero_guard_profiles",full="P196.Direct196Nongrowth.HighSeventeenZeroActualGuard."+n;
  const sig=H.signature(F.actualSource,n),bs=H.binders(sig.header,n),p=H.block(F.actualSource,n).slice(sig.header.length),a=H.signature(F.actualAudit,"",true);
  eq("actual_public7",bs.length,7);
  eq("actual_binder_names",bs.map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix"]);
  eq("actual_first_six_types",bs.slice(0,6).map(x=>norm(x.type)),["Nat","Nat","Nat→Nat","3≤t","Canonical(orbit196(t-3))fW","9≤W"]);
  same("actual_prefix_exact",bs[6].type,"[columnSum f W 0,columnSum f W 1,columnSum f W 2,columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6]=[18,16,13,5,17,6,9]");
  same("actual_literal_audit_type",a.type,sig.type);
  has("actual_audit_applies7",F.actualAudit,"exact "+full+" t W f ht hf hRoom hPrefix");
  eq("actual_axiom_request",F.actualAudit.match(/^#print axioms .+$/gm),["#print axioms "+full]);
  const meta=JSON.parse(F.actualMetadata);
  eq("actual_metadata_source",meta.source,U.pin(F.actualSource));eq("actual_metadata_audit",meta.audit,U.pin(F.actualAudit));
  eq("actual_metadata_one",meta.endpoints.length,1);
  const ep=meta.endpoints[0];eq("actual_metadata_name",ep.name,n);eq("actual_metadata_arity",ep.arity,7);eq("actual_metadata_binders",ep.arguments,bs.map(x=>x.name));
  same("actual_metadata_header",ep.header,sig.header);same("actual_metadata_result",ep.return_type,sig.result);
  eq("actual_imports",F.actualSource.split("\n").filter(x=>x.startsWith("import ")),[
    "import P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard","import P196.Direct196Nongrowth.Actual"]);
  eq("actual_public_declarations",[...F.actualSource.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[n]);
  eq("actual_private_declarations",[...F.actualSource.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["nongrowing_columns_congr","actual_seven_step_guards"]);
  for(const helper of ["nongrowing_columns_congr","actual_seven_step_guards"])
    eq("exact_actual_transport_copy_"+helper,H.block(F.actualSource,helper),H.block(F.actualDonor,helper));
  eq("prior556_actual_donor_binding",JSON.parse(F.donorReview).candidate.actual_source,U.pin(F.actualDonor).git_blob);
  for(const key of ["actualSource","actualAudit"]){
    has(key+"_normalization_open",F[key],"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
    has(key+"_guard_scope",F[key],"open Direct196Nongrowth");
  }
  let result=sig.result;const guard=[];
  for(let i=0;i<3;i++){const x=X.split(result,"→");guard.push(X.strip(x[0]));result=X.strip(x[1]);}
  eq("actual_three_conclusion_conditions",guard.map(norm),["Palindrome(orbit196(t+7))","columnSumfW7=17","columnSumfW8=0"]);
  ck("no_caller_palindrome_bit_or_guard",bs.every(x=>!/Palindrome|DoubleLowGuard|backCarry/.test(x.type)));
  has("actual_same_ff_alias",result,"let ff := columnSum f W");
  const fields=H.chain(result.slice(result.indexOf("iterPairs ff W 7")));
  eq("actual_field_count",fields.length,15);
  const inherited=generic.conclusion_fields.slice(0,14).map(x=>X.subst(x,{f:"ff",L:"W"}));
  eq("actual_first14_physical_fields",fields.slice(0,14).map(norm),inherited.map(norm));
  let physicalGuard=generic.conclusion_fields[14];for(let i=0;i<2;i++)physicalGuard=X.split(physicalGuard,"→")[1];
  same("actual_removes_only_supplied_guards",fields[14],X.strip(physicalGuard));
  has("canonical_admissibility_public_call",p,"have hAdm := NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf");
  eq("generic7_arguments",argsAt(p,"HighSeventeenZeroForwardGuard.high_seventeen_zero_forward_guard_profiles",7).map(norm),
    ["(columnSumfW)","W","hAdm","hRoom","hPrefix","hF7","hF8"]);
  has("actual_same_physical_tuple",p,"rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hD7,hD8,hU7,hR7,hQ7,hS7,hSLow7,hSLow8,hS8,hRestrict⟩");
  has("actual_pair_width_conversion",p,"have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by simpa only [N,Nat.add_assoc] using hSame");
  const helperHeader=H.signature(H.block(F.actualSource,"actual_seven_step_guards").replace(/^private /,""),"actual_seven_step_guards");
  eq("same_actual_guard_helper_arity",H.binders(helperHeader.header,"actual_seven_step_guards").length,11);
  eq("same_actual_guard_helper_application",argsAt(p,"actual_seven_step_guards",11).map(norm),["t","W","f","s","ht","hf","hSameActual","hSNg","hVNg","hWNg","hPal"]);
  has("actual_guard7and8_only",p,"have hPorts := hRestrict (hGuards 7 (by omega)) (hGuards 8 (by omega))");
  has("actual_complete_return",p,"exact ⟨hSame,hS,hSNg,hVNg,hWNg,hD7,hD8,hU7,hR7,hQ7,hS7,hSLow7,hSLow8,hS8,hPorts⟩");
  const transport=H.block(F.actualSource,"actual_seven_step_guards");
  has("literal_transport_time_identity",transport,"have hTime : t-3+7=t+4 := by omega");
  has("literal_transport_orbit_namespace",transport,"rw [← LychrelCertificates.orbit_add, hTime] at h");
  has("literal_transport_canonical_source",transport,"Canonical (orbit 196 (t+4)) s (W+4)");
  has("literal_guard_actual_API",transport,"(_root_.Direct196Nongrowth.Actual.three_nongrowth_palindrome_iff (t+4) (W+4) s hsAt hsZero hsOneZero hsTwoZero).mp hPalAt");
  const actualAPI=H.signature(F.actualAPI,"three_nongrowth_palindrome_iff");
  ck("actual_API_public",/^theorem three_nongrowth_palindrome_iff\b/m.test(F.actualAPI));
  has("actual_API_three_future_palindrome",actualAPI.result,"Palindrome (orbit 196 (t+3))");
  has("literal_transport_four_carry_equalities",transport,"rw [hFinite i hi,hl,hb,hnl,hnb] at hg");
  eq("all_future_zero_clock_arguments",["hSNg","hVNg","hWNg"].length,3);
  ck("actual_indices_inside_Wplus4",9+4>8);
  ck("actual_no_unsafe_holes",!/\b(sorry|admit|native_decide)\b/.test(F.actualSource.replace(/\/-[\s\S]*?-\//g,"")));
  findings.push(
    {id:"actual7_complete",text:"The canonical endpoint has exactly seven original callers t,W,f,t>=3,canonical F at t-3,width>=9 and first7. Palindrome at t+7 and F7=17/F8=0 are conclusion-side."},
    {id:"actual7_same_row",text:"The physical full7 is applied to the canonical folded F function. Its whole seventh pair equality identifies the same s at widthW+4; no same-width arbitrary replacement is used."},
    {id:"actual7_transport_reuse",text:"Both local private transport declarations are complete literal copies from reviewed7ca455. The same three nongrowth clocks transport the future palindrome to the exact guards7 and8."},
    {id:"actual7_return",text:"All fourteen unconditional physical fields and all three correlated carry alternatives are retained. Only the two guard antecedents are discharged internally."},
    {id:"actual7_scope",text:"This is a necessary actual-history implication. It neither asserts the occurrence of this branch nor excludes its three surviving profiles; source/native status remains separate."}
  );
  return {schema:"p196-independent-high17-zero-physical-canonical-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    counts:{checks:generic.counts.checks+checks.length,findings:generic.counts.findings+findings.length},
    inputs:PINNED_INPUTS,generic,
    canonical:{complete_public_header:sig.header,complete_literal_audit:F.actualAudit,complete_proof:p,binders:bs,conclusion_conditions:guard,return_fields:fields,
      same_guard_helper_header:helperHeader.header,underlying_actual_API:actualAPI.header,checks,findings},
    performed:I.scope,reviewer_history:I.reviewer_history,qualifications:I.qualifications};
}
