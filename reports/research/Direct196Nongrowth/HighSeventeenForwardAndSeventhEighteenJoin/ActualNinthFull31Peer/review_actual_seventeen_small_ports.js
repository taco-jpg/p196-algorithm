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


function portsIntervalCertificates(){
  function make(fixed){
    const bounds={},constraints=[];
    function le(id,terms,rhs){constraints.push({id,terms,rhs});}
    function eqn(id,terms,rhs){le(id+".le",terms,rhs);le(id+".ge",Object.fromEntries(Object.entries(terms).map(([k,v])=>[k,-v])),-rhs);}
    for(const q of ["k","j","c","b"]){for(const pos of [0,1,2])bounds[q+pos]=[0,18];for(const pos of [0,1,2,3]){bounds["l"+q+pos]=[0,1];bounds["r"+q+pos]=[0,1];}}
    bounds.f0=[6,18];bounds.f1=[0,100];bounds.om2=[0,9];bounds.m2=[0,18];bounds.lm3=[0,1];
    const low=[0,1,0,1],back=[0,1,0,0];
    ["k","j","c","b"].forEach((q,z)=>{bounds["l"+q+"0"]=[low[z],low[z]];bounds["r"+q+"0"]=[back[z],back[z]];});
    bounds.k0=[5,5];bounds.b0=[2,8];bounds.lb1=[0,0];
    eqn("reviewed_F_current",{f0:1,b0:-2,rb1:-1},1);
    for(const q of ["k","j","c","b"])for(const p of [0,1]){
      le(q+p+".low.lower",{["l"+q+(p+1)]:10,[q+p]:-1,["l"+q+p]:-1},0);
      le(q+p+".low.upper",{[q+p]:1,["l"+q+p]:1,["l"+q+(p+1)]:-10},9);
      le(q+p+".back.lower",{["r"+q+p]:10,[q+p]:-1,["r"+q+(p+1)]:-1},0);
      le(q+p+".back.upper",{[q+p]:1,["r"+q+(p+1)]:1,["r"+q+p]:-10},9);
    }
    const pairs=[["k","j"],["j","c"],["c","b"],["b","f"]];
    for(const [q,n]of pairs)for(const p of [0,1])eqn(q+p+".NG",{[n+p]:1,["l"+q+(p+1)]:10,["r"+q+p]:10,[q+p]:-2,["l"+q+p]:-1,["r"+q+(p+1)]:-1},0);
    bounds.k1=[4,4];
    le("k2.back.lower",{rk2:10,k2:-1,rk3:-1},0);
    le("k2.back.upper",{k2:1,rk3:1,rk2:-10},9);
    eqn("actual_growing_M_i2",{k2:1,om2:-1},9);
    eqn("actual_M_i2_column",{om2:1,lm3:10,m2:-1},1);
    for(const[k,v]of Object.entries(fixed))bounds[k]=Array.isArray(v)?v:[v,v];
    return {bounds,constraints,meaning:{indices:"0=i,1=i+1,2=i+2,3=i+3",l:"actual low carry",r:"actual reflected carry",q:"actual folded coefficient",old_small:"F_i<=8 supplies K_i+1=4,M_i+1=9,lowM_i+2=1,backM_i+1=backM_i+2=0",growth:"Same growing M map at i+2, not a new premise."}};
  }
  const cases=[
    ["small_without_zero_ray",{f0:[6,8]},false,{}],
    ["excluded_reflected_zero",{f0:[6,8],rk2:0},false,{k2:[9,9],om2:[0,0],m2:[9,9],lm3:[1,1]}],
    ["small_after_zero_ray",{f0:[6,8],rk2:1},false,{j1:[9,9],lk2:[0,0],lj2:[1,1]}],
    ["seven_Jback_zero",{f0:7,rk2:1,rj2:0},false,{b0:[3,3],rk1:[0,0],rj1:[0,0],rc1:[1,1],rb1:[0,0],j1:[9,9],c1:[9,9],b1:[9,9],f1:[18,18],lc2:[0,0],lb2:[0,0],rc2:[1,1],rb2:[0,0]}],
    ["seven_Jback_one",{f0:7,rk2:1,rj2:1},true,{}],
    ["eight_Jback_one_impossible",{f0:8,rk2:1,rj2:1},true,{}],
    ["eight_Jback_zero",{f0:8,rk2:1,rj2:0},false,{b0:[3,3],rk1:[0,0],rj1:[0,0],rc1:[1,1],rb1:[1,1],j1:[9,9],c1:[9,9],b1:[9,9],f1:[9,9],lc2:[0,0],lb2:[0,0],rc2:[1,1],rb2:[1,1]}]
  ];
  return cases.map(([id,fixed,contradiction,expected])=>{const model=make(fixed),result=deriveIntervals(model);return {id,model,result,expected_contradiction:contradiction,expected};});
}

const PINNED_INPUTS={
  "highSource": {
    "bytes": 171909,
    "sha256": "c1ea60421e25ecf2a81f615ed1746b7d249cd87e120afe2ddf0c9265c85bbde4",
    "git_blob": "0f0bcb7d293dcfe5fb094bc2c81a4d3eff500567"
  },
  "highAudit": {
    "bytes": 189493,
    "sha256": "f52f4daa77c0b1d5f08035fe9bb77a07dfa10e2b5284f0629d375fe99b642449",
    "git_blob": "3261768091ca7279509c238d6f5cf177e3611eb7"
  },
  "highAuthorRepro": {
    "bytes": 5277,
    "sha256": "aef3f176fde14cd38ac27b59be47ed7af13f99bd870ea11a4b8f664523da753f",
    "git_blob": "b36df6f8c644cca3fb0d177b2552aff1d144560c"
  },
  "highLedger": {
    "bytes": 4424,
    "sha256": "a2df151c9704801836cd6f2853aa420e9dcad12ba1cd36d9765416453f76c29b",
    "git_blob": "b2383a9a1acac8fe0e63d56d9b5f08dedc777968"
  },
  "smallSource": {
    "bytes": 164801,
    "sha256": "460e06cb25054a6a5b17d37c0189bb7338c3c123c96bd2d09cd3d712bbb3f247",
    "git_blob": "847a7e9da58ecf48216cd1b7e92e7135b2c5e03f"
  },
  "smallAudit": {
    "bytes": 189640,
    "sha256": "2fa6bfeeb8bf58f70793316a635e78b12dc3748c6693d7ec151f8f45eea00809",
    "git_blob": "012d9571e9b800d35897a9260a5d3be72f8a6920"
  },
  "smallAuthorRepro": {
    "bytes": 4453,
    "sha256": "3628cf98240c60b5bf051260550c85b3db667ef4e1a50117e3c019214f1c6529",
    "git_blob": "672c51bf715f86dbce165905b2ee28858cdda5e6"
  },
  "smallLedger": {
    "bytes": 2737,
    "sha256": "3693a06acfb2f1aafea6b7bc37bc0e7562146e0ed777dc6754b94af9c7dfdc4f",
    "git_blob": "3e9d1d019a9cac8165c7e5a2dd5fa273832860a8"
  },
  "parentSource": {
    "bytes": 166293,
    "sha256": "acbc4b7c9f9ae44bcdd7086b5b3ae68cb0b02096f5661f42d7c086a0cdd6c68a",
    "git_blob": "954a6ebc98ce9578ba7c92b4f3a84b96d17c3418"
  },
  "parentAudit": {
    "bytes": 188949,
    "sha256": "98316bcba2d6c947941e3323603cc77edd81179addd9a8070cff84bc6a3385a8",
    "git_blob": "1aa3eb0dd0d6d32f622ffa4dd442187e7c7c9a1c"
  },
  "forwardSource": {
    "bytes": 13475,
    "sha256": "4eaa5f456df928e94dadbe2c10d37173bdc3c3d91e0388f4b0835093673c8e32",
    "git_blob": "76bd9e6b696aeaf0893bcd238a2dbde0058d1b63"
  },
  "forwardAudit": {
    "bytes": 2137,
    "sha256": "7041f3edfcb26a03f5c60a597446372a149ec4547cbd9ac29e46e95d1ebf7129",
    "git_blob": "0604297f73abc3d684ed3a565cf185ded9a2ea06"
  },
  "olderSmallSource": {
    "bytes": 9919,
    "sha256": "cf5a84483105617e70269027668c96067c14f0ce7f718148f9d776c456dc7358",
    "git_blob": "9fc02b01ac2ec7b97686d40ff64a28e4d4ed3fd9"
  },
  "olderSmallAudit": {
    "bytes": 1627,
    "sha256": "9d7d270d19aaa77677b789a5ad4e96e6743c2560166d3336cd8f5a27b21538f9",
    "git_blob": "953c2eec957ef4c5ac7b2e60af2832856d3a65e9"
  },
  "olderProfileSource": {
    "bytes": 21642,
    "sha256": "9f4c7f8402eb8b460066738f2c40c76e8038bcd945b80153891ead14b2dbc0ed",
    "git_blob": "e3960ff581ddaeac441f34ad26e56436f3653310"
  },
  "earlierSource": {
    "bytes": 84532,
    "sha256": "2c342e1a571a20f6680c88fe57c462d72697e308eb62411a1268ef96d0ccd663",
    "git_blob": "be4b6539bd66fa7b85a567ff81d5c73243555b45"
  },
  "portsSource": {
    "bytes": 43639,
    "sha256": "95c84d3449c282c735d44c12224069ab5b4ad4543454b1662f083a07c829d539",
    "git_blob": "48125cee3647ce408865faf870298a52e5d003e1"
  },
  "portsFragment": {
    "bytes": 8906,
    "sha256": "8d56a993e302b2522ff3d141eed6286b93c4277a37509003d1f4d2d2257cb4ca",
    "git_blob": "aef1837e91264de8a8c6772c020b374434bcd676"
  },
  "root63Review": {
    "bytes": 4605,
    "sha256": "b9c8570a8cb53423e524e83cf6ae929c450b572a30b8a09bff21d7a2c0a8e1ab",
    "git_blob": "f8808f15218f1ab0841b1d3cd95d17219b49a611"
  },
  "parent607Review": {
    "bytes": 5930,
    "sha256": "d4a2a0597c16392803e9cc5f1ccb2fd61b41db1552c3c0bda77734b3018c6250",
    "git_blob": "cee20516609cf583b42132fe69a57df9245bbe67"
  },
  "sevenSource": {
    "bytes": 5421,
    "sha256": "2c26a456cb4c1cd986c6c230a444a8be31f2a7553f68fdf1d44bdb1f6b342340",
    "git_blob": "b7aaabf1fb0a34e945d7a60e859ce85371a2f5cf"
  },
  "sevenAudit": {
    "bytes": 3828,
    "sha256": "2a0b49d07f30541af1022202603214dce256f1fefa66f444a49f8200ae242297",
    "git_blob": "1bcb08807fd1342fd1f2cf91f5dbebe0941d00d0"
  },
  "seven311Review": {
    "bytes": 4532,
    "sha256": "0e64a9d6f83517425eb639e11400b23b5e7b15b4760ba984cf68d0137162d2bc",
    "git_blob": "605403234237218c9a8b7902878873ff0fc97a8f"
  },
  "noEight279Review": {
    "bytes": 5111,
    "sha256": "c60500bc46141f1225860cd6925dec8d20cd710bb3b066dd25a709b1125ce60b",
    "git_blob": "5b1bb0cdb8a1f560ff16a8f4b4c2bece8c8a17c2"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "prefixObstruction": {
    "bytes": 11637,
    "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
    "git_blob": "bddb63494cb05566e4013ecc37bb0ad00c35c7d6"
  },
  "richSource": {
    "bytes": 25718,
    "sha256": "3f68ac98c47a2a41cf0e9e7cb153cd744a8216dee7e840c4733e2dffc92e4f9e",
    "git_blob": "60a36d598cb38e1036cb4195067e540a844eaff5"
  },
  "phaseSource": {
    "bytes": 6426,
    "sha256": "25b22d750a2db7b77f5dc110cf110616572a49d6c76ed0cea2610b7abe0839db",
    "git_blob": "a6994329454f0f80011e8c0e8ad224d48f7bb483"
  },
  "root69Source": {
    "bytes": 8444,
    "sha256": "ad62043238a6604ed8aa631027d561ed7f913827830e395e366991dc5b60648c",
    "git_blob": "5ece5e18fa0915dd847742c3da3a0b09e4c48e0a"
  },
  "older531Review": {
    "bytes": 5400,
    "sha256": "3e6aa37d85871b4d336453edc64ec1641c7a13caf2fa546e0d54b56375531af6",
    "git_blob": "723d3d328208e825908650d079c67b28cf2690be"
  },
  "canonicalDonor": {
    "bytes": 163480,
    "sha256": "b4ec71b265529c844c182c36771c5f5fe11c1a5203d178f4a2d7f3057612c009",
    "git_blob": "f10093326f6dae2b24717dd97d3eabfe2d3169f8"
  },
  "portsAudit": {
    "bytes": 10450,
    "sha256": "72bdd53cdcd35547bfd71ee3fd1a091a20074e89f80893dfd925023cb26671f0",
    "git_blob": "53fbd046aa4b41783277b92e735806a6a2c0ab15"
  },
  "portsAuthorRepro": {
    "bytes": 4011,
    "sha256": "13db081e4db71d1398b7711f35359c49579c1e9a5cc1d458682b5d0a308fbbdb",
    "git_blob": "d9173c7ab386a19610d21561ee0ce5f8e728ae07"
  },
  "portsOldSource": {
    "bytes": 31924,
    "sha256": "b172d3df795394bad34535d3a88c0a17e38871d5fb72fff6721fb3297f7f4ffe",
    "git_blob": "5233cd4fb946f8e8f05feed597ecbc4213aff6cb"
  },
  "portsOldAudit": {
    "bytes": 7294,
    "sha256": "845ade867f43514a2fc833f5a44f4a7e9309a0a579266daa7fb6f7977bebec63",
    "git_blob": "ac93b327b40793362b8d75a406a707a85f2adf9b"
  },
  "zeroRaySource": {
    "bytes": 5121,
    "sha256": "a0f307faf1fc3919a4013098fc04a1e78db3bc1bff3c105d6ff8807b1c90233e",
    "git_blob": "ad3d3555417ceeebee040853d685087109029643"
  },
  "zeroRayAudit": {
    "bytes": 751,
    "sha256": "5d4519e7ff14f0b84a53f2c106150f817531c9296624c88ae7f3e37f60debc4f",
    "git_blob": "c5d97d5945455d5afe7c19b1c483142a06694bd0"
  },
  "zeroRay513Review": {
    "bytes": 6049,
    "sha256": "62f1c302426896c9a4579709ac9ec004f4fe8c657c22a8c5085943a850cb9cd8",
    "git_blob": "b74c3e60bfe0b95a8ab6c39fdfe1e4f137987e3c"
  },
  "cut636Review": {
    "bytes": 8503,
    "sha256": "8506ffc76be1824ab9f42448b37c2ea2eafefcd055040e37ac492a700819d497",
    "git_blob": "b3d83cce0b1783621e6077834e3ec3ca851f10f1"
  },
  "root63Report": {
    "bytes": 67737,
    "sha256": "5fd5ec6d4952efcd58212174e3cd9d4d6d296aeb4e8a61353a034190d2551f28",
    "git_blob": "ad20841e1ce90e8c2986a7e2fd79688fc2e4ac02"
  },
  "full31CoverageNote": {
    "bytes": 414,
    "sha256": "acc1a6572df3c9bb53660d93abd392dba6ff007e273724cc23fed9e233c6520c",
    "git_blob": "a11909a4fb679270ce8bece67c4452f1d7d02d85"
  }
};

function reviewSeventeenSmallActualDeltas(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>450?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function count(s,t){return s.split(t).length-1;}
  function seq(t,op,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,op);a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
  function im(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
  function ex(t){t=X.strip(t);if(!t.startsWith("∃"))throw Error("Expected existential");const st=[],C={")":"(","]":"[","}":"{"};for(let i=1;i<t.length;i++){const c=t[i];if(c===","&&!st.length)return{quantifier:t.slice(0,i+1),body:t.slice(i+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiters");}throw Error("Existential comma");}
  function actual(t){const top=X.split(t,"∧"),g=im(top[1],3),outer=ex(g.result),of=seq(outer.body,"∧",12),ig=im(of[11],3),cut=ex(ig.result),cf=seq(cut.body,"∧",8);return{old:top[0],guards:g.guards,outer,of,ig,cut,cf};}
  function argsAt(s,n,num,occ=0){let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function privateNames(s){return [...s.matchAll(/^private (?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function opens(s){return s.match(/^open .+$/gm)||[];}
  function auditSig(s){const a=H.signature(s,"",true);let t=a.result;if(!t.startsWith("∀"))throw Error("Expected full universal audit");t=t.slice(1).trim();const st=[],C={")":"(","]":"[","}":"{"};for(let i=0;i<t.length;i++){const c=t[i];if(c===","&&!st.length){const binder=t.slice(0,i);return H.signature("theorem audited "+binder+" : "+t.slice(i+1)+" := by\n  trivial","audited");}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Audit universal delimiters");}throw Error("Audit comma");}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function proofSpan(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<i)throw Error("Missing proof span");return s.slice(i,j);}
  function application(id,src,call,signature,expected){const got=argsAt(src,call,expected.length),bs=H.binders(signature.header,signature.header.match(/^theorem\s+(\w+)/)[1]);eq(id+".arity",bs.length,expected.length);eq(id+".arguments",got,expected);return bs.map((b,i)=>({position:i+1,binder:b.name,type:b.type,argument:got[i]}));}

  eq("input.schema",I.schema,"p196-independent-seventeen-small-actual24-and-ports31-input-v1");
  for(const[k,p]of Object.entries(PINNED_INPUTS)){
    ck("input.present."+k,typeof I.files[k]?.raw==="string");
    const q=U.pin(I.files[k].raw);
    for(const f of ["bytes","sha256","git_blob"])eq("input.identity."+k+"."+f,q[f],p[f]);
    F[k]=I.files[k].raw;
  }
  for(const k of["prior_suite_replays","author_builder_runs","old_data_replays","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  for(const[k,n]of[["parent607Review",607],["seven311Review",311],["noEight279Review",279],["older531Review",531],["zeroRay513Review",513],["cut636Review",636]])eq("reuse."+k+".checks",JSON.parse(F[k]).checks,n);
  eq("reuse.root63.count",JSON.parse(F.root63Review).counts.checks,320);
  eq("reuse.root63.report_identity",U.pin(F.root63Report).git_blob,"ad20841e1ce90e8c2986a7e2fd79688fc2e4ac02");
  has("scope.coverage_gap_not_relabelled",F.full31CoverageNote,"had author83+16 only");
  eq("scope.ports_author_only",JSON.parse(F.portsAuthorRepro).checks,83);
  const full24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
  const names={parent:"actual196_older_third_high_older_restriction",high:"actual196_older_third_seventeen_nine_following",small:"actual196_older_third_small_ninth_restrictions"};
  const mods={parent:"ActualElevenOlderThirdHighOlderExclusion",high:"ActualElevenOlderThirdSeventeenNineFollowing",small:"ActualElevenOlderThirdSmallNinthExclusion"};
  const cfgs=[
    {tag:"high",src:"highSource",audit:"highAudit",old:"parentSource",oldAudit:"parentAudit",oldTag:"parent",imports:["P196.Direct196Nongrowth."+mods.parent,"P196.Direct196Nongrowth.HighSeventeenZeroFollowingProfiles","P196.Direct196Nongrowth.OlderSmallMatchedEighth"]},
    {tag:"small",src:"smallSource",audit:"smallAudit",old:"highSource",oldAudit:"highAudit",oldTag:"high",imports:["P196.Direct196Nongrowth."+mods.high,"P196.Direct196Nongrowth.GroupThreeCutEightActualSmallNinthObstruction","P196.Direct196Nongrowth.GroupThreeCutEightMatchedFollowing"]}
  ];
  const contracts=[],deltas=[],parsed={},proofs={},newConsequences={},applications=[];
  for(const cfg of cfgs){
    const tag=cfg.tag,n=names[tag],oldn=names[cfg.oldTag],s=H.signature(F[cfg.src],n),os=H.signature(F[cfg.old],oldn),bs=H.binders(s.header,n),obs=H.binders(os.header,oldn),as=auditSig(F[cfg.audit]),oas=auditSig(F[cfg.oldAudit]),proof=body(F[cfg.src],n);
    eq(tag+".public_count",(F[cfg.src].match(/^theorem /gm)||[]).length,1);eq(tag+".arity",bs.length,24);eq(tag+".names",bs.map(x=>x.name),full24);
    for(let i=0;i<24;i++){eq(tag+".binder."+i,bs[i],obs[i]);eq(tag+".audit_binder."+i,H.binders(as.header,"audited")[i],bs[i]);}
    eq(tag+".imports",imports(F[cfg.src]),cfg.imports);eq(tag+".scope_opens",opens(F[cfg.src]),opens(F.parentSource));eq(tag+".audit_scope",opens(F[cfg.audit]),opens(F.parentAudit));
    for(const x of["set_option autoImplicit false","set_option Elab.async false"])has(tag+".option."+x,F[cfg.src],x);
    const expectedHelpers=tag==="high"?privateNames(F.parentSource):privateNames(F.canonicalDonor);
    eq(tag+".private_helpers",privateNames(F[cfg.src]),expectedHelpers);
    for(const h of expectedHelpers)eq(tag+".literal_helper."+h,H.block(F[cfg.src],h),H.block(F.parentSource,h));
    const old=actual(os.result),cur=actual(s.result),oa=actual(oas.result),ca=actual(as.result),op=im(old.cf[7],1),cp=im(cur.cf[7],1),oap=im(oa.cf[7],1),cap=im(ca.cf[7],1),addition=X.split(cp.result,"∧"),auditAddition=X.split(cap.result,"∧");
    eq(tag+".entire_original_output",cur.old,old.old);eq(tag+".audit_original_output",ca.old,oa.old);
    eq(tag+".same8_witnesses",cur.outer.quantifier,old.outer.quantifier);eq(tag+".audit_same8_witnesses",ca.outer.quantifier,oa.outer.quantifier);
    eq(tag+".same_stop",cur.cut.quantifier,old.cut.quantifier);eq(tag+".audit_same_stop",ca.cut.quantifier,oa.cut.quantifier);
    for(let i=0;i<3;i++){eq(tag+".outer_guard."+i,cur.guards[i],old.guards[i]);eq(tag+".inner_guard."+i,cur.ig.guards[i],old.ig.guards[i]);}
    for(let i=0;i<11;i++){eq(tag+".retained_outer_record."+i,cur.of[i],old.of[i]);eq(tag+".retained_audit_outer_record."+i,ca.of[i],oa.of[i]);}
    for(let i=0;i<7;i++){eq(tag+".retained_stop_record."+i,cur.cf[i],old.cf[i]);eq(tag+".retained_audit_stop_record."+i,ca.cf[i],oa.cf[i]);}
    eq(tag+".same_palindrome_guard",cp.guards,op.guards);eq(tag+".audit_palindrome_guard",cap.guards,oap.guards);
    same(tag+".complete_parent_palindrome_result",addition[0],op.result);same(tag+".complete_parent_audit_palindrome_result",auditAddition[0],oap.result);same(tag+".audit_new_result",auditAddition[1],addition[1]);
    eq(tag+".new_pal_unique",count(s.header,cur.cf[7]),1);eq(tag+".old_pal_unique",count(os.header,old.cf[7]),1);
    eq(tag+".whole_header_inverse",s.header.replace(cur.cf[7],old.cf[7]).replace(n,oldn).trimEnd(),os.header.trimEnd());
    eq(tag+".whole_expanded_audit_inverse",F[cfg.audit].replace(ca.cf[7],oa.cf[7]).replaceAll(mods[tag],mods[cfg.oldTag]).replaceAll(n,oldn),F[cfg.oldAudit]);
    const fq="P196.Direct196Nongrowth."+mods[tag]+"."+n;
    eq(tag+".audit_application",argsAt(F[cfg.audit],fq,24),full24);
    has(tag+".audit_introduction",F[cfg.audit],"intro "+full24.join(" "));has(tag+".axioms_request",F[cfg.audit],"#print axioms "+fq);
    eq(tag+".one_imported_example",(F[cfg.audit].match(/^example\s*:/gm)||[]).length,1);
    eq(tag+".parent24_application",argsAt(proof,mods[cfg.oldTag]+"."+oldn,24),full24);
    for(const t of["refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird","hParent.2 hr6 hD5 hThird","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,","intro hM11 hGroup hF6","hExtra hM11 hGroup hF6","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","hNine,hRoomF,hSelected,?_⟩","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"])has(tag+".witness_construction."+t,proof,t);
    ck(tag+".new_proof_no_unsafe_bypass",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(proof));
    parsed[tag]=cur;proofs[tag]=proof;newConsequences[tag]=addition[1];
    deltas.push({tag,original_source:PINNED_INPUTS[cfg.old],source:PINNED_INPUTS[cfg.src],whole_header_inverse:true,whole_audit_inverse:true,old_palindrome_clause:U.pin(old.cf[7]),new_palindrome_clause:U.pin(cur.cf[7]),new_conclusion:addition[1],witnesses:cur.outer.quantifier,stop:cur.cut.quantifier});
    contracts.push({module:"P196.Direct196Nongrowth."+mods[tag],endpoint:n,arity:24,complete_public_header:s.header,complete_literal_audit:F[cfg.audit],complete_new_proof:proof,binders:bs});
  }
  const canonicalOld=body(F.canonicalDonor,"actual196_older_third_palindrome_high_matched_following");
  for(const tag of ["high","small"]){
    eq(tag+".literal_canonical_five_edges",proofSpan(proofs[tag],"  have hKStep :","  have hBNG :")+proofSpan(proofs[tag],"  have hBNG :",tag==="high"?"  have hCBack8Bit :":"  have hEight :="),proofSpan(canonicalOld,"  have hKStep :","  have hCBack8Bit :"));
    for(const [time,map]of[[8,"hMK"],[7,"hKJ"],[6,"hJC"],[5,"hCB"],[4,"hBF"]]){
      has(tag+".time_step."+time,proofs[tag],"same_actual_previous_step t "+time+" (by decide) (by omega)");
      has(tag+".same_actual_map."+map,proofs[tag],"have "+map+" : ∀ i, i<N+1 → nextColumns");
    }
    has(tag+".derive_width_time",proofs[tag],"DecimalWidthGrowth.numeric196_width_bounds t");
    has(tag+".same_current_width",proofs[tag],"(orbit 196 t) d z L Z hd hz");
    has(tag+".M_actual_admissibility",proofs[tag],"canonical_admissible (orbit 196 (t-8)) m N hm");
  }
  same("high.guard_F17",im(newConsequences.high,1).guards[0],"columnSum f U 7=17");
  same("small.guards_cut8",im(newConsequences.small,2).guards[0],"matchedStop=8");
  same("small.guards_F8ten",im(newConsequences.small,2).guards[1],"columnSum f U 8=10");
  const highFields=seq(im(newConsequences.high,1).result,"∧",14);
  const highExpected=["columnSum f U 8=0","columnSum k K 8=9","columnSum j J 8=9","columnSum c C 8=9","columnSum b B 8=9","columnSum m N 8=6 ∨ columnSum m N 8=15","carry (columnSum k K) 9=0","carry (columnSum j J) 9=1","carry (columnSum c C) 9=0","carry (columnSum b B) 9=1","backCarry (columnSum k K) (N+1) 9=1","backCarry (columnSum j J) (N+1) 9=0","backCarry (columnSum c C) (N+1) 9=1","backCarry (columnSum b B) (N+1) 9=1"];
  highFields.forEach((v,i)=>same("high.result."+i,v,highExpected[i]));
  same("small.exact_new_result",im(newConsequences.small,2).result,"columnSum f U 9≠8 ∧ (columnSum f U 9=7 → columnSum f U 10=0 ∨ columnSum f U 10=18)");
  same("same_stop.midpoint",parsed.high.cf[1],"2*matchedStop≤N");
  same("same_stop.nine_interval",parsed.high.cf[4],"∀ i, 6≤i → i<matchedStop → columnSum f U i=9");
  has("high.N14_internal",proofs.high,"have hN : 14≤N := by omega");
  has("small.N16_internal",proofs.small,"have hN : 16≤N := by omega");
  has("high.parent_older_clause",proofs.high,"have hOlder := hExisting.2 hHigh");
  has("high.parent_same_stop7",proofs.high,"have hAtSeven : matchedStop=7 := (hExisting.1.2 hHigh).1");
  const eName="actual196_older_third_group3_f6_three_twelve",eSig=H.signature(F.earlierSource,eName);
  eq("earlier.same24_domain",H.binders(eSig.header,eName),H.binders(H.signature(F.parentSource,names.parent).header,names.parent));
  const eg=im(X.split(eSig.result,"∧")[1],3),eb=seq(eg.result,"∧",3),ej=ex(eb[2]),ejf=seq(ej.body,"∧",2),em=ex(ejf[1]),emf=seq(em.body,"∧",6),es=ex(emf[5]),esf=seq(es.body,"∧",2),ev=ex(esf[1]),evf=seq(ev.body,"∧",2),ew=ex(evf[1]),ewf=seq(ew.body,"∧",2),exg=im(ewf[1],1),exx=ex(exg.result),exf=seq(exx.body,"∧",17);
  const mfields=seq(emf[0],"∧",12);
  const projectionChecks=[
    ["Mcanonical",mfields[0],"Canonical (orbit 196 (t-8)) m N"],
    ["Mgrowth",mfields[6],"carry (columnSum m N) N=1"],
    ["N13",mfields[3],"13≤N"],
    ["Scanonical",X.project(esf[0],[1,1]),"Canonical (orbit 196 (t-9)) s P"],
    ["Smap",X.project(esf[0],[1,2,2,1]),"∀ i, i<N → nextColumns (columnSum s P) P i=columnSum m N i"],
    ["Sgrow_marker",X.project(X.split(X.project(esf[0],[2,2]),"∨")[0],[1]),"columnSum m N 1=2"],
    ["Sng_clock",X.project(X.split(X.project(esf[0],[2,2]),"∨")[1],[2,1]),"carry (columnSum s P) P=0"],
    ["Sng_width",X.project(X.split(X.project(esf[0],[2,2]),"∨")[1],[2,2]),"P=N"],
    ["Vcanonical",X.project(evf[0],[1]),"Canonical (orbit 196 (t-10)) v R"],
    ["Vmap",X.project(evf[0],[2,2,2,1]),"∀ i, i<P → nextColumns (columnSum v R) R i=columnSum s P i"],
    ["Vgrow_marker",X.project(X.split(X.project(evf[0],[2,2,2,2,2,2]),"∨")[0],[1]),"columnSum m N 1=2"],
    ["Vng_clock",X.project(X.split(X.project(evf[0],[2,2,2,2,2,2]),"∨")[1],[2,1]),"carry (columnSum v R) R=0"],
    ["Vng_width",X.project(X.split(X.project(evf[0],[2,2,2,2,2,2]),"∨")[1],[2,2,2]),"N=R"],
    ["Wcanonical",X.project(ewf[0],[1]),"Canonical (orbit 196 (t-11)) w Q"],
    ["Wwidth",X.project(ewf[0],[2,1]),"Q=R"],
    ["Wmap",X.project(ewf[0],[2,2,1]),"∀ i, i<R → nextColumns (columnSum w Q) Q i=columnSum v R i"],
    ["Wng_clock",X.project(ewf[0],[2,2,2,1]),"carry (columnSum w Q) Q=0"],
    ["Xcanonical",exf[0],"Canonical (orbit 196 (t-12)) x T"],
    ["Xroom",exf[1],"12≤T"],
    ["Xmap",exf[2],"∀ i, i<Q → nextColumns (columnSum x T) T i=columnSum w Q i"],
    ["Xgrow",exf[7],"carry (columnSum x T) T=1"],
    ["Xwidth",exf[8],"Q=T+1"],
    ["M6_3_or12",exf[16],"wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6 → columnSum m N 6=3 ∨ columnSum m N 6=12"]
  ];
  for(const [id,a,b]of projectionChecks)same("earlier.projection."+id,a,b);
  has("earlier.quadruple_membership",X.project(ewf[0],[2,2,2,2]),"fiveQuadruples");
  has("earlier.Xpair_membership",exf[13],"survivingPairs");

  const rich=seq(parsed.high.cf[0],"∧",8),rows=seq(rich[5],"∨",8);
  same("high.rich_minimum7",X.project(rich[0],[1]),"7≤matchedStop");
  const rowFields=rows.map(r=>seq(r,"∧",11));
  const rhs=["9","9","(backCarry (columnSum b B) (N+1) (matchedStop+1))","2+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1))","6+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1))","10+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1))","14+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1))","9"],upper=[9,9,1,5,9,13,17,9];
  for(let i=0;i<8;i++){same("high.row"+i+".Fformula",X.split(rowFields[i][4],"=")[1],rhs[i]);if(i!==6)ck("high.row"+i+".excludes_F17",upper[i]<17,{upper:upper[i],actual_C_B_back_carries:"bounded by1"});}
  const highFamily=proofSpan(proofs.high,"  have hHighFamily :","  obtain ⟨hKSeven");
  has("high.select_seventh_row",highFamily,"· exact h7");eq("high.excluded_other_rows",(highFamily.match(/· omega/g)||[]).length,7);
  const phase=im(rich[6],1),phaseFields=X.split(phase.result,"∧"),phaseChoices=seq(phaseFields[0],"∨",3);
  same("high.phase3_guard",phase.guards[0],"P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=3");
  same("high.phase3_K6",X.project(phaseChoices[2],[2]),"(columnSum k K) matchedStop=6");
  same("high.phase3_M3",X.project(phaseChoices[2],[1]),"(columnSum m N) matchedStop=3+9*carry (columnSum m N) (matchedStop+1)");
  same("high.same_phase_carry_link",phaseFields[1],"carry (columnSum m N) (matchedStop+1)=backCarry (columnSum m N) N matchedStop");
  for(const s of["rw [hAtSeven] at hRowsSeven","simp only [Nat.reduceAdd] at hRowsSeven","rw [hAtSeven] at hMChoices hMLink","simp only [Nat.reduceAdd] at hMChoices hMLink","rw [hMLink] at hValue"])has("high.normalized_phase."+s,proofs.high,s);
  const forwardName="high_seventeen_zero_following_profiles",forwardSig=H.signature(F.forwardSource,forwardName);
  const forwardArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","hMKBelow","hKJ","hJC","hCB","hBF","⟨hKLow8,hJLow8,hCLow8,hBLow8⟩","⟨hKBack8,hJBack8⟩","hMatched","hExit","hSeventeen"];
  applications.push({name:forwardName,map:application("high.forward28",proofs.high,"HighSeventeenZeroFollowingProfiles."+forwardName,forwardSig,forwardArgs)});
  const fw=X.split(forwardSig.result,"∧"),fwBranches=seq(fw[1],"∨",3);
  same("forward28.F8",fw[0],"f 8=0");
  const fwNine=seq(fwBranches[0],"∧",13),fwTwelve=seq(fwBranches[1],"∧",12),fwThirteen=seq(fwBranches[2],"∧",12);
  const nExpected=["k 8=9","j 8=9","c 8=9","b 8=9","m 8=6 ∨ m 8=15","carry k 9=0","carry j 9=1","carry c 9=0","carry b 9=1","backCarry k (N+1) 9=1","backCarry j (N+1) 9=0","backCarry c (N+1) 9=1","backCarry b (N+1) 9=1"];
  fwNine.forEach((v,i)=>same("forward28.kept_nine."+i,v,nExpected[i]));
  same("forward28.twelve_M8",fwTwelve[4],"m 8=9 ∨ m 8=18");same("forward28.twelve_M9",fwTwelve[8],"m 9=0 ∨ m 9=9");
  has("forward28.twelve_nine_implies_M7three",fwTwelve[9],"m 7=3");
  same("forward28.thirteen_M7",fwThirteen[4],"m 7=3");same("forward28.thirteen_M8",fwThirteen[5],"m 8=9");same("forward28.thirteen_M9",fwThirteen[6],"m 9=18");
  eq("high.earlier24",argsAt(proofs.high,"ActualElevenOlderThirdGroupThreeSixExclusion."+eName,24),full24);
  for(const s of["(orbit 196 (t-8)) m0 m N0 N hm0 hm","(orbit 196 (t-11)) w0 w Q0 Q hWRecord0.1 hw","(hMColumns 1 (by omega)).trans hM11","(hMColumns 6 (by omega)).trans hOlder.1","have hM7Same := hMColumns 7 (by omega)","have hM8Same := hMColumns 8 (by omega)","have hM9Same := hMColumns 9 (by omega)"])has("high.canonical_alignment."+s,proofs.high,s);
  for(let i=0;i<6;i++)has("high.same_W_prefix."+i,proofs.high,"hWColumns "+i+" (by omega)");
  for(const s of["exact hNongrowing.2.2","exact hNongrowing.2.2.2.symm","exact hNongrowing.2.1","have hQR := hWRecord0.2.1","rw [hQ0N0,←hR0N0]","rw [hQ0N0,←hP0N0]","simpa only [hQ0N0,hR0N0] using hMap","simpa only [hQ0N0,hP0N0] using hMap"])has("high.width_and_clock."+s,proofs.high,s);
  for(const h of["fourth_quadruple","fourth_x_last"])eq("high.exact_old_table_helper."+h,H.block(F.highSource,h),H.block(F.earlierSource,h));
  const opName="older_matched_seventh_profiles",opSig=H.signature(F.olderProfileSource,opName);
  const commonOlder=["(columnSum x T)","(columnSum w0 Q0)","(columnSum v0 R0)","(columnSum s0 P0)","(columnSum m0 N0)","T","Q0","hxA","hw0A","hv0A","hs0A","(by omega)","hQT","hXGrow","hWRecord0.2.2.2.1","hVZeroQ","hSZeroQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSM"];
  applications.push({name:opName,map:application("high.older27",proofs.high,"GroupThreeOlderMatchedSeventh."+opName,opSig,[...commonOlder,"hGroupOld","hVPrefix","hSPrefix","hM5","hLast","hMSevenOld"])});
  const oSmallName="older_small_matched_eighth_restrictions",oSmallSig=H.signature(F.olderSmallSource,oSmallName);
  applications.push({name:oSmallName,map:application("high.small25",proofs.high,"OlderSmallMatchedEighth."+oSmallName,oSmallSig,[...commonOlder,"⟨hWLow8,hVLow8,hSLow8⟩","⟨hWBack8,hVBack8,hSBack8⟩","hX7","hXLow8"])});
  same("high.small25_result",oSmallSig.result,"m 8≠9 ∧ (m 8=18 → m 9=18)");
  const nbName="nongrowing_zero_low_one_back_output_bound",nbSig=H.signature(F.olderSmallSource,nbName);
  applications.push({name:nbName,map:application("high.bound10",proofs.high,"OlderSmallMatchedEighth."+nbName,nbSig,["(columnSum s0 P0)","(columnSum m0 N0)","Q0","8","hs0A","hSZeroQ","(hSM 8 (by omega))","(by omega)","hSLow8","hSBack8"])});
  same("high.bound10_result",nbSig.result,"m i≤17");
  for(const s of["have hProfiles :=","hProfiles.1 hM6Old","rcases hPorts with hSmall | hLarge","(hMColumns 8 (by omega)).trans hNineM","exact hRestriction.1 hNineOld","have hM9Old := hRestriction.2 hEighteenOld","have hM7Three := (hM8Nine hNineM).1","have hM9Bound := hOlder.2 hM7 hM8"])has("high.case_join."+s,proofs.high,s);
  ck("high.twelve_small_contradiction",[0,9].every(v=>v!==18),{M8_choices:[9,18],excluded_M8:9,forced_M9:18,forward_M9_choices:[0,9]});
  ck("high.twelve_large_contradiction",18>17&&3!==12,{M8_upper:17,M8_choices:[9,18],remaining_M8:9,forward_forces_M7:3,older_M7:12});
  ck("high.thirteen_contradiction",18>17,{same_M7:3,same_M8:9,parent_M9_upper:17,forward_M9:18});
  const parentPal=im(actual(H.signature(F.parentSource,names.parent).result).cf[7],1).result;
  same("high.retained_M6_bound",im(X.project(parentPal,[2]),1).result,"columnSum m N 6=3 ∧ (columnSum m N 7=3 → columnSum m N 8=9 → columnSum m N 9≤17)");

  // First independent coverage of the additive full31. Old29/28/30/29 and zero-ray14 are reused.
  const portsName="matched_seven_eight_following_ports",portsSig=H.signature(F.portsSource,portsName),portsProof=body(F.portsSource,portsName);
  const oldNames=[...F.portsOldSource.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),currentNames=[...F.portsSource.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
  eq("ports31.public_addition",currentNames,[...oldNames,portsName]);eq("ports31.original_public_arities",oldNames.map(n=>H.binders(H.signature(F.portsOldSource,n).header,n).length),[29,28,30,29]);
  eq("ports31.same_private_set",privateNames(F.portsSource),privateNames(F.portsOldSource));
  for(const n of [...privateNames(F.portsOldSource),...oldNames])eq("ports31.literal_old_declaration."+n,H.block(F.portsSource,n),H.block(F.portsOldSource,n));
  eq("ports31.imports",imports(F.portsSource),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GrowingMatchedNineZeroRay","P196.Direct196Nongrowth.GroupThreeCutEightFourFollowing"]);
  eq("ports31.lexical_scope",opens(F.portsSource),opens(F.portsOldSource));
  ck("ports31.old_audit_prefix_literal",F.portsAudit.startsWith(F.portsOldAudit.trimEnd()));
  const oldSmallName="matched_fifth_small_following_boundary",oldSmallSig=H.signature(F.portsOldSource,oldSmallName);
  const pb=H.binders(portsSig.header,portsName),ob=H.binders(oldSmallSig.header,oldSmallName);
  eq("ports31.arity",pb.length,31);for(let i=0;i<29;i++)eq("ports31.retained_argument."+i,pb[i],ob[i]);
  eq("ports31.new_later_room",pb[29],{name:"hLaterRoom",type:"i+2<N"});
  eq("ports31.new_actual_map",pb[30],{name:"hMKAll",type:"∀ r, r<N+1 → nextColumns m N r=k r"});
  const portParts=seq(portsSig.result,"∧",4);same("ports31.entire_old_result",portParts[0],oldSmallSig.result);
  same("ports31.nextJ_result",portParts[1],"f i≤8 → j (i+1)=9 ∧ carry k (i+2)=0 ∧ carry j (i+2)=1 ∧ backCarry k (N+1) (i+2)=1");
  const sevenArms=seq(im(portParts[2],1).result,"∨",2),eightFields=seq(im(portParts[3],1).result,"∧",8);
  same("ports31.seven_guard",im(portParts[2],1).guards[0],"f i=7");same("ports31.eight_guard",im(portParts[3],1).guards[0],"f i=8");
  const sevenLarge=seq(sevenArms[0],"∧",8),sevenSmall=seq(sevenArms[1],"∧",7);
  const expectedLarge=["c (i+1)=9","b (i+1)=9","f (i+1)=18","carry c (i+2)=0","carry b (i+2)=0","backCarry j (N+1) (i+2)=0","backCarry c (N+1) (i+2)=1","backCarry b (N+1) (i+2)=0"];
  const expectedSmall=["c (i+1)=10","b (i+1)=backCarry c (N+1) (i+2)","f (i+1)=2*backCarry c (N+1) (i+2)+backCarry b (N+1) (i+2)","f (i+1)≤3","carry c (i+2)=1","carry b (i+2)=0","backCarry j (N+1) (i+2)=1"];
  const expectedEight=["c (i+1)=9","b (i+1)=9","f (i+1)=9","carry c (i+2)=0","carry b (i+2)=0","backCarry j (N+1) (i+2)=0","backCarry c (N+1) (i+2)=1","backCarry b (N+1) (i+2)=1"];
  for(const[tag,fields,expected]of[["seven_large",sevenLarge,expectedLarge],["seven_small",sevenSmall,expectedSmall],["eight",eightFields,expectedEight]])fields.forEach((s,i)=>same("ports31."+tag+".component"+i,s,expected[i]));
  const exampleStarts=[...F.portsAudit.matchAll(/^example\b/gm)].map(m=>m.index),lastExample=F.portsAudit.slice(exampleStarts.at(-1)),portAuditSig=H.signature(lastExample,"",true);
  eq("ports31.audit_examples",exampleStarts.length,5);same("ports31.complete_audit_type",portAuditSig.type,portsSig.type);
  const pnames=pb.map(x=>x.name),fqPort="P196.Direct196Nongrowth.GroupThreeCutEightMatchedFollowing."+portsName;
  eq("ports31.audit_complete_application",argsAt(lastExample,fqPort,31),pnames);has("ports31.audit_axioms",lastExample,"#print axioms "+fqPort);
  applications.push({name:oldSmallName,map:application("ports31.old29_application",portsProof,oldSmallName,oldSmallSig,ob.map(x=>x.name))});
  eq("ports31.old_result_projection_small",seq(oldSmallSig.result,"∧",3)[1],seq(portParts[0],"∧",3)[1]);
  for(const s of["have hSucc : (i+1)+1=i+2 := by omega","have hSucc2 : (i+2)+1=i+3 := by omega","have hPrev2 : (i+2)-1=i+1 := by omega","rw [hPrev2] at gm","rw [hMKAll (i+2) (by omega)] at gm","have hMBound2 : m (i+2)≤18 := hm.2.2.1 (i+2) hLaterRoom"])has("ports31.index_or_room."+s,portsProof,s);
  for(const n of["lk1","lj1","kbounds1","jbounds1","ek1","ej1","kbounds2","cm2","cbounds1","bbounds1","lc1","lb1","ec1","eb1"])has("ports31.explicit_normalized_fact."+n,portsProof,"have "+n+" :");
  eq("ports31.normalized_following_equations",(portsProof.match(/simpa only \[hSucc\] using/g)||[]).length,12);
  eq("ports31.normalized_later_equations",(portsProof.match(/simpa only \[hSucc2\] using/g)||[]).length,2);
  const zeroName="growing_matched_nine_zero_ray_impossible",zeroSig=H.signature(F.zeroRaySource,zeroName);
  applications.push({name:zeroName,map:application("ports31.zero_ray14",portsProof,"GrowingMatchedNineZeroRay."+zeroName,zeroSig,["m","k","N","(i+2)","hm","hk","hLaterRoom","hMGrow","hMKAll","hMNine2","hKNine2","hMLow2","hMBack2","hz"])});
  same("ports31.zero_ray_conclusion",zeroSig.result,"False");
  for(const t of["have hKBack2 : backCarry k (N+1) (i+2)=1 := by","by_cases hz : backCarry k (N+1) (i+2)=0","have hKNine2 : k (i+2)=9 := by omega","have hMOutput2 : output m (i+2)=0 := by omega","have hMNine2 : m (i+2)=9 := by omega","refine ⟨hOld,hNextJ,?_,?_⟩","by_cases hCNine : c (i+1)=9","by_cases hJZero : backCarry j (N+1) (i+2)=0"])has("ports31.proof_case."+t,portsProof,t);
  ck("ports31.no_unsafe_bypass",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(portsProof));
  const arithmetic=portsIntervalCertificates();
  for(const a of arithmetic){
    ck("ports31.interval."+a.id+".trace_valid",replayIntervals(a.model,a.result),{steps:a.result.trace.length});
    eq("ports31.interval."+a.id+".contradiction",!!a.result.contradiction,a.expected_contradiction);
    for(const[k,v]of Object.entries(a.expected))eq("ports31.interval."+a.id+"."+k,a.result.bounds[k],v);
  }

  const redundantSeven=arithmetic.find(x=>x.id==="seven_Jback_one");
  ck("ports31.seven_coarse_second_arm_is_redundant",!!redundantSeven.result.contradiction,{explanation:"The full reflected J equation adds a contradiction to the coarse C10 arm. The theorem's weaker disjunction remains valid; no realizability is asserted.",equation:"J_(i+1)+backJ_(i+2)<=10*backJ_(i+1)+9",values:"J_(i+1)=9,backJ_(i+1)=0 forcebackJ_(i+2)=0."});
  for(const t of["have hJBack1 : backCarry j (N+1) (i+1)=0 := by omega","have hJNine : j (i+1)=9 := by omega","j (i+1)+backCarry j (N+1) (i+2)≤10*backCarry j (N+1) (i+1)+9"])has("ports31.redundant_branch_source_evidence."+t,portsProof,t);
  contracts.push({module:"P196.Direct196Nongrowth.GroupThreeCutEightMatchedFollowing",endpoint:portsName,arity:31,complete_public_header:portsSig.header,complete_literal_audit:lastExample,complete_new_proof:portsProof,binders:pb,retained_publics:oldNames,coverage:"First independent review of only the additive full31; prior636 and zero-ray513 reused."});

  const eightImp=X.project(im(parsed.high.cf[7],1).result,[1,1,1,1,1,2,2,2,2]),eight=im(eightImp,1),eightParts=seq(eight.result,"∧",4),eightRow=seq(eightParts[0],"∧",11),ten=im(eightParts[3],1),tenParts=seq(ten.result,"∧",7);
  same("small.parent_exact_cut_guard",eight.guards[0],"matchedStop=8");
  same("small.parent_exact_ten_guard",ten.guards[0],"(columnSum f U) 8=10");
  const eightExpected=["(columnSum k K) 8=6","(columnSum j J) 8=13","(columnSum c C) 8=7","(columnSum b B) 8=15+backCarry (columnSum c C) (N+1) 9","(columnSum f U) 8=10+2*backCarry (columnSum c C) (N+1) 9+backCarry (columnSum b B) (N+1) 9","carry (columnSum k K) 9=0","carry (columnSum j J) 9=1","carry (columnSum c C) 9=0","carry (columnSum b B) 9=1","backCarry (columnSum k K) (N+1) 9=0","backCarry (columnSum j J) (N+1) 9=1"];
  eightRow.forEach((s,i)=>same("small.parent_eighth_field."+i,s,eightExpected[i]));
  same("small.parent_K9five",tenParts[0],"(columnSum k K) 9=5");
  same("small.parent_matched_M9",tenParts[2],"(columnSum m N) 9=5+9*backCarry (columnSum m N) N 9");
  has("small.exact_parent_projection",proofs.small,"have hEight := hExisting.1.1.1.1.1.2.2.2.2 hAtEight");
  has("small.exact_ten_projection",proofs.small,"have hTen := hEight.2.2.2 hF8Ten");
  for(const t of["have hCBack9 : backCarry (columnSum c C) (N+1) 9=0 := by omega","have hBBack9 : backCarry (columnSum b B) (N+1) 9=0 := by omega","⟨hLK9,hLJ9,hLC9,hLB9⟩","⟨hBK9,hBJ9,hCBack9,hBBack9⟩"])has("small.actual_carries."+t,proofs.small,t);
  const portCallArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","9","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","(hMK 10 (by omega))","hKJ","hJC","hCB","(hBF 9 (by omega))","hLow9","hBack9","hKFive","hMatched","(hBF 10 (by omega))","(by omega)","hMK"];
  applications.push({name:portsName,map:application("small.ports31_application",proofs.small,"GroupThreeCutEightMatchedFollowing."+portsName,portsSig,portCallArgs)});
  const futureName="actual_eighth_ten_small_ninth_following_restrictions",futureSig=H.signature(F.sevenSource,futureName);
  applications.push({name:futureName,map:application("small.canonical7_application",proofs.small,"GroupThreeCutEightActualSmallNinthObstruction."+futureName,futureSig,["t","U","f","(by omega)","hf","(by omega)","hPrefixEight"])});
  for(let i=0;i<6;i++)has("small.original_prefix_index."+i,proofs.small,"congrArg (fun xs : List Nat => xs["+i+"]!) hPrefixSix");
  has("small.same_nine_interval6",proofs.small,"hNine 6 (by omega) (by omega)");has("small.same_nine_interval7",proofs.small,"hNine 7 (by omega) (by omega)");
  has("small.complete_first8",proofs.small,"[18,16,13,5,17,6,9,9]");
  same("small.port8_result_projection",X.project(im(portParts[3],1).result,[2,2,1]),"f (i+1)=9");
  same("small.port7_large_projection",X.project(sevenArms[0],[2,2,1]),"f (i+1)=18");
  same("small.port7_small_projection",X.project(sevenArms[1],[2,2,2,1]),"f (i+1)≤3");
  for(const t of["(hPorts.2.2.2 hF9Eight).2.2.1","exact (hFuture.1.2 hPal hF8Ten hF9Eight) hF10Nine","rcases hPorts.2.2.1 hF9Seven with hLarge | hSmall","exact Or.inr hF10Eighteen","exact Or.inl (hFuture.2 hPal hF8Ten hF9Seven hF10Bound)"])has("small.final_composition."+t,proofs.small,t);
  const futureParts=X.split(futureSig.result,"∧");
  same("small.canonical7_seven_clause",futureParts[1],"Palindrome (orbit 196 (t+7)) → columnSum f W 8=10 → columnSum f W 9=7 → columnSum f W 10≤3 → columnSum f W 10=0");
  const inheritedFuture=X.split(futureParts[0],"∧");
  has("small.canonical7_noeight_clause",inheritedFuture[1],"columnSum f W 10≠9");
  ck("small.no_finite_corridor_in_new_proof",!/\b(?:nine_corridor|finite_corridor|corridor_first_exit)\b/.test(proofs.small));
  for(const[s,label]of[[proofs.high,"high"],[proofs.small,"small"]])eq(label+".no_actual_witness_reselection",(s.match(/Classical\.choose|choose_spec/g)||[]).length,0);

  findings.push(
    {id:"scope",text:"Two original24 wrappers and the previously author-only additive full31 receive new independent source/API/semantic coverage. Native, kernel elaboration, provider originals and ref operations were not performed."},
    {id:"reused_exact",text:"The complete prior607 actual parent,311 canonical F9=7 pair,279 no-eight pair, Root320 suppliers, older531 profiles,636 matched-parent delta and513 zero ray are bound byte-exact and are not replayed."},
    {id:"coverage_gap_closed",text:"The full31 addition was not covered by513 or663. This report checks only its added statement/proof/audit and applications; those earlier report scopes remain unchanged."},
    {id:"full24_domain",text:"Every original24 binder, both outer/inner guard sets, all eight existential witnesses and the same matchedStop remain. Exact inverse reconstruction recovers each preceding public header and complete expanded audit."},
    {id:"actual_edges",text:"Five literal canonical adjacent-edge constructions retain the same M/K/J/C/B/F functions. Width equalities derive clocks10000; no carry equality is inferred solely from column equality."},
    {id:"time_room",text:"The same midpoint gives N>=14 for stop7 and N>=16 for stop8. Existing actual width/time bounds supply all truncated-time identities internally, without new caller hypotheses."},
    {id:"seventeen_row",text:"The retained eight-way first-exit table allows F7=17 only in its seventh row. Phase3 at the same stop7 supplies the matched M7 value and actual carry link."},
    {id:"seventeen_full28",text:"The exact reviewed full28 application retains the complete all-nine eighth row and all eight ninth carries; its K8=12 and K8=13 arms are treated separately."},
    {id:"earlier_alignment",text:"K8=12 uses the original earlier actual theorem only through its recorded witnesses. Canonical equality aligns M at t-8 and W at t-11; all other widths and maps are derived from those same retained records."},
    {id:"twelve_small",text:"The older M7=3 branch uses full25: M8=9 is forbidden, while M8=18 forces M9=18, contrary to the full28 alternatives0/9."},
    {id:"twelve_large",text:"The older M7=12 branch uses the reviewed full10 bound M8<=17. The remaining M8=9 forces the same current M7=3, contradicting canonical alignment."},
    {id:"thirteen_arm",text:"K8=13 gives same M7=3,M8=9,M9=18, contradicting the retained conditional M9<=17."},
    {id:"seventeen_retained",text:"The new high conclusion keeps F8=0, K/J/C/B8=9, both M8=6/15 alternatives, lower9=0101 and reflected9=1011. It adds no arbitrary-width exclusion."},
    {id:"ports31_parent",text:"All old matched declarations, private helpers and imported audits remain literal. The new31 adds only later room and the complete same M-to-K map; the actual wrapper derives both."},
    {id:"ports31_zero_ray",text:"Under F_i<=8, the reviewed parent gives K_i+1=4 and the M nine/zero-carry frame. A hypothetical reflected K carry0 at i+2 derives M_i+2=K_i+2=9, then the reviewed zero-ray14 gives False. Therefore J_i+1=9 with the stated carries."},
    {id:"ports31_correlations",text:"Independent integer interval traces verify the exact F7 alternatives: next C9/B9/F18, or C10/B=reflectedC and F=2*reflectedC+reflectedB<=3. F8 excludes the second C branch and yields next C/B/F all9. The full reflected-J constraint also excludes the coarse F7/C10 arm; the weaker stated disjunction remains preserved, with no realizability claim. No census or assignment search is used."},
    {id:"ports31_indices",text:"Both successor identities and the predecessor subtraction identity are explicit. Fourteen specialized low/reflected/column equations normalize i+2 and i+3 before arithmetic; the zero ray receives all14 exact arguments."},
    {id:"cut8_parent_projection",text:"The exact nested parent projection supplies cut8,F8=10,K9=5 and the same matched M9. The retained F8 equation gives reflected C/B9=0; lower9=0101 and reflected9=0100 are unchanged actual carries."},
    {id:"cut8_future",text:"The original first-six prefix plus the same F-nine interval at6 and7 supplies the canonical7 endpoint. The new31 F9=8 arm forces F10=9 and is excluded by the reviewed no-eight consequence."},
    {id:"cut8_seven",text:"The new31 F9=7 arms preserve F10=18 or F10<=3. The reviewed canonical311 consequence turns the latter into F10=0. The final output keeps both0 and18, without a finite-corridor assumption."},
    {id:"audits_visibility",text:"Both actual imported audits state complete universal24 types and apply all24 arguments. The additive generic audit states the complete31 type and applies all31 arguments. New public imports and required literal private helpers are present."},
    {id:"status",text:"All reviewed source/audit bytes are unchanged. This is reproducible source-only review, not native compilation, kernel checking, original evidence acceptance or actual branch reachability."}
  );
  return {schema:"p196-independent-seventeen-small-actual24-and-ports31-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:findings.length,new_actual_arities:[24,24],new_supplier_arity:31},source_identities:Object.fromEntries(Object.entries(PINNED_INPUTS).map(([k,v])=>[k,v])),public_contracts:contracts,exact_deltas:deltas,applications,projection_evidence:{earlier:projectionChecks,high_forward_retained:fwNine,high_forward_rejected:[fwTwelve,fwThirteen],same_eighth_record:eightImp},arithmetic,checks,findings,performed:{new_source_api_review:true,new_symbolic_integer_interval_checks:true,old_review_replay:0,author_builder:0,old_census_or_graph:0,native:0,host:0,provider_original:0,ref_mutation:0},reviewer_history:I.reviewer_history,limitations:I.qualifications};
}
