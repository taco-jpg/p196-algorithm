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

function reviewSixEightRefinement(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function argsAt(s,n,num){let at=s.indexOf(n);while(at>=0&&at>0&&/[A-Za-z0-9_\x27.]/.test(s[at-1]))at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function privates(s){return [...s.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function auditExamples(s){const positions=[...s.matchAll(/^example\b/gm)].map(x=>x.index);return positions.map((a,j)=>s.slice(a,j+1<positions.length?positions[j+1]:s.length).split(/\n#print axioms /)[0].trim());}
  function typecheck(id,src,name,expected,result){
    const sig=H.signature(src,name),bs=H.binders(sig.header,name);
    eq(id+".arity",bs.length,expected.length);eq(id+".names",bs.map(b=>b.name),expected.map(b=>b[0]));
    bs.forEach((b,i)=>same(id+".binder."+b.name,b.type,expected[i][1]));
    same(id+".return",sig.result,result);return{sig,binders:bs};
  }
  function application(id,src,name,signature,expected){
    const got=argsAt(src,name,expected.length),decl=signature.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(signature.header,decl);
    eq(id+".arity",bs.length,expected.length);got.forEach((v,i)=>same(id+".arg."+(i+1),v,expected[i]));
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type:signature.result};
  }

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}



  function exprTree(raw){
    const t=raw.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];if(t.join("")!==raw)throw Error("Expression token "+raw);let at=0;
    const num=x=>typeof x==="string"&&/^\d+$/.test(x);
    function reduce(op,a,b){if(num(a)&&num(b))return String(op==="+"?BigInt(a)+BigInt(b):BigInt(a)*BigInt(b));if(op==="+"){if(a==="0")return b;if(b==="0")return a;}if(op==="*"){if(a==="0"||b==="0")return"0";if(a==="1")return b;if(b==="1")return a;}return[op,a,b];}
    function atom(){const x=t[at++];if(x==="("){const y=sum();if(t[at++]!==")")throw Error("Expression close");return y;}if(!x||!/^[A-Za-z_0-9]/.test(x))throw Error("Expression atom");return x;}
    function prod(){let a=atom();while(t[at]==="*"){at++;a=reduce("*",a,atom());}return a;}
    function sum(){let a=prod();while(t[at]==="+"){at++;a=reduce("+",a,prod());}return a;}
    const r=sum();if(at!==t.length)throw Error("Expression tail");return r;
  }
  function propTree(raw){raw=X.strip(raw);for(const op of["∨","∧"]){let p;try{p=X.split(raw,op);}catch(e){if(!String(e).includes("Missing top-level"))throw e;}if(p)return[op,propTree(p[0]),propTree(p[1])];}let dep=0;for(let i=0;i<raw.length;i++){const ch=raw[i];if(ch==="(")dep++;else if(ch===")")dep--;else if(dep===0&&["=","≤","<"].includes(ch))return[ch,exprTree(raw.slice(0,i)),exprTree(raw.slice(i+1))];}throw Error("Proposition "+raw);}
  function sameProp(id,a,b){eq(id,propTree(scalarize(a)),propTree(scalarize(b)));}

  const apps=[],projections=[],simpaChecks=[],mathChecks=[];
  for(const[k,v]of Object.entries(I.files)){for(const p of["git_blob","bytes","sha256"])eq("input."+k+"."+p,U.pin(v.raw)[p],v.pin[p]);F[k]=v.raw;}
  const s=F.source,a=F.audit,old=F.nextPortsSource,md=JSON.parse(F.metadata),bd=JSON.parse(F.buildInput),author=JSON.parse(F.authorReproduction);
  const mod="P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement",names=["six_seven_eight_profiles","six_seven_eight_older_profiles"];
  eq("selection.source",U.pin(s).git_blob,"e430b93e083389c918a5f74db4ee05bd429a6852");eq("selection.audit",U.pin(a).git_blob,"33b5bb5bcf66b5f9834d7afc79446a9c81de00a6");
  eq("selection.nextPorts",U.pin(old).git_blob,"d0d83543189ecef7d3ec3ef15c90d3fffcbea4ed");
  eq("selection.foundation",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  eq("source.publics",publics(s),names);eq("source.imports",imports(s),["P196.Direct196Nongrowth.OneFiveTwoNextPorts"]);
  eq("dependency.foundation_import",imports(old),["P196.Foundations.LychrelDigitSums"]);
  eq("source.private_inventory",privates(s),["back_bit","nongrowing_balance","column_constraints","growing_balance","growth_identity","narrow_six_seven_eight_profiles","narrow_older_eighteen","narrow_eighteen_output_lower","narrow_next_two_zero_back"]);
  ck("source.no_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
  eq("source.namespace_count",(s.match(/^namespace /gm)||[]).length,1);has("source.namespace",s,"namespace "+mod+"\n");
  const donors={back_bit:old,nongrowing_balance:old,column_constraints:old,growing_balance:F.growingDonor,growth_identity:F.identityDonor};
  for(const[n,d]of Object.entries(donors))eq("literal.local_helper."+n,H.block(s,n),H.block(d,n));
  const peer=JSON.parse(F.nextPortsIndependentReproduction);
  eq("reuse.nextPorts.pin",U.pin(F.nextPortsIndependentReproduction).git_blob,I.reuse.nextPorts.reproduction);
  eq("reuse.nextPorts.source",peer.selected.source,U.pin(old));eq("reuse.nextPorts.audit",peer.selected.audit,U.pin(F.nextPortsAudit));
  eq("reuse.nextPorts.checks",peer.expected.checks,1395);eq("reuse.nextPorts.findings",peer.expected.findings,18);eq("reuse.nextPorts.execution",I.reuse.nextPorts.execution,"NOT_REPLAYED");
  const growPeer=JSON.parse(F.growingRepairReproduction);
  eq("reuse.growing.pin",U.pin(F.growingRepairReproduction).git_blob,I.reuse.growingHelper.reproduction);
  eq("reuse.growing.source",(growPeer.selected||growPeer).source,U.pin(F.growingDonor));
  eq("reuse.growing.execution",I.reuse.growingHelper.execution,"NOT_REPLAYED");
  for(let i=0;i<3;i++){const raw=[old,F.growingDonor,F.identityDonor][i];eq("builder.dependency_raw."+i,bd.dependencies[i].raw,raw);eq("builder.dependency_pin."+i,bd.dependencies[i].pin,U.pin(raw));}
  const kv=["k","j","c","b","f","kn","jn","cn","bn","kb","jb","cb","bb"];
  const cols=[
    ["_hK","k≤9 ∧ kb≤1 ∧ 10*kn≤k+1 ∧ k+1≤10*kn+9 ∧ k+kb≤9"],
    ["_hJ","j≤18 ∧ jb≤1 ∧ 10*jn≤j ∧ j≤10*jn+9 ∧ 10≤j+jb ∧ j+jb≤19"],
    ["_hC","c≤18 ∧ cb≤1 ∧ 10*cn≤c ∧ c≤10*cn+9 ∧ 10≤c+cb ∧ c+cb≤19"],
    ["_hB","b≤18 ∧ bb≤1 ∧ 10*bn≤b ∧ b≤10*bn+9 ∧ 10≤b+bb ∧ b+bb≤19"]
  ];
  const maps=[["_hKMap","j+10*kn=2*k+1+kb"],["_hJMap","c+10*(jn+1)=2*j+jb"],["_hCMap","b+10*(cn+1)=2*c+cb"],["_hBMap","f+10*(bn+1)=2*b+bb"]];
  const oldProfiles="(k=4 ∧ j=9 ∧ c=9 ∧ b=9 ∧ f=9) ∨ (k=6 ∧ j=14 ∧ c=9 ∧ b=9 ∧ f=9) ∨ (k=8 ∧ (j=17 ∨ j=18) ∧ 14≤c ∧ c≤17 ∧ 9≤b ∧ b≤15) ∨ (k=9 ∧ j=9 ∧ c=9 ∧ b=9 ∧ f=9)";
  const rows=[
    "f=6 ∧ j=18 ∧ c=16 ∧ b=13 ∧ bn=1 ∧ kb=1 ∧ jb=0 ∧ cb=1 ∧ bb=0",
    "f=7 ∧ j=18 ∧ c=16 ∧ b=13 ∧ bn=1 ∧ kb=1 ∧ jb=0 ∧ cb=1 ∧ bb=1",
    "f=8 ∧ j=17 ∧ c=14 ∧ b=9 ∧ bn=0 ∧ kb=0 ∧ jb=0 ∧ cb=1 ∧ bb=0",
    "f=8 ∧ j=18 ∧ c=17 ∧ b=14 ∧ bn=1 ∧ kb=1 ∧ jb=1 ∧ cb=0 ∧ bb=0"
  ];
  const disj=rs=>rs.map(r=>"("+r+")").join(" ∨ ");
  const scalarCommon="k=8 ∧ kn=0 ∧ jn=1 ∧ cn=1",scalarResult=scalarCommon+" ∧ ("+disj(rows)+")";
  const specs={
   narrow_six_seven_eight_profiles:{v:kv,p:cols.concat(maps,[["_hProfiles",oldProfiles],["_hF","f=6 ∨ f=7 ∨ f=8"]]),r:scalarResult},
   narrow_older_eighteen:{v:["m","ml","mn","mb","mbn"],p:[["_hMN","mn≤1"],["_hMB","mb≤1"],["_hMBN","mbn≤1"],["_hPrevLow","10*ml≤9"],["_hPrevBack","10≤9+mb"],["_hBack","10*mb≤m+mbn"],["_hMap","8+10*(mn+1)=m+9+ml+mb"]],r:"m=18 ∧ ml=0 ∧ mn=1 ∧ mb=1"},
   narrow_eighteen_output_lower:{v:["k","out","mb"],p:[["_hMap","k+10=out+18+mb"]],r:"8≤k"},
   narrow_next_two_zero_back:{v:["k","j","kn","kb","jb"],p:[["_hKLower","8≤k"],["_hKBack","k+kb≤9"],["_hJBack","j+jb≤9"],["_hKLow","10*kn≤k"],["_hMap","j+10*kn=2*k+kb"]],r:"False"}
  };
  for(const[n,sp]of Object.entries(specs))typecheck("scalar."+n,H.block(s,n).replace(/^private /,""),n,sp.v.map(v=>[v,"Nat"]).concat(sp.p),sp.r);
  const natSub=L=>Object.fromEntries(kv.map(v=>[v,["k","j","c","b","f"].includes(v)?v+" i":v.endsWith("n")?"carry "+v[0]+" (i+1)":"backCarry "+v[0]+" "+L+" (i+1)"]));
  const firstSig=H.signature(s,names[0]),secondSig=H.signature(s,names[1]),priorSig=H.signature(old,"low_one_three_high_small_profiles");
  const firstBinders=H.binders(firstSig.header,names[0]),priorBinders=H.binders(priorSig.header,"low_one_three_high_small_profiles");
  eq("first.full24",firstBinders.length,24);eq("first.old23_exact",firstBinders.slice(0,-1),priorBinders);
  eq("first.only_new_hypothesis",firstBinders.at(-1),{name:"hF",type:"f i=6 ∨ f i=7 ∨ f i=8"});
  same("first.complete_output",firstSig.result,X.subst(scalarResult,natSub("L")));
  const exp32=[
   ...["m","k","j","c","b","f"].map(q=>[q,"Nat → Nat"]),["N","Nat"],["i","Nat"],
   ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],
   ["hi0","0<i"],["hRoom","i+1<N"],["hMG","carry m N=1"],
   ["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
   ["hMK","∀ r, r<N → nextColumns m N r=k r"],["hKJ","∀ r, r<N+1 → nextColumns k (N+1) r=j r"],
   ["hJC","nextColumns j (N+1) i=c i"],["hCB","nextColumns c (N+1) i=b i"],["hBF","nextColumns b (N+1) i=f i"],
   ["hKBound","k i≤9"],["hLow","carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=0"],
   ["hBack","backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1"],
   ["hMPrev","m (i-1)=9"],["hMLPrev","carry m (i-1)=0"],["hMBPrev","backCarry m N (i-1)=1"],["hF","f i=6 ∨ f i=7 ∨ f i=8"]
  ];
  const goodRows=disj([rows[0],rows[1],rows[3]]);
  const expected32="m i=18 ∧ carry m i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧ 8≤k (i+1) ∧ "+
   X.subst(scalarCommon+" ∧ kb=1 ∧ ("+goodRows+")",natSub("(N+1)"));
  const second=typecheck("second",s,names[1],exp32,expected32);
  for(let i=0;i<2;i++){
   const n=names[i],sg=H.signature(s,n),bs=H.binders(sg.header,n),meta=md.endpoints[i];
   eq("metadata."+n+".name",meta.name,n);eq("metadata."+n+".arity",meta.arity,bs.length);
   eq("metadata."+n+".arguments",meta.arguments,bs.map(x=>x.name));same("metadata."+n+".return",meta.return_type,sg.result);
   same("metadata."+n+".header",meta.header,sg.header);
   eq("builder."+n+".arity",bd.endpoints[i].arity,bs.length);
   eq("builder."+n+".complete_declaration",H.block(bd.endpoints[i].declaration,n),H.block(s,n));
  }
  eq("metadata.module",md.module,mod);eq("metadata.source",md.source,U.pin(s));eq("metadata.audit",md.audit,U.pin(a));
  eq("audit.import",imports(a),[mod]);const exs=auditExamples(a);eq("audit.examples",exs.length,2);
  for(let i=0;i<2;i++){const n=names[i],sg=H.signature(s,n),bs=H.binders(sg.header,n),ex=exs[i],sx=H.signature(ex,"",true);
   same("audit."+n+".binders",sx.binders,sg.binders);same("audit."+n+".result",sx.result,sg.result);
   same("audit."+n+".fully_applied",ex.slice(sx.header.length),":= by exact "+mod+"."+n+" "+bs.map(x=>x.name).join(" "));
   apps.push(application("audit."+n,ex,mod+"."+n,sg,bs.map(x=>x.name)));has("audit."+n+".axioms",a,"#print axioms "+mod+"."+n);
  }
  const firstBody=body(s,names[0]),oldBody=body(old,"low_one_three_high_small_profiles");
  const prefix="\n  have hProfiles := OneFiveTwoNextPorts.low_one_three_high_small_profiles k j c b f L i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hKBound hLow hBack";
  eq("first.prior_call_count",firstBody.split(prefix).length-1,1);
  let inverse=firstBody.replace(prefix,"").replace("apply narrow_six_seven_eight_profiles","apply narrow_high_small_profiles");
  const tail="\n  · exact hProfiles.2\n  · exact hF";ck("first.new_tail",inverse.endsWith(tail));inverse=inverse.slice(0,-tail.length);
  eq("first.proof_inverse",inverse,oldBody);
  apps.push(application("first.prior23",firstBody,"OneFiveTwoNextPorts.low_one_three_high_small_profiles",priorSig,priorBinders.map(x=>x.name)));
  const scalarArgs=kv.map(v=>"("+natSub("L")[v]+")");
  eq("first.new_scalar13_nat_args",argsAt(firstBody,"narrow_six_seven_eight_profiles",13),scalarArgs);
  same("first.profile_projection",X.project(priorSig.result,[2]),X.subst(oldProfiles,natSub("L")));
  same("first.new_F_premise",firstBinders.at(-1).type,X.subst(specs.narrow_six_seven_eight_profiles.p.at(-1)[1],natSub("L")));
  const oldScalar=psig(old,"narrow_high_small_profiles"),newScalar=psig(s,"narrow_six_seven_eight_profiles");
  eq("first.scalar_old21_binders",H.binders(newScalar.header,"narrow_six_seven_eight_profiles").slice(0,21),H.binders(oldScalar.header,"narrow_high_small_profiles"));
  same("first.scalar_result_matches_public",X.subst(newScalar.result,natSub("L")),firstSig.result);
  ck("public_bodies.no_omega",names.every(n=>!/\bomega\b/.test(body(s,n))));

  const secondBody=body(s,names[1]),baseType=X.subst(firstSig.result,{L:"(N+1)"});
  const cc=psig(s,"column_constraints"),ng=psig(s,"nongrowing_balance"),gr=psig(s,"growing_balance"),gi=psig(s,"growth_identity");
  function cutAt(n){const p=secondBody.indexOf("have "+n+" ");if(p<0)throw Error("Missing local "+n);return secondBody.slice(p);}
  function localType(n){const x=cutAt(n),start=x.indexOf(":");if(start<0||x.slice(0,start).includes(":="))throw Error("Untyped local "+n);const end=x.indexOf(":=",start);if(end<0)throw Error("Missing local assignment "+n);return x.slice(start+1,end).trim();}
  const bArgs=["k","j","c","b","f","(N+1)","i","hk","hj","hc","hb","hiL","hKNG","hJNG","hCNG","hBNG","(hKJ i hiL)","hJC","hCB","hBF","hKBound","hLow","hBack","hF"];
  apps.push(application("second.first24",cutAt("hBase"),names[0],firstSig,bArgs));
  const helperCalls=[
    ["hMP","column_constraints",cc,["m","N","(i-1)","hm","(Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi)"]],
    ["hMC","column_constraints",cc,["m","N","i","hm","hi"]],
    ["hG","growing_balance",gr,["m","N","i","hm","hi0","hi","hMG"]],
    ["hGNext","growth_identity",gi,["m","N","(i+1)","hm","hMG","(Nat.zero_lt_succ i)","hRoom"]],
    ["hKNext","column_constraints",cc,["k","(N+1)","(i+1)","hk","hNextL"]],
    ["hJNext","column_constraints",cc,["j","(N+1)","(i+1)","hj","hNextL"]],
    ["hKMapNext","nongrowing_balance",ng,["k","(N+1)","(i+1)","hk","hNextL","hKNG"]]
  ];
  for(const[local,n,sg,ar]of helperCalls)apps.push(application("second.helper."+local,cutAt(local),n,sg,ar));
  const narrowCalls=[
    ["hMS","narrow_older_eighteen",["(m i)","(carry m i)","(carry m (i+1))","(backCarry m N i)","(backCarry m N (i+1))","hMC.2.2.1","hMC.2.2.2.1","hMC.2.2.2.2.1","hPrevLow","hPrevBack","hMC.2.2.2.2.2.2.2.1","hGN"]],
    ["hLower","narrow_eighteen_output_lower",["(k (i+1))","(output m (i+1))","(backCarry m N (i+1))","hGNextN"]],
    ["hNoBad","narrow_next_two_zero_back",["(k (i+1))","(j (i+1))","(carry k (i+1+1))","(backCarry k (N+1) (i+1+1))","(backCarry j (N+1) (i+1+1))","hLower","hKB","hJB","hKL","hKN"]]
  ];
  for(const[local,n,ar]of narrowCalls)apps.push(application("second.narrow."+n,cutAt(local),n,psig(s,n),ar));
  const room=[
   "have hi : i<N := Nat.lt_trans (Nat.lt_succ_self i) hRoom",
   "have hiL : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)",
   "have hNextL : i+1<N+1 := Nat.lt_trans hRoom (Nat.lt_succ_self N)",
   "have hPrevSucc : i-1+1=i := Nat.sub_add_cancel hi0"
  ];
  room.forEach((line,i)=>has("second.room."+i,secondBody,line));
  has("second.predecessor_normalization",secondBody,"rw [hPrevSucc] at hMP");
  for(const text of["rw [hMK i hi] at hG","rw [hMK (i+1) hRoom] at hGNext","rw [hKJ (i+1) hNextL] at hKMapNext"])has("second.actual_map."+text,secondBody,text);
  has("foundation.backCarry_definition",F.foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  has("second.growth_change",secondBody,"change k (i+1)+10*backCarry m N i=\n    output m (i+1)+m i+backCarry m N (i+1) at hGNext");
  const literals={
   hPrevLow:"10*carry m i≤9",
   hPrevBack:"10≤9+backCarry m N i",
   hGN:"8+10*(carry m (i+1)+1)=m i+9+carry m i+backCarry m N i",
   hGNextN:"k (i+1)+10=output m (i+1)+18+backCarry m N (i+1)",
   hKB:"k (i+1)+backCarry k (N+1) (i+1+1)≤9",
   hJB:"j (i+1)+backCarry j (N+1) (i+1+1)≤9",
   hKL:"10*carry k (i+1+1)≤k (i+1)",
   hKN:"j (i+1)+10*carry k (i+1+1)=2*k (i+1)+backCarry k (N+1) (i+1+1)",
   hRows:X.subst(goodRows,natSub("(N+1)")),
   hKBack:"backCarry k (N+1) (i+1)=1"
  };
  for(const[n,t]of Object.entries(literals))same("second.typed_fact."+n,localType(n),t);
  const badType=X.subst(rows[2],natSub("(N+1)"));
  same("second.bad_guard",localType("hNoBad"),"¬ ("+badType+")");
  function scalarize(raw){
   let z=norm(raw);
   z=z.replace(/\(\(i-1\)\+1\)/g,"i").replace(/\(i-1\+1\)/g,"i")
      .replace(/\(\(i\+1\)-1\)/g,"i").replace(/\(\(i\+1\)\+1\)/g,"(i+2)").replace(/\(i\+1\+1\)/g,"(i+2)");
   const substitutions=[
    ["nextColumnsmN(i+1)","knext"],["nextColumnsmNi","k"],
    ["nextColumnsk(N+1)(i+1)","jnext"],
    ["carrym(N-i)","mb"],["carrym(N-(i+1))","mbn"],
    ["backCarrymN(i-1)","mbp"],["backCarrymN(i+1)","mbn"],["backCarrymNi","mb"],
    ["outputm(i+1)","moutn"],["carrym(i-1)","mlp"],["carrym(i+1)","mn"],["carrymi","ml"],
    ["m(i-1)","mp"],["mi","m"]
   ];
   for(const q of["k","j","c","b"]){
    substitutions.push(["backCarry"+q+"(N+1)(i+2)",q+"bb"],["backCarry"+q+"(N+1)(i+1)",q+"b"],["backCarry"+q+"(N+1)i",q+"bi"],
     ["carry"+q+"(i+2)",q+"nn"],["carry"+q+"(i+1)",q+"n"],["carry"+q+"i",q+"l"],
     [q+"(i+1)",q+"next"],[q+"i",q]);
   }
   substitutions.push(["fi","f"]);
   substitutions.sort((x,y)=>y[0].length-x[0].length);
   for(const[a,b]of substitutions)z=z.split(a).join(b);
   return z;
  }
  const env={
   hMP:X.subst(cc.result,{q:"m",L:"N",i:"(i-1)"}),
   hMC:X.subst(cc.result,{q:"m",L:"N"}),
   hBase:baseType,
   hMS:X.subst(specs.narrow_older_eighteen.r,{m:"m i",ml:"carry m i",mn:"carry m (i+1)",mb:"backCarry m N i"}),
   hKNext:X.subst(cc.result,{q:"k",L:"(N+1)",i:"(i+1)"}),
   hJNext:X.subst(cc.result,{q:"j",L:"(N+1)",i:"(i+1)"}),
   hBad:badType,
   hG:X.subst(gr.result,{q:"m",L:"N"}),
   hGNext:"k (i+1)+10*backCarry m N i=output m (i+1)+m i+backCarry m N (i+1)",
   hKMapNext:X.subst(ng.result,{q:"k",L:"(N+1)",i:"(i+1)"})
  };
  function project(id,from,path,expected){
   const actual=X.project(env[from],path);sameProp(id,actual,expected);
   projections.push({id,from,path,actual_type:actual,expected_type:expected});return actual;
  }
  project("second.ms_next_low_bound","hMC",[2,2,1],"carry m (i+1)≤1");
  project("second.ms_current_back_bound","hMC",[2,2,2,1],"backCarry m N i≤1");
  project("second.ms_next_back_bound","hMC",[2,2,2,2,1],"backCarry m N (i+1)≤1");
  project("second.ms_backward_floor","hMC",[2,2,2,2,2,2,2,1],"10*backCarry m N i≤m i+backCarry m N (i+1)");
  function simp(id,from,target,equalities){
    const sub={};for(const e of equalities){const p=X.split(scalarize(e),"=");ck(id+".rewrite_"+Object.keys(sub).length,/^[A-Za-z_][A-Za-z0-9_]*$/.test(p[0])&&/^\d+$/.test(p[1]),{e});sub[p[0]]=p[1];}
    const reduced=X.subst(scalarize(from),sub);eq(id+".normalized",propTree(reduced),propTree(scalarize(target)));
    simpaChecks.push({id,origin:from,equalities,reduced,target});
  }
  const mpLow=X.project(env.hMP,[2,2,2,2,2,1]),mpBack=X.project(env.hMP,[2,2,2,2,2,2,2,1]);
  simp("second.simpa_prev_low",mpLow,literals.hPrevLow,["m (i-1)=9","carry m (i-1)=0"]);
  simp("second.simpa_prev_back",mpBack,literals.hPrevBack,["m (i-1)=9","backCarry m N (i-1)=1"]);
  simp("second.simpa_growing",env.hG,literals.hGN,[X.project(env.hBase,[1]),"m (i-1)=9","backCarry m N (i-1)=1"]);
  simp("second.simpa_growth_next",env.hGNext,literals.hGNextN,[X.project(env.hMS,[1]),X.project(env.hMS,[2,2,2])]);
  simp("second.simpa_Kback",X.project(env.hKNext,[2,2,2,2,2,2,2,2]),literals.hKB,[X.project(env.hBad,[2,2,2,2,2,1])]);
  simp("second.simpa_Jback",X.project(env.hJNext,[2,2,2,2,2,2,2,2]),literals.hJB,[X.project(env.hBad,[2,2,2,2,2,2,1])]);
  simp("second.simpa_Klow",X.project(env.hKNext,[2,2,2,2,2,1]),literals.hKL,[X.project(env.hBase,[2,1])]);
  simp("second.simpa_Kmap",env.hKMapNext,literals.hKN,[X.project(env.hBase,[2,1]),X.project(env.hBad,[2,2,2,2,2,1])]);

  const expectedSimpa=[
   "simpa only [hMPrev,hMLPrev,Nat.add_zero] using hMP.2.2.2.2.2.1",
   "simpa only [hMPrev,hMBPrev,Nat.mul_one] using hMP.2.2.2.2.2.2.2.1",
   "simpa only [hBase.1,hMPrev,hMBPrev] using hG",
   "simpa only [hMS.1,hMS.2.2.2,Nat.mul_one] using hGNext",
   "simpa only [hBad.2.2.2.2.2.1,Nat.mul_zero,Nat.zero_add] using hKNext.2.2.2.2.2.2.2.2",
   "simpa only [hBad.2.2.2.2.2.2.1,Nat.mul_zero,Nat.zero_add] using hJNext.2.2.2.2.2.2.2.2",
   "simpa only [hBase.2.1,Nat.add_zero] using hKNext.2.2.2.2.2.1",
   "simpa only [hBase.2.1,hBad.2.2.2.2.2.1,Nat.add_zero] using hKMapNext"
  ];
  expectedSimpa.forEach((t,i)=>has("second.literal_simpa."+i,secondBody,t));
  for(const[n,sp]of Object.entries(specs)){
   const pp=psig(s,n);eq("scalar."+n+".argument_contract_count",H.binders(pp.header,n).length,sp.v.length+sp.p.length);
  }
  const olderNat={m:"m i",ml:"carry m i",mn:"carry m (i+1)",mb:"backCarry m N i",mbn:"backCarry m N (i+1)"};
  const olderActual=[
   X.project(env.hMC,[2,2,1]),X.project(env.hMC,[2,2,2,1]),X.project(env.hMC,[2,2,2,2,1]),
   literals.hPrevLow,literals.hPrevBack,X.project(env.hMC,[2,2,2,2,2,2,2,1]),literals.hGN
  ];
  specs.narrow_older_eighteen.p.forEach(([n,t],i)=>sameProp("second.older_actual_contract."+n,olderActual[i],X.subst(t,olderNat)));
  const nextNat={k:"k (i+1)",j:"j (i+1)",kn:"carry k (i+1+1)",kb:"backCarry k (N+1) (i+1+1)",jb:"backCarry j (N+1) (i+1+1)"};
  const nextActual=["8≤k (i+1)",literals.hKB,literals.hJB,literals.hKL,literals.hKN];
  specs.narrow_next_two_zero_back.p.forEach(([n,t],i)=>sameProp("second.next_actual_contract."+n,nextActual[i],X.subst(t,nextNat)));
  same("second.case_partition",X.project(env.hBase,[2,2,2,2]),X.subst(disj(rows),natSub("(N+1)")));
  const rowBody=span(secondBody,"  have hRows :","  have hKBack :");
  has("second.row_selection",rowBody,"rcases hBase.2.2.2.2 with hSix | hSeven | hEightBad | hEightGood\n    · exact Or.inl hSix\n    · exact Or.inr (Or.inl hSeven)\n    · exact False.elim (hNoBad hEightBad)\n    · exact Or.inr (Or.inr hEightGood)");
  [0,1,3].forEach((i,n)=>sameProp("second.retained_back."+n,X.project(X.subst(rows[i],natSub("(N+1)")),[2,2,2,2,2,1]),literals.hKBack));
  const finalFields=[
   X.project(env.hMS,[1]),X.project(env.hMS,[2,1]),X.project(env.hMS,[2,2,1]),X.project(env.hMS,[2,2,2]),
   "8≤k (i+1)",X.project(env.hBase,[1]),X.project(env.hBase,[2,1]),X.project(env.hBase,[2,2,1]),X.project(env.hBase,[2,2,2,1]),literals.hKBack,literals.hRows
  ];
  const retFields=seq(secondSig.result,11);finalFields.forEach((t,i)=>sameProp("second.final_field."+i,t,retFields[i]));
  has("second.exact_final_tuple",secondBody,"exact ⟨hMS.1,hMS.2.1,hMS.2.2.1,hMS.2.2.2,hLower,\n    hBase.1,hBase.2.1,hBase.2.2.1,hBase.2.2.2.1,hKBack,hRows⟩");
  ck("second.same_rows_no_new_witness",!/\b(obtain|choose|Classical\.choose|Exists)\b/.test(secondBody));
  eq("second.strict_room_preserved",second.binders.find(x=>x.name==="hRoom").type,"i+1<N");
  ck("second.growing_map_not_boundary_inclusive",norm(second.binders.find(x=>x.name==="hMK").type)==="∀r,r<N→nextColumnsmNr=kr");
  const giSpecial=X.subst(gi.result,{q:"m",i:"(i+1)"});
  sameProp("second.definitional_growth_change",giSpecial,env.hGNext);
function gcdInt(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r;}return a;}
  function floorDiv(a,b){if(b<=0n)throw Error("nonpositive divisor");return a>=0n?a/b:-((-a+b-1n)/b);}
  function addPoly(a,b){return a.map((v,i)=>v+b[i]);}
  function scalePoly(a,k){return a.map(v=>v*k);}
  function subPoly(a,b){return addPoly(a,scalePoly(b,-1n));}
  function constantPoly(vars,c){return [...vars.map(()=>0n),BigInt(c)];}
  function arith(raw,vars){
    const s=raw.replace(/\s+/g,""),tokens=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];
    if(tokens.join("")!==s)throw Error("Scalar arithmetic token "+raw);
    let at=0;
    function atom(){const t=tokens[at++];if(t==="("){const p=sum();if(tokens[at++]!==")")throw Error("arithmetic close");return p;}if(/^\d+$/.test(t||""))return constantPoly(vars,t);const j=vars.indexOf(t);if(j<0)throw Error("Unknown scalar variable "+t);const p=constantPoly(vars,0);p[j]=1n;return p;}
    function prod(){let p=atom();while(tokens[at]==="*"){at++;const q=atom(),pc=p.slice(0,-1).every(v=>v===0n),qc=q.slice(0,-1).every(v=>v===0n);if(!pc&&!qc)throw Error("Nonlinear scalar expression");p=pc?scalePoly(q,p[p.length-1]):scalePoly(p,q[q.length-1]);}return p;}
    function sum(){let p=prod();while(tokens[at]==="+"){at++;p=addPoly(p,prod());}return p;}
    const p=sum();if(at!==tokens.length)throw Error("Unused scalar tokens");return p;
  }
  function splitMaybe(s,op){try{return X.split(s,op);}catch(e){if(String(e).includes("Missing top-level"))return null;throw e;}}
  function formula(s,vars){
    s=X.strip(s);for(const op of["∨","∧"]){const p=splitMaybe(s,op);if(p)return{op,left:formula(p[0],vars),right:formula(p[1],vars)};}
    let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(depth===0&&["=","≤","<"].includes(s[i]))return{op:s[i],left:arith(s.slice(0,i),vars),right:arith(s.slice(i+1),vars),text:s};}
    throw Error("Unknown scalar proposition "+s);
  }
  function dnfJoin(a,b){const o=[];for(const x of a)for(const y of b)o.push([...x,...y]);return o;}
  function asDNF(p,truth){
    if(p.op==="∧"||p.op==="∨"){const and=truth?p.op==="∧":p.op==="∨";const a=asDNF(p.left,truth),b=asDNF(p.right,truth);return and?dnfJoin(a,b):[...a,...b];}
    const d=subPoly(p.right,p.left),one=constantPoly(p.left.slice(0,-1),-1);
    if(p.op==="=")return truth?[[d,scalePoly(d,-1n)]]:[[addPoly(d,one)],[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="≤")return truth?[[d]]:[[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="<")return truth?[[addPoly(d,one)]]:[[scalePoly(d,-1n)]];
    throw Error("Unknown relation");
  }
  function showPoly(p,vars){return{coefficients:Object.fromEntries(vars.map((v,i)=>[v,p[i].toString()]).filter(([,c])=>c!=="0")),constant:p[p.length-1].toString(),relation:">=0"};}
  function roundPoly(p){let g=0n;for(const c of p.slice(0,-1))g=gcdInt(g,c);return g>1n?[...p.slice(0,-1).map(c=>c/g),floorDiv(p[p.length-1],g)]:p;}
  function canonicalPolys(list){
    const m=new Map();
    for(const raw of list){
      const p=roundPoly(raw),allzero=p.slice(0,-1).every(c=>c===0n);
      if(allzero&&p[p.length-1]>=0n)continue;
      const key=p.slice(0,-1).join(","),old=m.get(key);
      if(!old||p[p.length-1]<old[old.length-1])m.set(key,p);
    }
    return [...m.entries()].sort((a,b)=>(a[0]<b[0]?-1:a[0]>b[0]?1:0)).map(x=>x[1]);
  }
  function proveInfeasible(raw,vars){
    let ps=canonicalPolys(raw),active=vars.map((_,i)=>i);const steps=[];
    for(;;){
      const contradiction=ps.find(p=>p.slice(0,-1).every(v=>v===0n)&&p[p.length-1]<0n);
      if(contradiction)return{proved:true,contradiction:showPoly(contradiction,vars),steps};
      if(active.length===0)return{proved:false,residual:ps.map(p=>showPoly(p,vars)),steps};
      const choices=active.map(i=>{
        const unary=ps.filter(p=>p.slice(0,-1).every((v,j)=>j===i||v===0n));
        const lows=unary.filter(p=>p[i]>0n).map(p=>-floorDiv(p[p.length-1],p[i]));
        const highs=unary.filter(p=>p[i]<0n).map(p=>floorDiv(p[p.length-1],-p[i]));
        const low=lows.length?lows.reduce((a,b)=>a>b?a:b):null,high=highs.length?highs.reduce((a,b)=>a<b?a:b):null;
        return{i,positive:ps.filter(p=>p[i]>0n).length,negative:ps.filter(p=>p[i]<0n).length,constant:low!==null&&high!==null&&low>=high};
      }).sort((a,b)=>Number(b.constant)-Number(a.constant)||a.i-b.i);
      const c=choices[0],pos=ps.filter(p=>p[c.i]>0n),neg=ps.filter(p=>p[c.i]<0n),zero=ps.filter(p=>p[c.i]===0n),next=zero.slice();
      for(const a of pos)for(const b of neg)next.push(addPoly(scalePoly(a,-b[c.i]),scalePoly(b,a[c.i])));
      const before=ps.length;ps=canonicalPolys(next);active=active.filter(i=>i!==c.i);
      steps.push({variable:vars[c.i],input_count:before,positive_count:pos.length,negative_count:neg.length,nonnegative_combinations:pos.length*neg.length,rounded_remaining:ps.map(p=>showPoly(p,vars))});
      if(ps.length>4000)throw Error("Independent elimination size limit");
    }
  }

  
  function abs(s){return norm(s);}
  function prove(id,positive,target,bits=[]){
    const es=[...positive,target].map(abs),vars=[...new Set(es.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    let clauses=[[]];for(const h of positive)clauses=dnfJoin(clauses,asDNF(formula(abs(h),vars),true));clauses=dnfJoin(clauses,asDNF(formula(abs(target),vars),false));
    const actualBits=bits.map(abs);for(const b of actualBits)ck("math."+id+".binary_bound_"+b,positive.some(h=>abs(h)===b+"≤1"),{variable:b});
    let cases=[{}];for(const b of actualBits)cases=cases.flatMap(c=>[{...c,[b]:0},{...c,[b]:1}]);
    const naturals=vars.map((_,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    for(const choice of cases)for(let ci=0;ci<clauses.length;ci++){
      const raw=[...naturals,...clauses[ci]].map(p=>{const r=p.slice();for(const[v,val]of Object.entries(choice)){const j=vars.indexOf(v);r[r.length-1]+=r[j]*BigInt(val);r[j]=0n;}return r;}),proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+runs.length,proof.proved,{binary_case:choice,counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({binary_case:choice,counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    mathChecks.push({id,positive,target,complete_binary_partition:actualBits,variables:vars,runs});return target;
  }


  const coarse=prove("coarse_profiles_force_K8",[oldProfiles,"f=6 ∨ f=7 ∨ f=8"],"k=8");
  const middle="(j=17 ∨ j=18) ∧ 14≤c ∧ c≤17 ∧ 9≤b ∧ b≤15";
  prove("K8_selects_coarse_middle",[oldProfiles,coarse],middle);
  prove("K8_next_low_zero",[cols[0][1],coarse],"kn=0");
  prove("J_middle_next_low_one",[cols[1][1],middle],"jn=1");
  prove("C_middle_next_low_one",[cols[2][1],middle],"cn=1");
  const refinedPremises=cols.map(x=>x[1]).concat(maps.map(x=>x[1]),[coarse,"kn=0","jn=1","cn=1"]);
  const exactLocalRows=[{f:6,row:rows[0]},{f:7,row:rows[1]},{f:8,row:rows[3]}],carryCells=[];
  for(let z=0;z<4;z++)same("scalar.complete_bit_bound."+z,X.project(cols[z][1],[2,1]),["kb","jb","cb","bb"][z]+"≤1");
  for(let mask=0;mask<16;mask++){
   const bits=Object.fromEntries(["kb","jb","cb","bb"].map((q,z)=>[q,(mask>>z)&1]));
   const j=17+bits.kb,c=2*j+bits.jb-20,b=2*c+bits.cb-20,bn=Math.floor(b/10),f=2*b+bits.bb-10*(bn+1);
   const valid=b+bits.bb>=10&&[6,7,8].includes(f),row=valid?exactLocalRows.find(x=>x.f===f).row:"0=1";
   const premises=refinedPremises.concat(Object.entries(bits).map(([k,v])=>k+"="+v),valid?[]:["f=6 ∨ f=7 ∨ f=8"]);
   prove("complete_carry_cell_"+mask,premises,row);
   carryCells.push({mask,actual_reflected_after_bits:bits,predicted_coefficients:{j,c,b,bn,f},compatible_with_F6_7_8:valid,proved_result:row});
  }
  eq("scalar.bit_partition_size",carryCells.length,16);
  eq("scalar.compatible_carry_cells",carryCells.filter(c=>c.compatible_with_F6_7_8).map(c=>c.predicted_coefficients.f).sort((x,y)=>x-y),[6,7,8]);
  prove("displayed_bad_eight_is_already_infeasible",[cols[3][1],rows[2]],"0=1");
  prove("older_incoming_carry_forces_eighteen",specs.narrow_older_eighteen.p.map(x=>x[1]),specs.narrow_older_eighteen.r);
  prove("eighteen_next_output_lower",specs.narrow_eighteen_output_lower.p.map(x=>x[1]),specs.narrow_eighteen_output_lower.r);
  prove("two_zero_reflected_next_contradiction",specs.narrow_next_two_zero_back.p.map(x=>x[1]),"0=1");
  prove("strict_room_all_needed_indices",["i+1<N"],"i<N ∧ i<N+1 ∧ i+1<N+1");
  const concrete=[
   {k:8,j:18,c:16,b:13,f:6,kn:0,jn:1,cn:1,bn:1,kb:1,jb:0,cb:1,bb:0},
   {k:8,j:18,c:16,b:13,f:7,kn:0,jn:1,cn:1,bn:1,kb:1,jb:0,cb:1,bb:1},
   {k:8,j:18,c:17,b:14,f:8,kn:0,jn:1,cn:1,bn:1,kb:1,jb:1,cb:0,bb:0}
  ];
  function ground(t){const tr=propTree(norm(t));function ev(x){if(typeof x==="string"){if(!/^\d+$/.test(x))throw Error("nonground "+x);return BigInt(x);}const[op,l,r]=x,a=ev(l),b=ev(r);if(op==="+")return a+b;if(op==="*")return a*b;if(op==="=")return a===b;if(op==="≤")return a<=b;if(op==="<")return a<b;if(op==="∧")return a&&b;if(op==="∨")return a||b;throw Error("ground op "+op);}return ev(tr);}
  for(let ri=0;ri<concrete.length;ri++){const bindings=Object.fromEntries(Object.entries(concrete[ri]).map(([k,v])=>[k,String(v)]));for(const[n,t]of specs.narrow_six_seven_eight_profiles.p)ck("scalar.local_row."+ri+"."+n,ground(X.subst(t,bindings)));}
  const donorDelta=JSON.parse(F.laterGrowingBitDelta);
  eq("donor_later_delta.source",donorDelta.selected.source.git_blob,"8c706a0dbf7fe45cd4f5cd988b368180f791a765");
  eq("donor_later_delta.status",donorDelta.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  ck("import.donor_module_not_imported",imports(s).every(x=>!x.includes("OneTwoNineTen")&&!x.includes("CutEightAdjacentGuards")));
  const explicitScope={actual196_application:false,extra_actual_premise:false,source_only:true,native_execution:false,host_execution:false,author_programs_executed:false,parent_suites_replayed:false,data_producers_replayed:false,finite_orbit_search:false};
  findings.push(
   {id:"scope",detail:"Only the two new generic endpoints, four new scalar proofs and their exact local applications were reviewed. No actual196 theorem or orbit realization is asserted."},
   {id:"full24",detail:"The first endpoint retains all 23 NextPorts binders exactly and appends only the displayed F6/7/8 hypothesis."},
   {id:"full32",detail:"The second endpoint retains the exact 32 declared inputs, including strict i+1<N, positive i, the same growing predecessor and all four nongrowing rows."},
   {id:"imports",detail:"The sole module import is exact current OneFiveTwoNextPorts. Five required private helpers are copied locally, so no private name is imported across a module boundary."},
   {id:"reused1395",detail:"The prior NextPorts 1395/18 review is bound by complete reproduction. The old scalar23/public proof is not replayed. Root now reports actual d0d835 compile failure at hKCases; that historical peer is not native credit and the dependency repair is separate."},
   {id:"proof_inverse",detail:"The first public body is inverse-exact to the old full23 body after removing one prior-profile call, changing the scalar callee and removing two appended premise applications."},
   {id:"scalar_contracts",detail:"All four new pure-Nat helper headers and results are checked against complete independent contracts; every declared carry is an actual variable."},
   {id:"three_feasible_local_rows",detail:"The full local constraints force precisely the displayed F6, F7 and good F8 assignments at this scalar stage. Each has a directly checked local assignment; this is not a finite-word realization."},
   {id:"redundant_fourth_alternative",detail:"The first endpoint's additional F8/J17/C14/B9/bb0 alternative violates its existing 10≤b+bb bound. Its inclusion is sound as a necessary disjunction, but it must not be described as a realizable fourth state."},
   {id:"predecessor_eighteen",detail:"The same predecessor's previous coefficient9, low0 and reflected1 yield incoming low0/reflected1 and current M18 with next low1."},
   {id:"output_lower",detail:"The growing map at i+1 is used strictly inside the existing N-width domain. Its exact output identity yields next K≥8 without an external digit, carry or width premise."},
   {id:"next_column_obstruction",detail:"The two zero reflected ports, next K≥8 and the same K→J nongrowing equation give the source's explicit contradiction. That argument remains valid even though the rejected local row is already inconsistent earlier."},
   {id:"indices",detail:"All current/previous/next indices and natural-subtraction normalization are tracked separately. The growth_identity change is definitional after (i+1)-1=i and the exact Foundation backCarry definition."},
   {id:"simpa",detail:"Eight public simpa applications are checked by exact conjunction projections and arithmetic expression normalization, preserving the stated association and numeral atoms."},
   {id:"tuple",detail:"Every final conjunct and the three retained alternatives are checked against the same source proof values; no witness is reselected."},
   {id:"audits",detail:"Both imported examples retain the complete theorem types and explicitly apply all 24 and 32 arguments. Namespace and axiom-print references are exact."},
   {id:"donor_history",detail:"The growing_balance helper is a literal local copy from d887 and unchanged by later 8c706 bit repair. The donor public22 native failures and repair review are separately bound, without importing or promoting that public theorem."},
   {id:"limits",detail:"This deterministic source and arithmetic review provides no Lean elaboration, kernel, performance, native admission or actual196 reachability claim."}
  );
  return{
   schema:"p196.independent.one-five-two-six-eight.report.v1",
   status:"PASS_SOURCE_ONLY_UNCOMPILED",
   selected:{source:U.pin(s),audit:U.pin(a),metadata:U.pin(F.metadata)},
   input:U.pin(JSON.stringify(I,null,2)+"\n"),
   check_count:checks.length,finding_count:findings.length,
   endpoints:names.map(n=>{const z=H.signature(s,n);return{name:n,arity:H.binders(z.header,n).length,complete_header:z.header,complete_return:z.result};}),
   audit_complete:a,
   checks,applications:apps,projection_checks:projections,simpa_checks:simpaChecks,
   arithmetic:{method:"Independent exact BigInt linear elimination over nonnegative integers, including gcd floor cuts. No author solver, census or producer was executed.",implication_count:mathChecks.length,counterexample_clause_count:mathChecks.reduce((n,x)=>n+x.runs.length,0),certificates:mathChecks,complete_carry_cells:carryCells,exact_local_rows:concrete},
   findings,reused:I.reuse,scope:explicitScope,qualification:I.qualification
  };
}
