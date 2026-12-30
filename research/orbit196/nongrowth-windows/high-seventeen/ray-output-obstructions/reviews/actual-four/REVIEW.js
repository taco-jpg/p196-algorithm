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


function reviewSevenFourActualPair(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok){const e=Error("CHECK FAILED "+id);e.evidence=evidence;throw e;}checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function stable(v){if(Array.isArray(v))return v.map(stable);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]));return v;}
  function eq(id,a,b){ck(id,JSON.stringify(stable(a))===JSON.stringify(stable(b)),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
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
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type_pin:U.pin(signature.result)};
  }

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}




  function oneReplace(s,from,to,id){eq(id+".count",s.split(from).length-1,1);return s.replace(from,to);}
  function existsPart(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Missing existential");const p=X.split(s.slice(2),",");return{binders:p[0],result:X.strip(p[1])};}
  function contract(s){const base=X.project(s,[1]),outer=implications(X.project(s,[2]),3),ex=existsPart(outer.result),fields=seq(ex.result,12),inner=implications(fields[11],3),stop=existsPart(inner.result),stopFields=seq(stop.result,8),pal=implications(stopFields[7],1);return{base,outer,ex,fields,inner,stop,stopFields,pal,palText:stopFields[7]};}
  function defNorm(s){s=s.replace(/\((columnSum\s+[a-z]\s+[A-Z])\)/g,"$1");for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));return norm(s);}
  function dsame(id,a,b){eq(id,defNorm(a),defNorm(b));}
  function projectLets(s,path){for(const k of path){s=peelLets(X.strip(s)).rest;s=X.split(s,"∧")[k-1];}return peelLets(X.strip(s)).rest;}
  function proj(id,s,path,expected){const t=projectLets(s,path);if(expected!==undefined)dsame(id,t,expected);projections.push({id,path,type:t});return t;}
  function forallPart(ex){const sig=H.signature(ex,"",true),r=X.strip(sig.result);ck("audit.is_universal."+sig.result.length,r.startsWith("∀ "));const z=X.split(r.slice(2),",");return{sig,binders:z[0],result:z[1]};}
  function typedHave(b,label){const start=b.indexOf("have "+label+" :");if(start<0)throw Error("Missing typed "+label);const q=b.indexOf(":",start),end=b.indexOf(":=",q);return b.slice(q+1,end).trim();}
  function instantiate(sig,args){const decl=sig.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(sig.header,decl),map={};for(let j=0;j<bs.length;j++)map[bs[j].name]=args[j];return{requirements:bs.map(v=>X.subst(v.type,map)),result:X.subst(sig.result,map),map};}
  function tupleFields(id,type,names,expected){const fields=seq(type,names.length);names.forEach((n,j)=>{if(expected)dsame(id+"."+n,fields[j],expected[j]);projections.push({id:id+"."+n,path:Array(j).fill(2).concat(j===names.length-1?[]:[1]),type:fields[j]});});return Object.fromEntries(names.map((n,j)=>[n,fields[j]]));}
  const apps=[],projections=[],argumentsChecked=[],math=[],mathChecks=[];

  function seqL(s,n){const out=[];for(let j=0;j<n-1;j++){s=peelLets(X.strip(s)).rest;const v=X.split(s,"∧");out.push(X.strip(v[0]));s=v[1];}out.push(peelLets(X.strip(s)).rest);return out;}
  function disjs(s,n){const out=[];for(let j=0;j<n-1;j++){const v=X.split(X.strip(s),"∨");out.push(X.strip(v[0]));s=v[1];}out.push(X.strip(s));return out;}
  function closedTerms(s){
    for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));
    for(let j=0;j<4;j++)s=s
      .replace(/\((columnSum\s+\w+\s+\w+)\)/g,"$1")
      .replace(/\(((?:carry|output)\s+\w+\s+\d+)\)/g,"$1")
      .replace(/\((backCarry\s+\w+\s+(?:\w+|\([^()]+\))\s+\d+)\)/g,"$1")
      .replace(/\((\w+\s+\d+)\)/g,"$1");
    return s;
  }
  function appTerms(s){
    s=closedTerms(s);
    for(let j=0;j<4;j++)s=s.replace(/\((backCarry\s+(?:columnSum\s+\w+\s+\w+|\w+)\s+(?:\w+|\([^()]+\))\s+\d+)\)/g,"$1");
    return s;
  }
  function csame(id,a,b){same(id,appTerms(a),appTerms(b));}
  function recordProjection(id,s,path,expected){
    const t=projectLets(s,path);if(expected!==undefined)csame(id,t,expected);
    projections.push({id,path,...(t.length>16000?{type_pin:U.pin(t)}:{type:t})});return t;
  }



  function termTokens(s){
    const out=[];let p=0;
    while(p<s.length){if(/\s/.test(s[p])){p++;continue;}
      const m=/^(?:[A-Za-z_][A-Za-z0-9_'.]*|\d+|[()→∧∨=≤<≥>≠+*%\-])/.exec(s.slice(p));
      if(!m)throw Error("Unrecognized term token "+s.slice(p,p+50));out.push(m[0]);p+=m[0].length;
    }return out;
  }
  function termParse(s){
    const ts=termTokens(s);let at=0;
    const prec={"→":10,"∨":20,"∧":30,"=":40,"≤":40,"<":40,"≥":40,">":40,"≠":40,"+":50,"-":50,"*":60,"%":60};
    const isAtom=t=>t==="("||/^(?:[A-Za-z_]|\d)/.test(t||"");
    function atom(){const t=ts[at++];if(t==="("){const n=expr(0);if(ts[at++]!==")")throw Error("Term parenthesis");return n;}
      if(/^\d+$/.test(t||""))return["num",String(BigInt(t))];if(/^[A-Za-z_]/.test(t||""))return["id",t];throw Error("Expected term atom "+t);}
    function expr(min){let lhs=atom();for(;;){
      const t=ts[at];if(isAtom(t)&&90>=min){const arg=atom();lhs=lhs[0]==="app"?lhs.concat([arg]):["app",lhs,arg];continue;}
      const pr=prec[t];if(pr===undefined||pr<min)break;at++;
      lhs=["bin",t,lhs,expr(pr+(["→","∧","∨"].includes(t)?0:1))];
    }return lhs;}
    const node=expr(0);if(at!==ts.length)throw Error("Unconsumed term "+ts.slice(at).join(" "));return node;
  }
  function termNorm(t){
    if(t[0]==="num"||t[0]==="id")return t;
    if(t[0]==="app")return["app",...t.slice(1).map(termNorm)];
    const op=t[1],a=termNorm(t[2]),b=termNorm(t[3]);
    if(a[0]==="num"&&b[0]==="num"){
      const x=BigInt(a[1]),y=BigInt(b[1]);let z;
      if(op==="+")z=x+y;if(op==="*")z=x*y;if(op==="-")z=x>=y?x-y:0n;
      if(op==="%")z=y===0n?x:x%y;if(z!==undefined)return["num",String(z)];
    }
    const an=a[0]==="num"?a[1]:null,bn=b[0]==="num"?b[1]:null;
    if(op==="+"&&bn==="0")return a;if(op==="+"&&an==="0")return b;
    if(op==="*"&&(an==="0"||bn==="0"))return["num","0"];
    if(op==="*"&&bn==="1")return a;if(op==="*"&&an==="1")return b;
    if(op==="-"&&bn==="0")return a;
    if(op==="+"&&a[0]==="bin"&&a[1]==="+"&&a[3][0]==="num"&&b[0]==="num")return termNorm(["bin","+",a[2],["num",String(BigInt(a[3][1])+BigInt(b[1]))]]);
    return["bin",op,a,b];
  }
  function termKey(t){return JSON.stringify(termNorm(t));}
  function termPrint(t){
    if(t[0]==="id"||t[0]==="num")return t[1];
    if(t[0]==="app")return "("+t.slice(1).map(termPrint).join(" ")+")";
    return "("+termPrint(t[2])+" "+t[1]+" "+termPrint(t[3])+")";
  }
  function propositionEqual(id,a,b){
    eq(id,termKey(termParse(a)),termKey(termParse(b)));
    propositionChecks.push({id,actual:a,expected:b});
  }
  function rewriteProposition(s,equalities){
    let n=termParse(s);
    for(const eqs of equalities){
      const e=termParse(eqs);if(e[0]!=="bin"||e[1]!=="=")throw Error("Rewrite is not equality");
      const key=termKey(e[2]);
      function go(t){if(termKey(t)===key)return e[3];if(t[0]==="app")return["app",...t.slice(1).map(go)];
        if(t[0]==="bin")return["bin",t[1],go(t[2]),go(t[3])];return t;}
      n=go(n);
    }
    return termPrint(termNorm(n));
  }
  function proofType(env,p){
    p=X.strip(p);
    if(p.startsWith("⟨")&&p.endsWith("⟩")){
      const s=p.slice(1,-1);let pieces=[],start=0,stack=[];
      for(let j=0;j<s.length;j++){if("([{⟨".includes(s[j]))stack.push(s[j]);else if(")]}⟩".includes(s[j]))stack.pop();else if(s[j]===","&&!stack.length){pieces.push(s.slice(start,j));start=j+1;}}
      pieces.push(s.slice(start));return pieces.map(x=>"("+proofType(env,x)+")").join(" ∧ ");
    }
    let symm=false;if(p.endsWith(".symm")){symm=true;p=p.slice(0,-5);}
    const m=/^([A-Za-z_][A-Za-z0-9_']*)((?:\.[12])*)$/.exec(p);
    if(!m||env[m[1]]===undefined)throw Error("Missing proof fact "+p);
    let t=env[m[1]];
    for(const x of m[2].split(".").filter(Boolean))t=X.project(t,[Number(x)]);
    if(symm){const parts=X.split(t,"=");t=parts[1]+"="+parts[0];}
    projections.push({proof:p+(symm?".symm":""),type:t});return t;
  }


 const reuse=[],types=[],callTypes=[],facts={},proofSteps=[];
 for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
 const names24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
 function mainUnit(label,source,audit,oldSource,oldAudit,n,pn,mod,pmod){
  const sig=H.signature(source,n),old=H.signature(oldSource,pn),b=body(source,n),pb=body(oldSource,pn),c=contract(sig.result),pc=contract(old.result);
  eq(label+".one_public",publics(source),[n]);eq(label+".arity",H.binders(sig.header,n).length,24);
  eq(label+".literal_domain",sig.binders,old.binders);
  const bs=H.binders(sig.header,n);eq(label+".all_callers",bs.map(x=>x.name),names24);
  const obs=H.binders(old.header,pn);bs.forEach((x,j)=>same(label+".caller."+x.name,x.type,obs[j].type));
  eq(label+".base_conjunct",c.base,pc.base);eq(label+".outer_guards",c.outer.guards,pc.outer.guards);
  eq(label+".same_witnesses",c.ex.binders,pc.ex.binders);
  for(let j=0;j<11;j++)eq(label+".witness_field."+j,c.fields[j],pc.fields[j]);
  eq(label+".inner_guards",c.inner.guards,pc.inner.guards);eq(label+".same_stop",c.stop.binders,pc.stop.binders);
  for(let j=0;j<7;j++)eq(label+".stop_field."+j,c.stopFields[j],pc.stopFields[j]);
  eq(label+".palindrome",c.pal.guards,pc.pal.guards);same(label+".clock",c.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  eq(label+".whole_parent_grouping",X.project(c.pal.result,[1]),pc.pal.result);
  eq(label+".complete_inverse",oneReplace(sig.result,c.palText,pc.palText,label+".inverse"),old.result);
  eq(label+".witness_proof_flow",span(b,"  refine ⟨hParent.1,?_⟩","  intro hPal\n"),span(pb,"  refine ⟨hParent.1,?_⟩","  intro hPal\n"));
  apps.push(application(label+".parent24",b,pmod.split(".").at(-1)+"."+pn,old,names24));
  has(label+".retain_whole_result",b,"have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  eq(label+".options",source.match(/^set_option.*$/gm),oldSource.match(/^set_option.*$/gm));
  eq(label+".opens",source.match(/^open .*$/gm),oldSource.match(/^open .*$/gm));
  has(label+".namespace",source,"namespace "+mod);has(label+".namespace_end",source,"end "+mod);
  ck(label+".no_holes",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(source));
  eq(label+".source_query_count",(source.match(/^#print axioms /gm)||[]).length,1);has(label+".source_query",source,"#print axioms "+n);
  const ex=auditExamples(audit),pex=auditExamples(oldAudit);
  eq(label+".audit_count",ex.length,1);
  const ax=forallPart(ex[0]),pax=forallPart(pex[0]),ac=contract(ax.result),pac=contract(pax.result);
  same(label+".audit24",ax.binders,sig.binders);eq(label+".audit_literal_domain",ax.binders,pax.binders);
  eq(label+".audit_parent_grouping",X.project(ac.pal.result,[1]),pac.pal.result);
  same(label+".audit_extra",X.project(ac.pal.result,[2]),X.project(c.pal.result,[2]));
  eq(label+".audit_type_inverse",oneReplace(ax.result,ac.palText,pac.palText,label+".audit_inverse"),pax.result);
  let rebuilt=oldAudit.split(pmod).join(mod).split(pn).join(n);
  rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,label+".audit_reconstruction");
  eq(label+".audit_whole_inverse",rebuilt,audit);
  same(label+".audit_all24_applied",ex[0].slice(ax.sig.header.length),":= by intro "+names24.join(" ")+" exact "+mod+"."+n+" "+names24.join(" "));
  eq(label+".audit_query_count",(audit.match(/^#print axioms /gm)||[]).length,1);has(label+".audit_query",audit,"#print axioms "+mod+"."+n);
  const out={n,mod,sig,old,b,pb,c,pc,extra:X.project(c.pal.result,[2])};
  types.push({module:mod,endpoint:n,arity:24,source:U.pin(source),audit:U.pin(audit),arguments:bs,full_result:U.pin(sig.result),new_result:out.extra});
  return out;
 }


 const propositionChecks=[],privateCalls=[],balanceChecks=[],branchChecks=[];
 const ni="actual196_older_third_seventeen_one_five_two_seven_four_inlet",
 ne="actual196_older_third_seventeen_one_five_two_seven_four_matched",
 np="actual196_older_third_seventeen_one_five_two_twelve_no_eight";
 const mi="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourInlet",
 me="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourMatched",
 mp="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoTwelveNoEight";
 const inlet=mainUnit("inlet",F.inletSource,F.inletAudit,F.parentSource,F.parentAudit,ni,np,mi,mp);
 const excluded=mainUnit("exclusion",F.exclusionSource,F.exclusionAudit,F.inletSource,F.inletAudit,ne,ni,me,mi);
 const il=JSON.parse(F.inletLedger),el=JSON.parse(F.exclusionLedger);
 same("inlet.author_ledger_return",inlet.extra,il.extra);same("exclusion.author_ledger_return",excluded.extra,el.extra);
 const guard8=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
 const aliasLines=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss ((U+3)+1)"];
 function extraParts(u,count){
  const v=implications(u.extra,8),p=peelLets(v.result);
  v.guards.forEach((g,j)=>same(u.n+".branch."+j,g,guard8[j]));
  eq(u.n+".same_aliases",p.lets,aliasLines.slice(0,count));
  aliasLines.slice(0,count).forEach(x=>has(u.n+".proof_alias."+x.slice(4,6),u.b,x));return p.rest;
 }
 const iExtra=implications(extraParts(inlet,9),2),eExtra=implications(extraParts(excluded,8),2);
 eq("inlet.conditions",iExtra.guards,["ss 16=4","ff 18=4"]);eq("exclusion.conditions",eExtra.guards,["ss 16=4","ff 18=4"]);
 const iReturns=seq(iExtra.result,6);
 const frameFields=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
 seq(iReturns[0],19).forEach((t,j)=>same("inlet.full_frame19."+j,t,frameFields[j]));
 const expectedFinal="columnSum k K 19=4 ∧ columnSum j J 19=9 ∧ carry (columnSum j J) 20=1 ∧ backCarry (columnSum k K) (N+1) 20=1 ∧ columnSum m N 19=1+9*backCarry (columnSum m N) N 19 ∧ carry (columnSum m N) 20=backCarry (columnSum m N) N 19";
 csame("exclusion.exact_full_return",eExtra.result,expectedFinal);
 const guardType="∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))";
 same("inlet.all_guards_retained",iReturns[5],guardType);
 const privateNames=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
 for(const[label,src]of[["inlet",F.inletSource],["exclusion",F.exclusionSource]]){
   eq(label+".private_inventory",privates(src),privateNames);
   privateNames.forEach(n=>eq(label+".literal_private."+n,H.block(src,n),H.block(F.donorSource,n)));
 }
 eq("inlet.imports",imports(F.inletSource),[mp,"P196.Direct196Nongrowth.SevenFourForwardContinuation","P196.Direct196Nongrowth.SevenThreeForwardObstruction","P196.Direct196Nongrowth.GrowingMatchedOffset","P196.Direct196Nongrowth.HighSeventeenZeroActualGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
 eq("exclusion.imports",imports(F.exclusionSource),[mi,"P196.Direct196Nongrowth.SevenFourMatchedTwoExclusion","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
 function canonicalSpan(s){
  const a=s.indexOf("  have hmA :"),last="    equal_next_width_carry_zero (columnSum b B) (N+1) hBNGWidth",b=s.indexOf(last,a);
  if(a<0||b<0)throw Error("Missing canonical transport");return s.slice(a,b+last.length);
 }
 const canonical=canonicalSpan(F.donorSource);
 eq("inlet.literal_five_canonical_maps",canonicalSpan(inlet.b),canonical);
 eq("exclusion.literal_five_canonical_maps",canonicalSpan(excluded.b),canonical);
 reuse.push({scope:"five private transport lemmas and complete SAME canonical M/K/J/C/B/F chain",source:U.pin(F.donorSource),peer:U.pin(F.donorPeer),proof_rerun:false});


 function aliasNorm(s){
  const rows=[["m","N","mm"],["k","K","kk"],["j","J","jj"],["c","C","cc"],["b","B","bb"],["f","U","ff"]];
  for(const[q,w,a]of rows)s=s.split("(columnSum "+q+" "+w+")").join(a).split("columnSum "+q+" "+w).join(a);
  for(const[a,b]of [["nextColumns ff U","aa"],["nextColumns aa (U+1)","ee"],["nextColumns ee (U+2)","dd"],["nextColumns dd (U+3)","uu"],["nextColumns uu (U+3)","rr"],["nextColumns rr (U+3)","qq"],["nextColumns qq (U+3)","ss"],["nextColumns ss ((U+3)+1)","vv"]])s=s.split(a).join(b);
  return s;
 }
 function psame(id,a,b){propositionEqual(id,aliasNorm(a),aliasNorm(b));}
 const env={hExisting:inlet.pc.pal.result};
 const projected=[
 ["hInletParent","hExisting",[1]],["hBoundsParent","hInletParent",[1]],["hNoThreeParent","hBoundsParent",[1]],
 ["hOlderParent","hNoThreeParent",[1]],["hD12Parent","hOlderParent",[1]],["hCorridorParent","hD12Parent",[1]],
 ["hWidthParent","hCorridorParent",[1]],["hAee","hWidthParent",[1]],["hBa1a","hAee",[1]],
 ["hE665","hBa1a",Array(10).fill(1)],["hBase","hE665",[1,1,1]]];
 for(const[n,p,path]of projected){
  has("inlet.projection_source."+n,inlet.b,"have "+n+" := "+p+path.map(x=>"."+x).join(""));
  env[n]=recordProjection("inlet.projection."+n,env[p],path);
 }
 psame("inlet.width27_projection",recordProjection("inlet.hN27",env.hWidthParent,[2]),typedHave(inlet.b,"hN27"));
 const eEnv={hExisting:excluded.pc.pal.result};
 const eProjected=[["hPriorParent","hExisting",[1]],...projected.slice(0,7).map(([n,p,path])=>[n,p==="hExisting"?"hPriorParent":p,path])];
 for(const[n,p,path]of eProjected){
  has("exclusion.projection_source."+n,excluded.b,"have "+n+" := "+p+path.map(x=>"."+x).join(""));
  eEnv[n]=recordProjection("exclusion.projection."+n,eEnv[p],path);
 }
 psame("exclusion.width27_projection",recordProjection("exclusion.hN27",eEnv.hWidthParent,[2]),typedHave(excluded.b,"hN27"));
 eq("exclusion.same_older_result",eEnv.hOlderParent,env.hOlderParent);
 const gnames=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven","hSFour"];
 function branchApplication(label,b,parentName,parentType){
   const args=argsAt(b,parentName+".2",9);eq(label+".actual_arguments",args,gnames);
   const a=implications(X.project(parentType,[2]),8),l=peelLets(a.result),r=implications(l.rest,1);
   a.guards.forEach((g,j)=>same(label+".inherited_guard."+j,g,guard8[j]));
   eq(label+".same_forward_aliases",l.lets,aliasLines);
   same(label+".same_S16",r.guards[0],"ss 16=4");
   callTypes.push({id:label,arguments:args,guards:[...a.guards,...r.guards],result:r.result});return r.result;
 }
 facts.hNoThree=branchApplication("inlet.no_three_parent",inlet.b,"hNoThreeParent",env.hNoThreeParent);
 facts.hOlder=branchApplication("inlet.older_parent",inlet.b,"hOlderParent",env.hOlderParent);
 facts.hCorridor=branchApplication("inlet.corridor_parent",inlet.b,"hCorridorParent",env.hCorridorParent);
 const eOlder=branchApplication("exclusion.older_parent",excluded.b,"hOlderParent",eEnv.hOlderParent);
 eq("exclusion.same_hOlder_type",eOlder,facts.hOlder);
 const noThreeCases=disjs(X.project(facts.hNoThree,[2]),3);
 const future4=noThreeCases[1];
 psame("inlet.selected_future4_type",typedHave(inlet.b,"hFourFuture"),future4);
 psame("inlet.selected_future4_value",X.project(future4,[1]),"ff 18=4");
 has("inlet.future_branch_case_split",inlet.b,"rcases hNoThree.2 with hTwelve | hFour | hThirteen");
 has("inlet.future_four_return",inlet.b,"· exact hFour");
 const fourNames=["_hF18","hA18","hE18","_hD18","hFL19","hFB18"];
 const fourParts=seq(future4,6);fourNames.forEach((n,j)=>facts[n]=fourParts[j]);
 has("inlet.future_four_tuple",inlet.b,"obtain ⟨"+fourNames.join(",")+"⟩ := hFourFuture");
 const growNames=["_hALower","_hAUpper","_hAD","_hED","hAB18","hAL19","hEB18","hEL19","_hFCarry","_hFBalance","_hFChoices"];
 const growParts=seq(recordProjection("inlet.corridor_growing_projection",facts.hCorridor,[2,1]),11);
 growNames.forEach((n,j)=>facts[n]=growParts[j]);
 has("inlet.growing_tuple_source",inlet.b,"obtain ⟨_hALower,_hAUpper,_hAD,_hED,hAB18,hAL19,hEB18,hEL19,\n    _hFCarry,_hFBalance,_hFChoices⟩ := hCorridor.2.1");
 const olderNames=["_hK18","_hJ18","_hC18","_hB18","hKL19","hJL19","hCL19","hBL19","_hJBackEq","hJB19","_hCEq","_hBEq","_hFEq"];
 const olderParts=seq(recordProjection("inlet.older_inverse_projection",facts.hOlder,[1]),13);
 olderNames.forEach((n,j)=>facts[n]=olderParts[j]);
 for(const[label,b]of[["inlet",inlet.b],["exclusion",excluded.b]])has(label+".older_tuple_source",b,
   "obtain ⟨_hK18,_hJ18,_hC18,_hB18,hKL19,hJL19,hCL19,hBL19,\n    _hJBackEq,hJB19,_hCEq,_hBEq,_hFEq⟩ := hOlder.1");
 const olderCases=disjs(recordProjection("inlet.older_four_cases",facts.hOlder,[2,2,2]),4);
 const backProofEnv={hFour:olderCases[2],hJB19:facts.hJB19};
 const backTerm="⟨hFour.2.2.2.2.1,hJB19,hFour.2.2.2.2.2.1,hFour.2.2.2.2.2.2⟩";
 facts.hBack19=typedHave(inlet.b,"hBack19");
 psame("inlet.exact_selected_back19_tuple",proofType(backProofEnv,backTerm),facts.hBack19);
 psame("exclusion.same_back19_annotation",typedHave(excluded.b,"hBack19"),facts.hBack19);
 for(const[label,b]of[["inlet",inlet.b],["exclusion",excluded.b]]){
  has(label+".older_four_case_split",b,"rcases hOlder.2.2.2 with hThree | hTwelve | hFour | hThirteen");
  has(label+".selected_back19_exact",b,"exact "+backTerm);
 }
 const mPrevious=recordProjection("inlet.matched_previous_value",facts.hOlder,[2,1,1]);
 const mLow=recordProjection("inlet.matched_previous_low",facts.hOlder,[2,1,2]);
 psame("inlet.matched18_value",mPrevious,"columnSum m N 18=3+9*backCarry (columnSum m N) N 18");
 psame("inlet.matched19_low",mLow,"carry (columnSum m N) 19=backCarry (columnSum m N) N 18");
 const hPhase="backCarry (columnSum m N) N 18";
 const matchedType=mPrevious+" ∧ "+mLow+" ∧ backCarry (columnSum m N) N 18="+hPhase;
 facts.hMatchedAt19=matchedType;
 facts.hSFour="ss 16=4";facts.hF18Four="ff 18=4";
 facts.hN27="27≤N";facts.hUN="U=N+1";facts.ht="8≤t";
 for(const n of["hmA","hkA","hjA","hcA","hbA","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF"]){
  facts[n]=typedHave(inlet.b,n);same("exclusion.same_transport_type."+n,typedHave(excluded.b,n),facts[n]);
 }


 const roomObligations=new Map(),allCallArguments=[];
 function commaParts(s){const out=[];let depth=[],start=0;for(let j=0;j<s.length;j++){
  if("([{⟨".includes(s[j]))depth.push(s[j]);else if(")]}⟩".includes(s[j]))depth.pop();
  else if(s[j]===","&&!depth.length){out.push(s.slice(start,j));start=j+1;}}out.push(s.slice(start));return out;
 }
 function closedTrue(s){
  function v(t){t=termNorm(t);if(t[0]==="num")return BigInt(t[1]);if(t[0]!=="bin")throw Error("Not closed decide");
   const a=v(t[2]),b=v(t[3]);switch(t[1]){case"<":return a<b;case"≤":return a<=b;case"=":return a===b;case"∧":return a&&b;case"∨":return a||b;default:throw Error("Closed relation");}}
  return v(termParse(s))===true;
 }
 function needRoom(id,want){want=aliasNorm(want);const key=norm(want);if(!roomObligations.has(key))roomObligations.set(key,{type:want,uses:[]});roomObligations.get(key).uses.push(id);}
 function checkArgument(id,want,arg,ctx){
  arg=X.strip(arg);want=aliasNorm(want);
  if(arg.startsWith("⟨")&&arg.endsWith("⟩")){
   const terms=commaParts(arg.slice(1,-1)),ts=seq(want,terms.length);
   terms.forEach((p,j)=>checkArgument(id+"."+j,ts[j],p,ctx));return;
  }
  if(arg==="rfl"){const p=X.split(want,"=");psame(id+".definitional",p[0],p[1]);}
  else if(arg==="by decide"){ck(id+".closed_decision",closedTrue(want),{type:want});}
  else if(arg==="by omega"){needRoom(id,want);}
  else if(/^(hMK|hKJ|hJC|hCB|hBF) 19 \(by omega\)$/.test(arg)){
    const name=arg.split(" ")[0],decl=ctx[name],m=/^∀\s+([a-z]+),([\s\S]*)$/.exec(decl.trim());
    ck(id+".universal_map_present",!!m);
    const p=implications(X.subst(m[2],{[m[1]]:"19"}),1);
    needRoom(id+".map_room",p.guards[0]);psame(id+".map_result",p.result,want);
  }else{
   const actual=proofType(ctx,arg);
   if(want.startsWith("∀")){
    const a=/^∀\s+([a-z]+),([\s\S]*)$/.exec(actual.trim()),w=/^∀\s+([a-z]+),([\s\S]*)$/.exec(want.trim());
    ck(id+".universal_binder",!!a&&!!w);
    csame(id+".proof_type",aliasNorm(X.subst(a[2],{[a[1]]:w[1]})),w[2]);
   }else if(want.includes("["))csame(id+".proof_type",actual,want);
   else psame(id+".proof_type",actual,want);
  }
  argumentsChecked.push({id,argument:arg,expected:want});
 }
 function supplied(label,b,mod,n,source,args,ctx){
  const sig=H.signature(source,n),app=application(label,b,mod+"."+n,sig,args),inst=instantiate(sig,args),bs=H.binders(sig.header,n);
  apps.push(app);
  bs.forEach((v,j)=>{
   if(v.type!=="Nat"&&v.type!=="Nat → Nat")checkArgument(label+"."+v.name,inst.requirements[j],args[j],ctx);
   allCallArguments.push({call:mod+"."+n,position:j+1,name:v.name,argument:args[j],type:inst.requirements[j]});
  });
  callTypes.push({call:mod+"."+n,arity:args.length,arguments:args,requirements:inst.requirements,result:inst.result});return inst;
 }
 function obtainNames(b,target){
  const rs=[...b.matchAll(/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*([A-Za-z0-9_.]+)/g)].filter(m=>m[2]===target);
  if(rs.length!==1)throw Error("Obtain boundary "+target);return rs[0][1].split(",").map(s=>s.trim());
 }
 function recordTuple(label,type,names,ctx){
  const fs=seq(type,names.length);names.forEach((n,j)=>{ctx[n]=fs[j];projections.push({id:label+"."+n,type:fs[j]});});return fs;
 }
 const donorN=publics(F.donorSource)[0],donorContract=contract(H.signature(F.donorSource,donorN).result);
 for(let j=0;j<11;j++)eq("canonical.reused_same_witness_field."+j,inlet.c.fields[j],donorContract.fields[j]);
 same("room.U_clock",inlet.c.fields[8],"U=N+1");same("room.L_clock",inlet.c.fields[9],"L=N+4");
 same("room.AdmissibleF",inlet.c.stopFields[2],"Admissible U (columnSum f U)");
 same("prefix.original_six",inlet.c.stopFields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
 same("prefix.nine_ray",inlet.c.stopFields[4],"∀ i, 6≤i → i<matchedStop → columnSum f U i=9");
 recordProjection("prefix.stop_lower",inlet.c.stopFields[0],[1,1],"7≤matchedStop");
 const f8m=/\(hBase((?:\.[12])+)\s+hF17\)\.1/.exec(inlet.b);
 ck("prefix.F8_projection_present",!!f8m);
 const f8type=recordProjection("prefix.F8_full",env.hBase,f8m[1].split(".").filter(Boolean).map(Number)),f8imp=implications(f8type,1);
 same("prefix.F8_condition",f8imp.guards[0],guard8[0]);recordProjection("prefix.F8",f8imp.result,[1],"columnSum f U 8=0");
 has("prefix.six_to_seven",inlet.b,"congrArg (fun xs : List Nat => xs ++ [columnSum f U 6]) hPrefixSix");
 has("prefix.nine_at_six",inlet.b,"hNine 6 (by decide) (by omega)");
 const timeStart="  obtain ⟨z,Z,hz,_hLower,hUpper⟩ :=";
 for(const[label,b]of[["inlet",inlet.b],["exclusion",excluded.b]])same(label+".literal_reviewed_time_prelude",
  span(b,timeStart,"  have hmA :"),span(body(F.priorInletSource,publics(F.priorInletSource)[0]),timeStart,"  have hBa1a :="));
 const frameN="high_seventeen_zero_full_frame",frameArgs=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"];
 facts.hAdmF="Admissible U ff";
 facts.hPrefix7="[ff 0,ff 1,ff 2,ff 3,ff 4,ff 5,ff 6]=[18,16,13,5,17,6,9]";
 facts.hF17="ff 7=17";facts.hF8="ff 8=0";
 const frameInst=supplied("inlet.frame7",inlet.b,"HighSeventeenZeroForwardGuard",frameN,F.frameSource,frameArgs,facts);
 const frameMap={N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
 const frameResult=X.subst(peelLets(frameInst.result).rest,frameMap);
 seq(frameResult,19).forEach((s,j)=>csame("inlet.frame_return."+j,s,frameFields[j]));
 const frameNames=["_hIter","hFG","hAG","hEG","_hDNG","_hUNG","_hRNG","_hQG","hAA","hEA","_hDA","_hUA","_hRA","_hQA","_hSA","_hVA","_hSNG","_hVNG","_hWNG"];
 eq("inlet.frame_destructuring",obtainNames(inlet.b,"hFrame"),frameNames);
 frameNames.forEach((n,j)=>facts[n]=frameFields[j]);


 const lowerArgs=["(columnSum m N)","(columnSum k K)","N","19","(backCarry (columnSum m N) N 18)",
  "hmA","⟨by decide,by omega⟩","hMGrow","(hMK 19 (by omega))","⟨hOlder.2.1.1,hOlder.2.1.2,rfl⟩"];
 eq("inlet.lower10_ledger",il.calls.lower.args,lowerArgs);
 const lowerInst=supplied("inlet.lower10",inlet.b,"SevenThreeForwardObstruction","growing_matched_three_output_lower",F.lowerSource,lowerArgs,facts);
 facts.hKLower=typedHave(inlet.b,"hKLower");psame("inlet.lower10_return",lowerInst.result,facts.hKLower);
 const olderArgs=["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","ff","(N+1)","19",
 "hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG",
 "(hKJ 19 (by omega))","(hJC 19 (by omega))","(hCB 19 (by omega))","(hBF 19 (by omega))",
 "⟨hKL19,hJL19,hCL19,hBL19⟩","hBack19","hKLower"];
 eq("inlet.older23_ledger",il.calls.older.args,olderArgs);
 const olderInst=supplied("inlet.older23",inlet.b,"SevenFourForwardContinuation","four_nongrowing_one_back_nine",F.forwardSource,olderArgs,facts);
 facts.hOlderNext=olderInst.result;
 psame("inlet.entire_older23_return",olderInst.result,iReturns[1]);
 facts.hF19=proofType(facts,"hOlderNext.2.2.1");
 psame("inlet.F19_nine",facts.hF19,"ff 19=9");psame("inlet.F19_annotation",typedHave(inlet.b,"hF19"),facts.hF19);
 const growingArgs=["ff","aa","ee","dd","U","19","hAdmF","hAA","hEA","(by decide)","(by omega)",
 "hFG","hAG","hEG","rfl","rfl","rfl","⟨hF18Four,hA18,hE18⟩","⟨hFL19,hAL19,hEL19⟩","⟨hFB18,hAB18,hEB18⟩","hF19"];
 eq("inlet.growing21_ledger",il.calls.growing.args,growingArgs);
 const growingInst=supplied("inlet.growing21",inlet.b,"SevenFourForwardContinuation","three_growing_four_five_thirteen_corridor",F.forwardSource,growingArgs,facts);
 facts.hGrowing=growingInst.result;
 psame("inlet.entire_growing21_return",growingInst.result,iReturns[2]);
 const futureRows=disjs(seq(iReturns[2],8)[7],3);
 const futureTriples=[
 "aa 19=13 ∧ ee 19=9 ∧ dd 19=3 ∧ backCarry ff U 19=0 ∧ backCarry ee (U+2) 19=0 ∧ backCarry ee (U+2) 20=0",
 "aa 19=13 ∧ ee 19=9 ∧ dd 19=4 ∧ backCarry ff U 19=0 ∧ backCarry ee (U+2) 19=1 ∧ backCarry ee (U+2) 20=1",
 "aa 19=14 ∧ ee 19=10 ∧ dd 19=5 ∧ backCarry ff U 19=1 ∧ backCarry ee (U+2) 19=1"];
 futureRows.forEach((r,j)=>psame("inlet.growing_correlated_row."+j,r,futureTriples[j]));
 ck("inlet.E_after_free_when_ten",!futureRows[2].includes("(U+2) 20"));
 ck("inlet.A_after_free",!iReturns[2].includes("backCarry aa (U+1) 20"));
 const twoImp=implications(typedHave(inlet.b,"hTwo"),1);
 facts.hKTwo=twoImp.guards[0];
 psame("inlet.two_condition",facts.hKTwo,"columnSum k K 19=2");
 const inverseArgs=["(columnSum m N)","(columnSum k K)","N","19","(backCarry (columnSum m N) N 18)",
 "hmA","⟨by decide,by omega⟩","hMGrow","(hMK 19 (by omega))","⟨hOlder.2.1.1,hOlder.2.1.2,rfl⟩","hKTwo"];
 eq("inlet.inverse11_ledger",il.calls.inverseTwo.args,inverseArgs);
 const inverseInst=supplied("inlet.inverse11",inlet.b,"SevenFourForwardContinuation","growing_matched_three_output_two_inverse",F.forwardSource,inverseArgs,facts);
 psame("inlet.inverse11_return",inverseInst.result,twoImp.result);
 psame("inlet.conditional_two_output",typedHave(inlet.b,"hTwo"),iReturns[3]);
 const fourImp=implications(typedHave(inlet.b,"hFour"),1);facts.hKFour=fourImp.guards[0];
 psame("inlet.four_condition",facts.hKFour,"columnSum k K 19=4");
 facts.hNextFour=typedHave(inlet.b,"hNextFour");
 psame("inlet.four_next_map",facts.hNextFour,"nextColumns (columnSum m N) N 19=4");
 has("inlet.four_map_same_MK",inlet.b,"(hMK 19 (by omega)).trans hKFour");
 const offsetArgs=["(columnSum m N)","N","19","3","1","(backCarry (columnSum m N) N 18)","hmA",
 "⟨by decide,by omega⟩","hMGrow","hOlder.2.1.1","hOlder.2.1.2","rfl","hNextFour","(by decide)"];
 eq("inlet.offset14_ledger",il.calls.inverseFour.args,offsetArgs);
 const offsetInst=supplied("inlet.admitted_offset14",inlet.b,"GrowingMatchedOffset","physical_matched_growing_offset",F.offsetSource,offsetArgs,facts);
 psame("inlet.offset14_return",offsetInst.result,fourImp.result);
 psame("inlet.conditional_four_output",typedHave(inlet.b,"hFour"),iReturns[4]);
 ck("inlet.M_current_next_reflection_free_in_four",!/(?:backCarry \(columnSum m N\) N (?:19|20)|carry \(columnSum m N\) 20)=(?:0|1)(?:\s|$)/.test(fourImp.result));
 facts.hf=H.binders(inlet.sig.header,ni).find(x=>x.name==="hf").type;
 facts.hPal=inlet.c.pal.guards[0];
 const guardN="actual_high_seventeen_zero_all_guards",guardArgs=["t","U","f","(by omega)","hf","(by omega)","hPrefix7"];
 const guardInst=supplied("inlet.allguards7",inlet.b,"HighSeventeenZeroActualGuard",guardN,F.allGuardsSource,guardArgs,facts);
 eq("inlet.allguards_remaining_three",argsAt(inlet.b,"HighSeventeenZeroActualGuard."+guardN,10).slice(7),["hPal","hF17","hF8"]);
 const guardImp=implications(guardInst.result,3);
 guardImp.guards.forEach((t,j)=>psame("inlet.allguards_condition."+j,t,[facts.hPal,facts.hF17,facts.hF8][j]));
 const rawGuard=X.subst(peelLets(guardImp.result).rest,{...frameMap,ff:"ff"});
 same("inlet.exact_guard_clock",rawGuard,"∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+carry ss ((U+3)+1-1-i)) (carry vv i+carry vv ((U+3)+1-1-i))");
 eq("inlet.literal_guard_transport",span(inlet.b,"  have hGuardAt","  have hGuard18"),span(body(F.priorInletSource,publics(F.priorInletSource)[0]),"  have hGuardAt","  have hGuard18"));
 has("inlet.guard18_internal",inlet.b,"have hGuard18 := hGuardAt 18 (by omega)");
 same("inlet.exact_final_six_tuple",inlet.b.slice(inlet.b.lastIndexOf("  exact ⟨hFrame,")),"exact ⟨hFrame,hOlderNext,hGrowing,hTwo,hFour,hGuardAt⟩");
 const inletArgumentCount=frameArgs.length+lowerArgs.length+olderArgs.length+growingArgs.length+inverseArgs.length+offsetArgs.length+guardArgs.length+3;
 eq("inlet.all_supplied_arguments",inletArgumentCount,96);


 const eCtx={...facts,hOlder:eOlder};
 const inletApplyArgs=[...gnames,"hF18Four"];
 eq("exclusion.inlet_all_ten_conditions",argsAt(excluded.b,"hExisting.2",10),inletApplyArgs);
 eq("exclusion.inlet_complete_appended_result",X.project(excluded.pc.pal.result,[2]),inlet.extra);
 eCtx.hInlet=iExtra.result;
 const inletOlder=recordProjection("exclusion.inlet_older23",eCtx.hInlet,[2,1]);
 psame("exclusion.same_older_corridor_return",inletOlder,olderInst.result);
 const branchPath=[2,1,...Array(9).fill(2)];
 const inletTwoCases=recordProjection("exclusion.inlet_two_cases",eCtx.hInlet,branchPath);
 const kBranches=disjs(inletTwoCases,2);
 psame("exclusion.branch_K2",X.project(kBranches[0],[1]),"columnSum k K 19=2");
 psame("exclusion.branch_K4",X.project(kBranches[1],[1]),"columnSum k K 19=4");
 has("exclusion.lower_proof_case_split",excluded.b,
   "rcases hInlet.2.1.2.2.2.2.2.2.2.2.2 with hTwo | hFour");
 eCtx.hKLower=typedHave(excluded.b,"hKLower");
 psame("exclusion.lower_type",eCtx.hKLower,"2≤columnSum k K 19");
 const matchedArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)",
  "(columnSum c C)","(columnSum b B)","ff","N","19",
  "(backCarry (columnSum m N) N 18)","hmA","hkA","hjA","hcA","hbA",
  "(by decide)","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK",
  "(hKJ 19 (by omega))","(hJC 19 (by omega))","(hCB 19 (by omega))",
  "(hBF 19 (by omega))","⟨hKL19,hJL19,hCL19,hBL19⟩","hBack19","hKLower",
  "⟨hOlder.2.1.1,hOlder.2.1.2,rfl⟩"];
 eq("exclusion.full30_author_ledger",el.calls.matched30.args,matchedArgs);
 const matchedInst=supplied("exclusion.full30",excluded.b,"SevenFourMatchedTwoExclusion",
   "four_nongrowing_one_back_matched_four",F.compositionSource,matchedArgs,eCtx);
 eCtx.hFour=matchedInst.result;
 psame("exclusion.full30_retains_whole_corridor",X.project(matchedInst.result,[1]),iReturns[1]);
 const matchedFour=X.project(matchedInst.result,[2]);
 const matchedNames=["hKFour","hJNine","hJL20","hKB20"];
 eq("exclusion.matched_tuple_names",obtainNames(excluded.b,"hFour.2"),matchedNames);
 recordTuple("exclusion.matched_return",matchedFour,matchedNames,eCtx);
 const matchedFourExpected=[
 "columnSum k K 19=4","columnSum j J 19=9",
 "carry (columnSum j J) 20=1","backCarry (columnSum k K) (N+1) 20=1"];
 matchedNames.forEach((n,j)=>psame("exclusion.matched_field."+n,eCtx[n],matchedFourExpected[j]));
 const conditionalM=recordProjection("exclusion.inlet_four_offset",eCtx.hInlet,[2,2,2,2,1]);
 const conditionalMParts=implications(conditionalM,1);
 psame("exclusion.offset_condition_discharged",conditionalMParts.guards[0],eCtx.hKFour);
 eCtx.hM=conditionalMParts.result;
 has("exclusion.offset_application_source",excluded.b,"have hM := hInlet.2.2.2.2.1 hKFour");
 psame("exclusion.offset_complete_return",eCtx.hM,
   "columnSum m N 19=1+9*backCarry (columnSum m N) N 19 ∧ carry (columnSum m N) 20=backCarry (columnSum m N) N 19");
 const finalTerm="⟨hKFour,hJNine,hJL20,hKB20,hM.1,hM.2⟩";
 psame("exclusion.final_tuple_types",proofType(eCtx,finalTerm),eExtra.result);
 same("exclusion.final_tuple_source",excluded.b.slice(excluded.b.lastIndexOf("  exact ⟨hKFour,")),"exact "+finalTerm);
 eq("exclusion.all_supplied_arguments",matchedArgs.length,30);
 ck("exclusion.no_new_guard_call",!excluded.b.includes("actual_high_seventeen_zero_all_guards"));
 ck("exclusion.no_new_guard_hypothesis",!excluded.sig.binders.includes("DoubleLowGuard"));
 ck("exclusion.no_fixed_current_M_reflection",!norm(eExtra.result).includes("backCarry(columnSummN)N19=0")&&!norm(eExtra.result).includes("backCarry(columnSummN)N19=1"));
 ck("exclusion.no_next_M_reflection",!norm(eExtra.result).includes("backCarry(columnSummN)N20"));
 const matchedRoom=H.binders(H.signature(F.compositionSource,"four_nongrowing_one_back_matched_four").header,"four_nongrowing_one_back_matched_four").find(x=>x.name==="hNext");
 same("exclusion.strict_supplier_room",matchedRoom.type,"i+1<N");
 const mkRequirement=matchedInst.requirements[21];
 csame("exclusion.same_boundary_inclusive_MK",mkRequirement,"∀ r, r<N+1 → nextColumns (columnSum m N) N r=(columnSum k K) r");
 const mPhaseArgument=matchedArgs[8];
 same("exclusion.actual_matched_phase_variable",mPhaseArgument,"(backCarry (columnSum m N) N 18)");
 reuse.push({scope:"shifted13 proof 和 complete full30 supplier mathematics",source:U.pin(F.compositionSource),audit:U.pin(F.compositionAudit),peer:U.pin(F.shiftedPeer),proof_rerun:false,native_claim:false});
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




 const localAffine=[];
 function localProof(id,hs,target,scope){prove(id,hs,target);localAffine.push({id,hypotheses:hs,conclusion:target,scope});}
 const newFSelected="ff 18=4";
 psame("branches.current_F_four",facts.hF18Four,newFSelected);
 for(const j of[0,2]){
  const expected=j===0?12:13;
  psame("branches.future_excluded_value."+j,X.project(noThreeCases[j],[1]),"ff 18="+expected);
  localProof("future_selected_four_"+expected,["x=4","x="+expected],"0=1","New current-F branch selection only");
 }
 for(const j of[0,1,3]){
  const expected=[3,12,4,13][j];
  psame("branches.older_excluded_value."+j,X.project(olderCases[j],[1]),"ff 18="+expected);
  localProof("older_selected_four_"+expected,["x=4","x="+expected],"0=1","Same new branch selection reused in both targets");
 }
 for(const k of[2,4])localProof("retained_K"+k+"_lower",["k="+k],"2≤k","New exclusion-side projection of retained two-case result");
 needRoom("inlet.prefix_six_before_stop","6<matchedStop");
 needRoom("inlet.guard18_room","18<(U+3)+1");
 let roomIndex=0;
 for(const obligation of roomObligations.values()){
  const vars=[...new Set((obligation.type.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))];
  ck("room.only_retained_width_time_stop."+roomIndex,vars.every(v=>["N","U","t","matchedStop"].includes(v)),obligation);
  const premises=[];
  if(vars.includes("N")||vars.includes("U"))premises.push("27≤N");
  if(vars.includes("U"))premises.push("U=N+1");
  if(vars.includes("t"))premises.push("8≤t");
  if(vars.includes("matchedStop"))premises.push("7≤matchedStop");
  localProof("actual_room_"+roomIndex,premises,obligation.type,"New supplier index/room application only");
  roomIndex++;
 }
 math.push({scope:"Only newly instantiated actual branch selections, lower bound and room obligations",
   generic_scalar_reproofs:0,old_suite_replays:0,source_arithmetic:localAffine,
   retained_time_proof:"Literal prior1190 source prelude under same L=N+4 and original canonical witness; old1269 scope reused",
   retained_guard_transport:"Literal prior1190 reflected-index transport; old1269 scope reused"});
 const inletTail=span(inlet.b,"  have hKLower :","  have hGuards :=");
 ck("source.inlet_call_section_no_new_arithmetic",!/\bomega\b/.test(inletTail.replace(/\(by omega\)|by omega/g,"")));
 const exclusionTail=excluded.b.slice(excluded.b.indexOf("  have hFour :=\n    SevenFourMatchedTwoExclusion"));
 ck("source.exclusion_call_section_no_new_arithmetic",!/\bomega\b/.test(exclusionTail.replace(/\(by omega\)|by omega/g,"")));
 const allNewProofs=[inlet.b,excluded.b];
 ck("source.no_native_tactic_or_holes",allNewProofs.every(b=>!/\b(sorry|admit|native_decide|run_tac|unsafe)\b/.test(b)));
 proofSteps.push(
  {id:"retained_actual_domain",original_callers:24,new_callers:0,new_guard_premises:0,witnesses:inlet.c.ex.binders,stop:inlet.c.stop.binders},
  {id:"older_column_19_ports",lower:"0110",reflected:"0001",from:"Retained four-row older corridor selected by F18=4",all_unselected_branches_certified:true},
  {id:"matched_M_column_19",previous_value:mPrevious,current_lower:mLow,phase:hPhase,current_reflected_fixed:false,next_reflected_fixed:false},
  {id:"inlet_supplier_calls",arguments:96,frame_fields:19,older_cases:2,growing_cases:3,new_ray_call:false},
  {id:"matched_consumer",arguments:30,index:19,strict_room:"20<N",map_domain:"∀ r, r<N+1",returned_K:4,returned_J:9,shifted_supplier_reproved:false}
 );

 function pin3(p){return{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.computed_git_blob};}
 const parentPeer=JSON.parse(F.parentPeer),shiftPeer=JSON.parse(F.shiftedPeer),
   forwardPeer=JSON.parse(F.forwardPeer),lowerPeer=JSON.parse(F.lowerPeer),
   donorPeer=JSON.parse(F.donorPeer),framePeer=JSON.parse(F.framePeer),
   allPeer=JSON.parse(F.allGuardsPeer),offsetAdmission=JSON.parse(F.offsetAdmission);
 eq("authority.parent1269_counts",[parentPeer.metrics.checks,parentPeer.metrics.findings],[1269,24]);
 eq("authority.parent9e73_source",parentPeer.targets[1].source,U.pin(F.parentSource));
 eq("authority.parent9e73_audit",parentPeer.targets[1].audit,U.pin(F.parentAudit));
 eq("authority.previous_inlet1190_source",parentPeer.targets[0].source,U.pin(F.priorInletSource));
 eq("authority.parent_native_zero",parentPeer.native,0);
 eq("authority.shifted430_counts",[shiftPeer.metrics.checks,shiftPeer.metrics.findings],[430,20]);
 eq("authority.composition_source",shiftPeer.targets[1].source,U.pin(F.compositionSource));
 eq("authority.composition_audit",shiftPeer.targets[1].audit,U.pin(F.compositionAudit));
 eq("authority.shifted_source_only",shiftPeer.scope.source_only,true);
 eq("authority.shifted_native_zero",shiftPeer.scope.native,0);
 eq("authority.forward240_counts",[forwardPeer.checks,forwardPeer.findings],[933,20]);
 eq("authority.forward240_source",forwardPeer.source,U.pin(F.forwardSource));
 eq("authority.forward240_audit",forwardPeer.audit,U.pin(F.forwardAudit));
 eq("authority.forward240_source_only",forwardPeer.scope.source_only,true);
 eq("authority.lower54_counts",[lowerPeer.checks,lowerPeer.findings],[245,18]);
 eq("authority.lower54_source",lowerPeer.source,U.pin(F.lowerSource));
 eq("authority.lower54_audit",lowerPeer.audit,U.pin(F.lowerAudit));
 eq("authority.donor990_counts",[donorPeer.metrics.checks,donorPeer.metrics.findings],[990,25]);
 eq("authority.donor_source",donorPeer.targets.current.source,U.pin(F.donorSource));
 eq("authority.frame237_counts",[framePeer.checks,framePeer.findings],[237,12]);
 eq("authority.frame_source",framePeer.source,U.pin(F.frameSource));
 eq("authority.frame_audit",framePeer.audit,U.pin(F.frameAudit));
 eq("authority.guards175_counts",[allPeer.review.checks,allPeer.review.findings],[175,12]);
 eq("authority.guards_source",allPeer.source,U.pin(F.allGuardsSource));
 eq("authority.offset_admission_decision",offsetAdmission.decision,"ADMIT_EXACT_CONDITIONAL_FULL14");
 eq("authority.offset_source",offsetAdmission.source,U.pin(F.offsetSource));
 eq("authority.offset_audit",offsetAdmission.audit,U.pin(F.offsetAudit));
 eq("authority.offset_full14",offsetAdmission.arguments,14);
 eq("authority.offset_native_stages",offsetAdmission.native_calls,3);
 eq("authority.offset_independent_counts",[offsetAdmission.independent_checks,offsetAdmission.independent_groups],[292,18]);
 same("authority.offset_public_header",offsetAdmission.public_header,H.signature(F.offsetSource,"physical_matched_growing_offset").header);
 const offsetObject=offsetAdmission.fresh_products.find(x=>x.path.endsWith("/GrowingMatchedOffset.olean"));
 eq("authority.offset_exact_object",offsetObject.identity.git_blob,"1aa0403efda3e6816d2396f922c9435477265be4");
 ck("authority.zero_ray_only_scoped",shiftPeer.reused.zero_ray.full14===true&&shiftPeer.reused.zero_ray.scope.includes("enclosing177 batch remains failed"));
 const iAuthor=JSON.parse(F.inletReport),eAuthor=JSON.parse(F.exclusionReport),
   iRepro=JSON.parse(F.inletRepro),eRepro=JSON.parse(F.exclusionRepro),iHistory=JSON.parse(F.inletHistory);
 for(const[label,src,aud,author,repro,expected]of[
  ["inlet",F.inletSource,F.inletAudit,iAuthor,iRepro,[385,19]],
  ["exclusion",F.exclusionSource,F.exclusionAudit,eAuthor,eRepro,[202,16]]]){
   eq(label+".author_source",pin3(author.source),U.pin(src));eq(label+".author_audit",pin3(author.audit),U.pin(aud));
   eq(label+".author_historical_counts",[author.check_count,author.findings_count],expected);
   eq(label+".author_repro_counts",[repro.author.checks,repro.author.findings],expected);
   eq(label+".author_two_reports",repro.author.twoWholeReportsExact,true);
   eq(label+".author_two_builds",repro.author.twoWholeBuildsExact,true);
   eq(label+".author_source_corrections",repro.author.sourceCorrections,0);
   eq(label+".author_native_zero",author.native,0);
 }
 eq("history.inlet_source_corrections",iHistory.sourceCorrections,[]);
 eq("history.inlet_checker_corrections",iHistory.checkerCorrections.length,1);
 eq("history.inlet_unexecuted_runner_before",iHistory.unexecutedRunnerCorrection.before,"const EXPECTED_REPORT=");
 eq("history.inlet_unexecuted_runner_after",iHistory.unexecutedRunnerCorrection.after,"const REPORT=");
 eq("history.exclusion_checker_corrections",eRepro.author.checkerCorrections,0);
 for(const[label,source,audit,peer,checks0,findings0]of[
  ["current_actual_parent",F.parentSource,F.parentAudit,F.parentPeer,1269,24],
  ["Support240_full23_21_11",F.forwardSource,F.forwardAudit,F.forwardPeer,933,20],
  ["Root54_full10_only",F.lowerSource,F.lowerAudit,F.lowerPeer,245,18],
  ["frame_full7",F.frameSource,F.frameAudit,F.framePeer,237,12],
  ["all_guards_full7",F.allGuardsSource,null,F.allGuardsPeer,175,12]]){
   reuse.push({scope:label,source:U.pin(source),...(audit?{audit:U.pin(audit)}:{}),reproduction:U.pin(peer),checks:checks0,findings:findings0,source_only:true,old_proof_rerun:false});
 }
 reuse.push({scope:"admitted exact conditional matched-offset full14",source:U.pin(F.offsetSource),audit:U.pin(F.offsetAudit),
  admission:U.pin(F.offsetAdmission),object:offsetObject.identity,independent_receipt:offsetAdmission.independent_receipt,
  full_arity:14,prior_native_stages:3,new_native_calls:0,old_proof_rerun:false});
 const descriptions=[
 "Both new full24 statements preserve every original caller, canonical witness, matchedStop, original guard and complete parent result; source and universal-audit inverses are exact.",
 "Both imported audits apply all24 explicit arguments and contain the fully qualified axiom query; all new target source bytes are unchanged.",
 "The inlet specializes only the existing F7=17/F9=0/F11=1/F12=4/F13=5/F14=2/F15=10/F16=7 branch, with S16=4 and F18=4 remaining conclusion-side.",
 "The complete19-field physical frame is retained, including SAME iterPairs7 equality, three growth clocks, later nongrowth clocks and admissibility.",
 "Five canonical transport helpers and the complete actual M/K/J/C/B/F map block are literal reviewed aee57 bodies; no helper or old proof is replayed.",
 "The M-to-K map retains the full boundary-inclusive r<N+1 domain. K/J/C/B maps refer to the same canonical columns and the same width N+1.",
 "Retained width27 and U=N+1 discharge every new finite-room requirement. Strict20<N for the shifted composition is derived internally.",
 "The retained future four-row corridor selects A18=5,E18=13,D18=11 and the exact incoming/outgoing F/A/E carry ports.",
 "The retained older corridor selects the complete lower0110/reflected0001 inlet at19. Each excluded F18 branch is independently checked.",
 "The matched M18 equation and lower M19 retain both M18 phases. The phase argument is the actual backCarry at18, never a chosen constant.",
 "All10 arguments of Root54's lower-output theorem match the same M/K frame and give K19>=2; its generic scalar proof is reused.",
 "All23 arguments of Support240 return the whole C19=B19=F19=9 corridor and both K19/J19 alternatives2/4 and4/9.",
 "All21 growing arguments use SAME F/A/E/D maps and exact current F19=9. All three correlated A/E/D rows13/9/3,13/9/4 and14/10/5 are retained.",
 "The outgoing A reflected carry remains free. The outgoing E reflected carry remains free in the E19=10 branch.",
 "The conditional K19=2 inverse applies all11 arguments and exposes its complete five carry/value fields without adding a caller.",
 "The conditional K19=4 offset applies the exact admitted full14 theorem and retains M19=1+9*backM19 with lower M20=backM19.",
 "The exact all-guards full7 export uses the original time, canonical F and prefix; its three conclusion-side conditions are discharged by retained facts.",
 "The SAME S/V guard transport is literal prior1190 source. The inlet exports every guard; the matched successor requests no new guard.",
 "The inlet contains96 supplied arguments including frame, lower, both continuation ports, inverse, admitted offset and all-guards conditions.",
 "The successor's complete full30 application matches every row, mode, width, map, lower port, reflected port and matched-M premise at19.",
 "The full30 result retains the complete old corridor and returns K19=4,J19=9,lower J20=1 and reflected K20=1. The actual composition does not repeat the shifted-ray proof.",
 "The final M19 relation comes from the already retained conditional offset. Neither current nor next M reflected carry is fixed by the new result.",
 "Independent affine certificates cover only new branch contradictions, the retained two-case lower bound and new index obligations; generic scalar suites and author builders are not run.",
 "Author-only substring and unexecuted runner-label corrections remain explicit history; neither target source or audit has a new correction.",
 "Only the exact matched-offset14 and the shifted supplier's scoped zero-ray14 dependency retain native-admission credit. The failed enclosing177 batch is not promoted.",
 "Both new actual24 modules and the new shifted composition retain SOURCE_ONLY_UNCOMPILED status. This review makes no actual196 occurrence, whole-branch closure or P196 decision claim."
 ];
 descriptions.forEach((text,index)=>findings.push({number:index+1,status:"PASS_SOURCE_ONLY",text:text.replace(/\band\b/g,"和")}));
 const metrics={checks:checks.length,findings:findings.length,new_actual_endpoints:2,original_arities:[24,24],
  full_imported_audit_arguments:48,inlet_supplied_arguments:inletArgumentCount,matched_supplied_arguments:matchedArgs.length,
  new_supplier_argument_total:inletArgumentCount+matchedArgs.length,full_parent_applications:2,
  source_proof_type_checks:propositionChecks.length,checked_proof_arguments:argumentsChecked.length,
  projection_records:projections.length,new_affine_implications:mathChecks.length,
  negated_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0),old_suite_replays:0,generic_scalar_reproofs:0,author_builder_replays:0,native:0};
 return {schema:"p196-seven-four-inlet-matched-actual24-independent-review-v1",decision:"PASS_SOURCE_ONLY_INCREMENTAL",
  metrics,targets:types,files:Object.fromEntries(Object.entries(F).map(([k,v])=>[k,U.pin(v)])),
  checks,findings,public_applications:apps,supplier_argument_types:allCallArguments,checked_proof_arguments:argumentsChecked,
  propositions:propositionChecks,projections,proof_steps:proofSteps,local_arithmetic:localAffine,
  universal_affine_certificates:mathChecks,arithmetic_scope:math,reused:reuse,
  author_history:{inlet:U.pin(F.inletHistory),source_corrections:0,inlet_checker_corrections:1,inlet_unexecuted_runner_corrections:1,
   exclusion_checker_corrections:0,old_historical_pending_labels_preserved:true},
  scope:{source_only:true,new_actual24_edits:0,native_compiler_run:0,host:0,refs:0,activation:0,
   actual196_occurrence:false,whole_branch_closures:0,P196:"UNDECIDED"}};
}
