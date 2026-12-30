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

function reviewSevenFourNext(I){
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
 const n="actual196_older_third_seventeen_one_five_two_seven_four_next";
 const pn="actual196_older_third_seventeen_one_five_two_seven_four_matched";
 const mod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourNext";
 const pmod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourMatched";
 const unit=mainUnit("next",F.source,F.audit,F.parentSource,F.parentAudit,n,pn,mod,pmod);
 eq("fixed.source",U.pin(F.source).git_blob,"4461382689a9458da78e45ef0a4f4beffcc9e2ba");
 eq("fixed.audit",U.pin(F.audit).git_blob,"492b4d580be372d914c68c95e8728f65b5d17124");
 eq("fixed.parent_source",U.pin(F.parentSource).git_blob,"33e973460c17076448cf65b52d3b8c7f7f07167e");
 eq("fixed.parent_audit",U.pin(F.parentAudit).git_blob,"e1450d2176e8af930dee9d54cda5cd58e81d0131");
 eq("imports.exact",imports(F.source),[pmod,"P196.Direct196Nongrowth.OlderHighAdjacentBounds","P196.Direct196Nongrowth.GrowingMatchedOneEleven","P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
 const ledger=JSON.parse(F.ledger),meta=JSON.parse(F.metadata),inv=JSON.parse(F.inverse),history=JSON.parse(F.authorHistory),packet=JSON.parse(F.packet);
 same("ledger.new_return",unit.extra,ledger.extra);
 eq("ledger.callers",ledger.original24,names24);
 eq("ledger.witnesses",ledger.sameWitnesses,["j","k","m","w","J","K","N","Q","matchedStop"]);
 eq("ledger.no_new_callers",ledger.noNewCallerPremises,[]);ck("ledger.no_new_guards",ledger.noNewGuards===true);
 eq("metadata.single_public",meta.endpoints.length,1);eq("metadata.arity",meta.endpoints[0].arity,24);
 eq("metadata.name",meta.endpoints[0].name,n);
 same("metadata.complete_type",meta.endpoints[0].complete_type,"∀ "+unit.sig.binders+", "+unit.sig.result);
 const auditSig=H.signature(F.audit,"",true);
 same("metadata.expanded_audit",meta.endpoints[0].expanded_audit_type,auditSig.result);
 same("metadata.domain",meta.endpoints[0].domain,unit.sig.binders);
 eq("inverse.selected_source",inv.source.git_blob,U.pin(F.source).git_blob);eq("inverse.selected_audit",inv.audit.git_blob,U.pin(F.audit).git_blob);
 eq("inverse.parent_source",inv.parentSource.git_blob,U.pin(F.parentSource).git_blob);eq("inverse.parent_audit",inv.parentAudit.git_blob,U.pin(F.parentAudit).git_blob);
 eq("inverse.source_old",inv.palChange.sourceOld,"("+unit.pc.palText+")");
 eq("inverse.source_new",inv.palChange.sourceNew,"("+unit.c.palText+")");
 has("inverse.exact_new_proof",F.source,inv.proof);
 const privateNames=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
 eq("helpers.inventory",privates(F.source),privateNames);
 privateNames.forEach(q=>{
  eq("helpers.literal_parent."+q,H.block(F.source,q),H.block(F.parentSource,q));
  eq("helpers.literal_donor."+q,H.block(F.source,q),H.block(F.donorSource,q));
 });
 has("helpers.bound_author_inverse",F.source,inv.literalHelpers);
 has("canonical.subset_literal",unit.b,inv.literalCanonicalSubset);
 has("canonical.donor_literal",F.donorSource,inv.literalCanonicalDonor);
 const donorShort=span(inv.literalCanonicalDonor,"  obtain ⟨z,Z,hz,_hLower,hUpper⟩","  have hJStep");
 const unused=span(donorShort,"  have hjA :","  have hKStep :");
 eq("canonical.only_unused_JCB_removed",donorShort.replace(unused,""),inv.literalCanonicalSubset);
 has("canonical.same_M_clock",unit.b,"Canonical (step (orbit 196 (t-8))) k K");
 has("canonical.same_boundary_map",unit.b,"have hMK : ∀ i, i<N+1 → nextColumns (columnSum m N) N i=(columnSum k K) i");
 has("canonical.same_map_construction",unit.b,"have hMKRaw := same_canonical_next_columns (orbit 196 (t-8))\n    m k N K hm hKStep");
 const g8=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
 const head=implications(unit.extra,8);head.guards.forEach((g,i)=>same("branch.retained_guard."+i,g,g8[i]));
 const lets=peelLets(head.result),aliasLines=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)"];
 eq("branch.same_eight_aliases",lets.lets,aliasLines);aliasLines.forEach(x=>has("branch.proof_"+x.slice(4,6),unit.b,x));
 const extra=implications(lets.rest,2);eq("branch.S16_F18_only",extra.guards,["ss 16=4","ff 18=4"]);
 const K20="columnSum k K 20",M19="columnSum m N 19",M20="columnSum m N 20";
 const BM19="backCarry (columnSum m N) N 19",BK20="backCarry (columnSum k K) (N+1) 20",BK21="backCarry (columnSum k K) (N+1) 21";
 const expected=["9≤"+K20,K20+"+"+BM19+"≤11","("+K20+"=9 ∨ "+K20+"=10 ∨ "+K20+"=11)",
  K20+"=11 → "+M19+"=1 ∧ "+BM19+"=0 ∧ "+M20+"=9 ∧ carry (columnSum m N) 20=0 ∧ carry (columnSum m N) 21=0 ∧ backCarry (columnSum m N) N 20=1 ∧ backCarry (columnSum m N) N 21=1 ∧ "+BK21+"=0"];
 const outFields=seq(extra.result,4);outFields.forEach((p,i)=>csame("public.new_field."+i,p,expected[i]));
 eq("public.exact_packet_mathematics",norm(extra.result),norm(packet.mathematics));
 const conditional=implications(outFields[3],1);
 const eightFields=seq(conditional.result,8);
 eq("public.conditional_only_under_eleven",conditional.guards,[K20+"=11"]);
 const previous=implications(X.project(unit.pc.pal.result,[2]),8),previousLets=peelLets(previous.result),previousGuard=implications(previousLets.rest,2);
 eq("parent.same_eight_guards",previous.guards,head.guards);eq("parent.same_aliases",previousLets.lets,lets.lets);eq("parent.same_two_conditions",previousGuard.guards,extra.guards);
 const matchedNames=["_hK19","_hJ19","_hJL20","hKB20","hM19","hML20"];
 const matchedExpected=["columnSum k K 19=4","columnSum j J 19=9","carry (columnSum j J) 20=1",BK20+"=1",M19+"=1+9*"+BM19,"carry (columnSum m N) 20="+BM19];
 const env=tupleFields("parent.matched_tuple",previousGuard.result,matchedNames,matchedExpected);
 has("parent.matched_application",unit.b,"have hMatched := hExisting.2 hF17 hF9 hF11One hF12Four hF13Five\n    hF14Two hF15Ten hF16Seven hSFour hF18Four");
 has("parent.matched_obtain",unit.b,"obtain ⟨_hK19,_hJ19,_hJL20,hKB20,hM19,hML20⟩ := hMatched");
 const parentPath=[1,1,1,1,1,1,1,1,1,2];
 recordProjection("parent.width27",unit.pc.pal.result,parentPath,"27≤N");
 eq("ledger.width_path",ledger.paths.width27,parentPath);
 const pathNames=["hMatchedParent","hPriorParent","hInletParent","hBoundsParent","hNoThreeParent","hOlderParent","hD12Parent","hCorridorParent","hWidthParent"];
 let last="hExisting";pathNames.forEach((x,i)=>{has("parent.width_chain."+x,unit.b,"have "+x+" := "+last+".1");last=x;});
 same("parent.width_typed",typedHave(unit.b,"hN27"),"27≤N");
 has("parent.width_projection",unit.b,"have hN27 : 27≤N := hWidthParent.2");
 env.hN27="27≤N";
 const actualFields=unit.c.fields;
 same("actual.M_source",actualFields[2],"Canonical (orbit 196 (t-8)) m N");
 same("actual.K_source",actualFields[1],"Canonical (orbit 196 (t-7)) k K");
 same("actual.K_width",actualFields[5],"K=N+1");
 same("actual.L_width",actualFields[9],"L=N+4");
 const firstPublics=H.binders(unit.sig.header,n);
 const hd=firstPublics.find(x=>x.name==="hd").type;
 same("actual.current_D",hd,"Canonical (orbit 196 t) d L");
 env.hmA=typedHave(unit.b,"hmA");env.hkA=typedHave(unit.b,"hkA");env.hMGrow=typedHave(unit.b,"hMGrow");
 same("typed.hmA",env.hmA,"Admissible N (columnSum m N)");
 same("typed.hkA",env.hkA,"Admissible (N+1) (columnSum k K)");
 same("typed.growth",env.hMGrow,"carry (columnSum m N) N=1");
 same("typed.time",typedHave(unit.b,"ht"),"8≤t");
 same("typed.width_identity",typedHave(unit.b,"hLZ"),"L=Z");
 const widthSig=H.signature(F.foundation,"numeric196_width_bounds");
 same("foundation.width_bounds",widthSig.result,"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7");
 has("foundation.width_invocation",unit.b,"DecimalWidthGrowth.numeric196_width_bounds t");
 const adStart=F.foundation.indexOf("def Admissible ");
 const adEnd=F.foundation.indexOf("\n/--",adStart);
 const adDef=F.foundation.slice(adStart,adEnd);
 const adBody=adDef.slice(adDef.indexOf(":=")+2).trim();
 const kAd=X.subst(adBody,{L:"(N+1)",q:"(columnSum k K)"});
 const boundK=recordProjection("admissible.K_bounded",kAd,[2,2,1]);
 const symmetryK=recordProjection("admissible.K_symmetric",kAd,[2,2,2,1]);
 function qsame(id,a,b){
  function uni(s){s=X.strip(s);if(s.startsWith("∀ ")){const z=X.split(s.slice(2),",");const v=z[0].trim();return "forall:"+termKey(termParse(X.subst(z[1],{[v]:"__index"})));}return termKey(termParse(s));}
  eq(id,uni(a),uni(b));propositionChecks.push({id,actual:a,expected:b});
 }
 const capName="growing_next_bound_of_matched_previous",oneName="growing_matched_one_eleven_frame",strongName="previous_nine_zero_low_one_back_impossible";
 const capSig=H.signature(F.olderSource,capName),oneSig=H.signature(F.oneSource,oneName),strongSig=H.signature(F.strongSource,strongName);
 const capArgs=["(columnSum m N)","(columnSum k K)","N","19","1","hmA","hMGrow","(hMK 20 (by omega))","(by omega)","(Nat.le_of_eq hM19)"];
 const oneArgs=["(columnSum m N)","N","20","(backCarry (columnSum m N) N 19)","hmA","⟨by decide,by omega⟩","hMGrow","⟨hM19,hML20,rfl⟩","((hMK 20 (by omega)).trans hEleven)"];
 const strongArgs=["(columnSum m N)","(columnSum k K)","N","21","hmA","hkA","(by decide)","(by omega)","hMGrow","(fun i hi => hMK i (by omega))","hM20","hMB20","hML21","hOne"];
 for(const [id,short,name,sig,args]of[["cap10","OlderHighAdjacentBounds",capName,capSig,capArgs],["oneEleven9","GrowingMatchedOneEleven",oneName,oneSig,oneArgs],["previousNine14","GrowingPreviousNineOneBackInlet",strongName,strongSig,strongArgs]]){
  apps.push(application("supplier."+id,unit.b,short+"."+name,sig,args));
  eq("ledger.supplier."+id,ledger.calls[id].args,args);
 }
 const cap=instantiate(capSig,capArgs),one=instantiate(oneSig,oneArgs),strong=instantiate(strongSig,strongArgs);
 const typedApp=(id,sig,args,requirements,proofs)=>{
  const got=instantiate(sig,args);eq(id+".all_requirements",got.requirements.length,requirements.length);
  got.requirements.forEach((r,i)=>{qsame(id+".requirement."+(i+1),r,requirements[i]);argumentsChecked.push({id,position:i+1,argument:args[i],required:r,justification:proofs[i]});});
  return got.result;
 };
 const map20="nextColumns (columnSum m N) N 20=(columnSum k K) 20";
 const matchedLe=M19+"≤1+9*"+BM19;
 typedApp("cap10.types",capSig,capArgs,["Nat → Nat","Nat → Nat","Nat","Nat","Nat",env.hmA,env.hMGrow,map20,"20<N",matchedLe],
 ["canonical column sum M","canonical column sum K","same N","literal19","literal1","hmA","hMGrow","hMK interior20","retained27≤N","Nat.le_of_eq hM19"]);
 propositionEqual("cap10.matched_equality_weakening",env.hM19,M19+"=1+9*"+BM19);
 propositionEqual("cap10.result",cap.result,outFields[1]);env.hCap=cap.result;
 has("cap10.change_result",unit.b,"change "+K20+"+"+BM19+"≤11 at hCap");
 const backSig=H.signature(F.foundation,"backCarry_bounded"),backEqSig=H.signature(F.foundation,"back_column_equation");
 const bitArgs=["(columnSum k K)","(N+1)","21","hkA.2.2.1"];
 const eqArgs=["(columnSum k K)","(N+1)","20","hkA.2.2.2.1","(by omega)"];
 privateCalls.push(application("foundation.back_bit_call",unit.b,"backCarry_bounded",backSig,bitArgs));
 privateCalls.push(application("foundation.back_equation_call",unit.b,"back_column_equation",backEqSig,eqArgs));
 const bit=instantiate(backSig,bitArgs),beq=instantiate(backEqSig,eqArgs);
 qsame("foundation.back_bit_bounded_requirement",bit.requirements[3],boundK);
 qsame("foundation.back_equation_symmetry_requirement",beq.requirements[3],symmetryK);
 propositionEqual("foundation.back_equation_room",beq.requirements[4],"20<N+1");
 propositionEqual("foundation.back_bit_result",bit.result,BK21+"≤1");
 propositionEqual("foundation.back_equation_result",beq.result,"backOutput (columnSum k K) (N+1) 20+10*"+BK20+"="+K20+"+"+BK21);
 const normalizedBack=rewriteProposition(beq.result,[env.hKB20]);
 propositionEqual("foundation.rewrite_current_K_back",normalizedBack,"backOutput (columnSum k K) (N+1) 20+10="+K20+"+"+BK21);
 same("derived.K_lower_type",typedHave(unit.b,"hLower"),outFields[0]);
 same("derived.K_cases_type",typedHave(unit.b,"hCases"),outFields[2]);
 has("derived.retain_cap_and_lower",unit.b,"refine ⟨hLower,hCap,hCases,?_⟩\n  intro hEleven");
 env.hEleven=K20+"=11";
 const matchedTuple=env.hM19+" ∧ "+env.hML20+" ∧ "+BM19+"="+BM19;
 typedApp("oneEleven9.types",oneSig,oneArgs,["Nat → Nat","Nat","Nat","Nat",env.hmA,"0<20 ∧ 20<N",env.hMGrow,matchedTuple,"nextColumns (columnSum m N) N 20=11"],
 ["same M columns","same N","literal20","actual backM19, unselected until result","hmA","closed0<20 and retained27≤N","hMGrow","hM19,hML20,rfl","hMK20 trans hEleven"]);
 propositionEqual("oneEleven9.matched_tuple",proofType({...env,rflFact:BM19+"="+BM19},"⟨hM19,hML20,rflFact⟩"),one.requirements[7]);
 has("oneEleven9.same_map_trans",unit.b,"((hMK 20 (by omega)).trans hEleven)");
 const nextNames=["hMBack19","hM20","hML20Zero","hML21","hMB20","hMB21"];
 const nextExpected=[BM19+"=0",M20+"=9","carry (columnSum m N) 20=0","carry (columnSum m N) 21=0","backCarry (columnSum m N) N 20=1","backCarry (columnSum m N) N 21=1"];
 const nextFields=seq(one.result,6);
 nextNames.forEach((x,i)=>{propositionEqual("oneEleven9.return."+x,nextFields[i],nextExpected[i]);env[x]=nextFields[i];projections.push({id:x,path:Array(i).fill(2).concat(i===5?[]:[1]),type:nextFields[i]});});
 has("oneEleven9.obtain",unit.b,"obtain ⟨hMBack19,hM20,hML20Zero,hML21,hMB20,hMB21⟩ := hNine");
 propositionEqual("M19_one.by_rewrite",rewriteProposition(env.hM19,[env.hMBack19]),M19+"=1");
 same("M19_one.typed",typedHave(unit.b,"hM19One"),M19+"=1");env.hM19One=M19+"=1";
 env.hOne=BK21+"=1";
 typedApp("strong14.types",strongSig,strongArgs,["Nat → Nat","Nat → Nat","Nat","Nat",env.hmA,env.hkA,"0<21","21<N",env.hMGrow,
 "∀ j, j<N → nextColumns (columnSum m N) N j=(columnSum k K) j",env.hM20,env.hMB20,env.hML21,env.hOne],
 ["same M columns","same K columns","same N","literal21","hmA","hkA","closed0<21","retained27≤N","hMGrow","interior restriction of SAME boundary-inclusive hMK","M20nine from full9","backM20one from full9","lowM21zero from full9","temporary nonzero binary Kback21 branch"]);
 same("strong14.False",strong.result,"False");
 has("strong14.bit_case_source",unit.b,"by_cases hZero : "+BK21+"=0");
 has("strong14.nonzero_bit_source",unit.b,"have hOne : "+BK21+"=1 := by omega");
 same("strong14.output_zero_type",typedHave(unit.b,"hKBack21"),BK21+"=0");
 env.hKBack21=BK21+"=0";
 const finalNames=["hM19One","hMBack19","hM20","hML20Zero","hML21","hMB20","hMB21","hKBack21"];
 finalNames.forEach((x,i)=>{propositionEqual("final.field."+i,env[x],eightFields[i]);});
 has("final.exact_tuple",unit.b,"exact ⟨"+finalNames.join(",")+"⟩");
 has("strong14.contradiction_elimination",unit.b,"exact False.elim\n        (GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible");
 ck("scope.no_new_guard_call",!unit.b.includes("actual_high_seventeen_zero_all_guards")&&!unit.b.includes("DoubleLowGuard"));
 ck("scope.no_new_F_future_claim",!unit.extra.includes("ff 20=")&&!unit.extra.includes("ff 21="));
 ck("scope.M_phase_only_conditional",!outFields.slice(0,3).some(x=>x.includes(M19+"=1")||x.includes(BM19+"=0")));
 eq("scope.reported_no_native",packet.native,0);
 const ppeer=JSON.parse(F.parentPeer),opeer=JSON.parse(F.onePeer),speer=JSON.parse(F.strongPeer),firstPeer=JSON.parse(F.strongFirstPeer);
 eq("reuse.parent_checks",ppeer.metrics.checks,849);eq("reuse.parent_findings",ppeer.metrics.findings,26);
 const parentReport=JSON.parse(F.parentPeerReport);
 eq("reuse.parent_report_binding",ppeer.report.git_blob,U.pin(F.parentPeerReport).git_blob);
 eq("reuse.parent_report_checks",parentReport.checks.length,ppeer.metrics.checks);
 eq("reuse.parent_report_findings",parentReport.findings.length,ppeer.metrics.findings);
 eq("reuse.one_checks",opeer.checks,207);eq("reuse.one_findings",opeer.findings,14);
 eq("reuse.strong_checks",speer.checks,258);eq("reuse.strong_findings",speer.findings,16);
 eq("reuse.strong_original_checks",firstPeer.checks,175);
 const adm=JSON.parse(F.olderAdmission),am=adm.accepted_modules["P196.Direct196Nongrowth.OlderHighAdjacentBounds"];
 eq("admission.older_source",am.source.computed_git_blob,U.pin(F.olderSource).git_blob);
 eq("admission.older_audit",am.audit.computed_git_blob,U.pin(F.olderAudit).git_blob);
 eq("admission.older_full69",am.full_explicit_arguments,69);
 eq("admission.older_completed_only3",am.completed_stages,["01-compile","02-replay","03-audit"]);
 ck("admission.no_full177_success",adm.status==="ROOT_SCOPED_NATIVE_PREFIX_ADMITTED_SEVEN_FULL_ENDPOINTS");
 reuse.push({source:U.pin(F.parentSource),peer:U.pin(F.parentPeer),checks:849,findings:26,replayed:false},
 {source:U.pin(F.oneSource),peer:U.pin(F.onePeer),checks:207,findings:14,status:"SOURCE_ONLY_UNCOMPILED",replayed:false},
 {source:U.pin(F.strongSource),peer:U.pin(F.strongPeer),checks:258,findings:16,status:"SOURCE_ONLY_UNCOMPILED",replayed:false},
 {source:U.pin(F.olderSource),admission:U.pin(F.olderAdmission),scope:"Only exact Older69 accepted prefix, no full177 promotion",replayed:false});
 const certs=JSON.parse(F.localCertificates);
 const certOut=[];
 for(const c of certs.certificates){
  eq("affine.weights_count."+c.name,c.weights.length,c.premises.length);
  ck("affine.nonnegative_weights."+c.name,c.weights.every(w=>Number.isSafeInteger(w)&&w>=0));
  const lhs={};let rhs=0;
  c.premises.forEach((p,i)=>{rhs+=p.b*c.weights[i];for(const[v,k]of Object.entries(p.a))lhs[v]=(lhs[v]||0)+k*c.weights[i];});
  Object.keys(lhs).forEach(v=>{if(lhs[v]===0)delete lhs[v];});
  eq("affine.exact_coefficients."+c.name,lhs,c.goal.a);
  ck("affine.rhs_implies_goal."+c.name,rhs>=c.goal.b);
  certOut.push({...c,derived_rhs:rhs,slack:rhs-c.goal.b});
 }
 const pp=certs.integer_partition;
 eq("partition.exact_interval",pp,{variable:"K20",lower:9,upper:11,values:[9,10,11],basis:"Consecutive integer interval, not a sampled arithmetic search."});
 eq("partition.first",pp.values[0],pp.lower);eq("partition.last",pp.values.at(-1),pp.upper);
 pp.values.slice(1).forEach((v,i)=>eq("partition.adjacent."+i,v,pp.values[i]+1));
 const certificateSourceLinks={
 actual_time_at_least_eight:[typedHave(unit.b,"hN27"),actualFields[9],typedHave(unit.b,"hLZ"),"2*Z≤t+7"],
 strict_column_twenty_room:[typedHave(unit.b,"hN27")],strict_column_twentyone_room:[typedHave(unit.b,"hN27")],column_twenty_K_width_room:[typedHave(unit.b,"hN27")],
 K20_lower_nine:["outK20+10=K20+backK21","backK21≤1","0≤outK20"],
 K20_upper_eleven:["K20+backM19≤11","0≤backM19"],
 M19_one_lower:["M19=1+9*backM19","backM19=0"],M19_one_upper:["M19=1+9*backM19","backM19=0"],
 interior_map_restriction:["j<N"],nonzero_back_bit_is_one_upper:["backK21≤1"],nonzero_back_bit_is_one_lower:["backK21≠0","backK21:Nat"]};
 certOut.forEach(c=>eq("affine.source_premises."+c.name,c.source_facts.map(norm),certificateSourceLinks[c.name].map(norm)));
 const simplifiedVariables={K20:K20,backK21:BK21,outK20:"backOutput (columnSum k K) (N+1) 20",backM19:BM19,M19:M19};
 propositionEqual("affine.K_lower_equation_binding",X.subst(certs.certificates.find(x=>x.name==="K20_lower_nine").source_facts[0],simplifiedVariables),normalizedBack);
 propositionEqual("affine.K_bit_binding",X.subst(certs.certificates.find(x=>x.name==="K20_lower_nine").source_facts[1],simplifiedVariables),bit.result);
 propositionEqual("affine.cap_binding",X.subst(certs.certificates.find(x=>x.name==="K20_upper_eleven").source_facts[0],simplifiedVariables),cap.result);
 propositionEqual("affine.M_matched_binding",X.subst(certs.certificates.find(x=>x.name==="M19_one_lower").source_facts[0],simplifiedVariables),env.hM19);
 propositionEqual("affine.M_phase_binding",X.subst(certs.certificates.find(x=>x.name==="M19_one_lower").source_facts[1],simplifiedVariables),env.hMBack19);
 findings.push(
 "The current actual24 retains the whole33e973 parent, original24 caller types, the same eight canonical witnesses and the same matchedStop.",
 "The exact parent-result grouping, source statement inverse and complete universal imported-audit inverse pass.",
 "The original eight branch conditions, S16=4 and F18=4 remain conclusion-side; no new actual caller or future guard is added.",
 "All five private canonical transport helpers are literal from the reviewed parent/donor.",
 "The M/K canonical transport is the exact retained subset, omitting unused J/C/B facts without changing its statements or maps.",
 "The retained27≤N projection supplies strict20<N and21<N; no new room premise is introduced.",
 "The existing accepted Older69 full10 call uses actual M19=1+9*backM19 and the same M→K map at20.",
 "The K20 lower bound follows from the exact reflected column equation, inherited backK20=1, after-back≤1 and nonnegative backOutput.",
 "The cap retains K20+backM19≤11; the complete integer interval gives K20=9,10 or11.",
 "The new Foundation-only full9 call is made at20 with the actual matched phase backM19; no phase is selected in its caller.",
 "Only in the K20=11 branch does full9 force backM19=0, M19=1, M20=9 and the stated six lower/reflected facts.",
 "The stronger full14 call is made at21 with the same M/K rows; its interior map is a valid restriction of the existing boundary-inclusive map.",
 "The temporary nonzero backK21 branch gives bit1 and then False; this proves backK21=0 without choosing a later reflected bit.",
 "All33 primary supplier arguments and the exact final eight-field tuple are checked against the source types.",
 "All24 imported-audit arguments are supplied and the public axiom query is exact.",
 "Eleven new local affine certificates and the three-integer interval partition were checked; no generic supplier proof, old scalar suite or census was rerun.",
 "The prior849/26 parent,207/14 full9 and258/16 stronger14 peers are bound separately from their immutable historical pending labels.",
 "Only the scoped Older69 admission is reused; no full177 success or new native acceptance is claimed.",
 "The source and audit have no candidate correction; the author's universal-audit checker correction is preserved.",
 "This remains source-only. No Lean/compiler/kernel replay, host/controller, original intake, identity or actual-source mutation occurred.",
 "Both inherited M19 phases remain outside the conditional11 arm, and all unconstrained later reflected carries remain free.",
 "No whole original196 branch or global P196 claim follows from this incremental result."
 );
 return {schema:"p196-seven-four-next-actual24-independent-review-v1",decision:"PASS_SOURCE_ONLY_INCREMENTAL_ACTUAL24",checks:checks.length,findings:findings.length,
 metrics:{primary_supplier_arguments:33,parent_arguments:24,audit_arguments:24,foundation_application_arguments:9,proposition_checks:propositionChecks.length,projection_records:projections.length,new_local_affine_implications:certOut.length,integer_partition_values:pp.values},
 selected:{source:U.pin(F.source),audit:U.pin(F.audit),parent_source:U.pin(F.parentSource),parent_audit:U.pin(F.parentAudit)},
 files:Object.fromEntries(Object.entries(I.files).map(([k,v])=>[k,v.pin])),checks_detail:checks,findings_text:findings,interfaces:types,applications:apps,foundation_applications:privateCalls,typed_arguments:argumentsChecked,propositions:propositionChecks,projections,
 local_affine_certificates:certOut,integer_partition:pp,reused:reuse,author_history:history,
 limits:{source_only:true,native:0,host:0,old_suite_replays:0,author_builder_replays:0,source_edits:0,audit_edits:0,actual196_occurrence:false,P196:"UNDECIDED"}};
}
