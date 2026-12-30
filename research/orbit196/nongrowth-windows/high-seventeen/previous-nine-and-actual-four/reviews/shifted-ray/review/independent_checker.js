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


function reviewShiftedNinePair(I){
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


 const propositionChecks=[],privateCalls=[],reused=[],types=[],argumentTypes=[],newProofs=[];
 for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
 const cn="growing_next_zero_nine_ray_impossible",dn="four_nongrowing_one_back_matched_four",
 cm="P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay",dm="P196.Direct196Nongrowth.SevenFourMatchedTwoExclusion",
 rn="growing_matched_nine_zero_ray_impossible",rm="P196.Direct196Nongrowth.GrowingMatchedNineZeroRay";
 const cs=H.signature(F.shiftSource,cn),ds=H.signature(F.compositionSource,dn),cb=body(F.shiftSource,cn),db=body(F.compositionSource,dn),
 cbs=H.binders(cs.header,cn),dbs=H.binders(ds.header,dn),meta=JSON.parse(F.metadata),history=JSON.parse(F.history),red=JSON.parse(F.reduction);
 const coreExpected=[
 ["m","Nat → Nat"],["k","Nat → Nat"],["N","Nat"],["i","Nat"],["hm","Admissible N m"],["hk","Admissible (N+1) k"],
 ["hNext","i+1<N"],["hGrow","carry m N=1"],["hMK","∀ r, r<N+1 → nextColumns m N r=k r"],
 ["hMNine","m i=9"],["hMLowNext","carry m (i+1)=1"],["hMBack","backCarry m N i=0"],["hKBackNext","backCarry k (N+1) (i+1)=0"]];
 const consumerExpected=[
 ["m","Nat → Nat"],["k","Nat → Nat"],["j","Nat → Nat"],["c","Nat → Nat"],["b","Nat → Nat"],["f","Nat → Nat"],["N","Nat"],["i","Nat"],["h","Nat"],
 ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],
 ["hi0","0<i"],["hNext","i+1<N"],["hMGrow","carry m N=1"],["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
 ["hMK","∀ r, r<N+1 → nextColumns m N r=k r"],["hKJ","nextColumns k (N+1) i=j i"],["hJC","nextColumns j (N+1) i=c i"],["hCB","nextColumns c (N+1) i=b i"],["hBF","nextColumns b (N+1) i=f i"],
 ["hLow","carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0"],
 ["hBack","backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=0 ∧ backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=1"],
 ["hK","2≤k i"],["hMatched","m (i-1)=3+9*h ∧ carry m i=h ∧ backCarry m N (i-1)=h"]];
 const corridorExpected="c i=9 ∧ b i=9 ∧ f i=9 ∧ carry k (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=0 ∧ backCarry b (N+1) (i+1)=1 ∧ ((k i=2 ∧ j i=4 ∧ carry j (i+1)=0 ∧ backCarry k (N+1) (i+1)=0) ∨ (k i=4 ∧ j i=9 ∧ carry j (i+1)=1 ∧ backCarry k (N+1) (i+1)=1))";
 const fourExpected="k i=4 ∧ j i=9 ∧ carry j (i+1)=1 ∧ backCarry k (N+1) (i+1)=1";
 typecheck("core.full13",F.shiftSource,cn,coreExpected,"False");
 typecheck("consumer.full30",F.compositionSource,dn,consumerExpected,"("+corridorExpected+") ∧ ("+fourExpected+")");
 function completeAudit(id,src,aud,n,mod,sig){
  eq(id+".one_public",publics(src),[n]);eq(id+".one_example",auditExamples(aud).length,1);
  const example=auditExamples(aud)[0],a=H.signature(example,"",true);
  same(id+".audit_binders",a.binders,sig.binders);same(id+".audit_return",a.result,sig.result);
  const names=H.binders(sig.header,n).map(x=>x.name);
  same(id+".fully_applied_audit",example.slice(a.header.length),":= by exact "+mod+"."+n+" "+names.join(" "));
  eq(id+".one_source_query",(src.match(/^#print axioms /gm)||[]).length,1);
  eq(id+".one_audit_query",(aud.match(/^#print axioms /gm)||[]).length,1);
  has(id+".source_query",src,"#print axioms "+n);has(id+".audit_query",aud,"#print axioms "+mod+"."+n);
  eq(id+".audit_import",imports(aud),[mod]);
  has(id+".namespace",src,"namespace "+mod);has(id+".namespace_end",src,"end "+mod);
  ck(id+".no_holes",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(src));
  has(id+".autoImplicit_false",src,"set_option autoImplicit false");
  has(id+".source_only_label",src,"SOURCE_ONLY_UNCOMPILED");
  types.push({module:mod,endpoint:n,arity:names.length,source:U.pin(src),audit:U.pin(aud),full_type:sig.header,arguments:H.binders(sig.header,n)});
 }
 completeAudit("core",F.shiftSource,F.shiftAudit,cn,cm,cs);completeAudit("consumer",F.compositionSource,F.compositionAudit,dn,dm,ds);
 eq("core.imports",imports(F.shiftSource),["P196.Foundations.LychrelDigitSums",rm]);
 eq("consumer.imports",imports(F.compositionSource),[cm,"P196.Direct196Nongrowth.SevenFourForwardContinuation"]);
 eq("core.private_inventory",privates(F.shiftSource),["back_bounds","growth_identity","shifted_zero_nine_scalar"]);
 eq("consumer.private_inventory",privates(F.compositionSource),[]);
 for(const n of["back_bounds","growth_identity"])eq("literal.reused."+n,H.block(F.shiftSource,n),H.block(F.raySource,n));
 same("metadata.core_header",meta.core.header,cs.header);same("metadata.consumer_header",meta.consumer.header,ds.header);
 eq("metadata.arities",[meta.core.arity,meta.consumer.arity],[13,30]);
 const cps=H.signature(F.consumerR0,dn);
 eq("reduction.literal_consumer_header",ds.header,cps.header);eq("reduction.literal_consumer_audit",F.compositionAudit,F.consumerAuditR0);
 let inverse=F.compositionSource.replace("import "+cm,"import P196.Direct196Nongrowth.GrowingMatchedTwoFourZeroRay");
 eq("reduction.exact_new_span_count",inverse.split(red.consumer_to).length-1,1);
 inverse=inverse.replace(red.consumer_to,red.consumer_from);eq("reduction.complete_consumer_inverse",inverse,F.consumerR0);
 eq("history.not_mathematical_failure",history.mathematical_candidate_failure,false);
 eq("history.native_zero",history.native,0);


  function contextFrom(bs){return Object.fromEntries(bs.map(b=>[b.name,b.type]));}
  const coreEnv=contextFrom(cbs),consumerEnv=contextFrom(dbs);
  function checkDataTerm(id,arg,required,env){
    const t=X.strip(arg);
    if(required==="Nat → Nat"){eq(id,env[t],required);return;}
    if(required!=="Nat")throw Error("Unexpected data type "+required);
    const ast=termParse(t);
    function valid(n){
      if(n[0]==="num")return true;
      if(n[0]==="id")return env[n[1]]==="Nat";
      if(n[0]==="bin")return ["+","-","*"].includes(n[1])&&valid(n[2])&&valid(n[3]);
      if(n[0]==="app"){
        const name=n[1][0]==="id"?n[1][1]:null;
        if(name==="carry"||name==="output")return n.length===4&&env[termPrint(n[2])]==="Nat → Nat"&&valid(n[3]);
        if(name==="backCarry")return n.length===5&&env[termPrint(n[2])]==="Nat → Nat"&&valid(n[3])&&valid(n[4]);
        return env[name]==="Nat → Nat"&&n.length===3&&valid(n[2]);
      }return false;
    }
    ck(id,valid(ast),{argument:arg,required});
  }
  function checkedCall(id,src,name,sig,expected,env,overrides={},isPrivate=false){
    const app=application(id,src,name,sig,expected),inst=instantiate(sig,expected);
    const decl=sig.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(sig.header,decl);
    bs.forEach((b,j)=>{
      const requirement=inst.requirements[j],argument=expected[j];
      if(b.type==="Nat"||b.type==="Nat → Nat")checkDataTerm(id+".data."+b.name,argument,b.type,env);
      else{
        const actual=overrides[j]===undefined?proofType(env,argument):overrides[j];
        if(requirement.trim().startsWith("∀"))same(id+".type."+b.name,actual,requirement);
        else propositionEqual(id+".type."+b.name,actual,requirement);
        argumentTypes.push({id,position:j+1,name:b.name,argument,actual,required:requirement,derived:overrides[j]!==undefined});
      }
    });
    app.instantiated_result=inst.result;
    (isPrivate?privateCalls:apps).push(app);return inst;
  }
  const bbSig=psig(F.shiftSource,"back_bounds"),ggSig=psig(F.shiftSource,"growth_identity"),
    scSig=psig(F.shiftSource,"shifted_zero_nine_scalar");
  typecheck("new.scalar",H.block(F.shiftSource,"shifted_zero_nine_scalar").replace(/^private /,""),
    "shifted_zero_nine_scalar",
    [["m","Nat"],["k","Nat"],["o","Nat"],["n","Nat"],["hm","m≤9"],["hk","k≤9"],["hOut","k=o+9"],["hColumn","o+10*n=m+1"]],
    "m=9 ∧ k=9");
  const mb=checkedCall("core.back_current",span(cb,"  have mb :=","  have hMBackNext"),"back_bounds",bbSig,
    ["m","N","i","hm","(by omega)"],coreEnv,{4:"i<N"},true);
  coreEnv.hMBackNext=typedHave(cb,"hMBackNext");
  propositionEqual("core.back_next_type",coreEnv.hMBackNext,"backCarry m N (i+1)=0");
  const gm=checkedCall("core.growing_at_successor",span(cb,"  have gm :=","  rw [hPred]"),"growth_identity",ggSig,
    ["m","N","(i+1)","hm","hGrow","(by omega)","hNext"],coreEnv,{5:"0<i+1"},true);
  const pred=typedHave(cb,"hPred");
  propositionEqual("core.predecessor_identity_type",pred,"(i+1)-1=i");
  has("core.predecessor_identity_applied",cb,"rw [hPred] at gm");
  const changedGM=/change ([\s\S]*?) at gm/.exec(cb)[1].trim();
  const backDef=F.foundation.slice(F.foundation.indexOf("def backCarry"),F.foundation.indexOf("def backCarry")+F.foundation.slice(F.foundation.indexOf("def backCarry")).indexOf("\n"));
  same("foundation.backCarry_definition",backDef,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  function unfoldBack(s){
    function go(n){
      if(n[0]==="app"&&n[1][0]==="id"&&n[1][1]==="backCarry"&&n.length===5)
        return ["app",["id","carry"],go(n[2]),["bin","-",go(n[3]),go(n[4])]];
      if(n[0]==="app")return["app",...n.slice(1).map(go)];
      if(n[0]==="bin")return["bin",n[1],go(n[2]),go(n[3])];return n;
    }
    return termPrint(go(termParse(s)));
  }
  const gmPred=rewriteProposition(gm.result,[pred]);
  propositionEqual("core.growing_exact_backCarry_fold",unfoldBack(changedGM),gmPred);
  const mkSuccessor="nextColumns m N (i+1)=k (i+1)";
  same("core.boundary_inclusive_map_binder",coreEnv.hMK,"∀ r, r<N+1 → nextColumns m N r=k r");
  has("core.exact_map_rewrite",cb,"rw [hMK (i+1) (by omega)] at gm");
  const mappedGM=rewriteProposition(changedGM,[mkSuccessor]);
  coreEnv.hOut=typedHave(cb,"hOut");
  propositionEqual("core.out_type",coreEnv.hOut,"k (i+1)=output m (i+1)+9");


  const mbNext=checkedCall("core.back_m_successor",span(cb,"  have mbNext :=","  have kbNext"),"back_bounds",bbSig,
    ["m","N","(i+1)","hm","hNext"],coreEnv,{},true);
  const kbNext=checkedCall("core.back_k_successor",span(cb,"  have kbNext :=","  have hMNextBound"),"back_bounds",bbSig,
    ["k","(N+1)","(i+1)","hk","(by omega)"],coreEnv,{4:"i+1<N+1"},true);
  coreEnv.hMNextBound=typedHave(cb,"hMNextBound");coreEnv.hKNextBound=typedHave(cb,"hKNextBound");
  propositionEqual("core.m_successor_bound_type",coreEnv.hMNextBound,"m (i+1)≤9");
  propositionEqual("core.k_successor_bound_type",coreEnv.hKNextBound,"k (i+1)≤9");
  const colSig=H.signature(F.foundation,"column_equation");
  const col=checkedCall("core.foundation_column",span(cb,"  have cm :=","  have hColumn"),"column_equation",colSig,
    ["m","(i+1)"],coreEnv);
  coreEnv.hColumn=typedHave(cb,"hColumn");
  propositionEqual("core.column_normalization",rewriteProposition(col.result,[coreEnv.hMLowNext]),coreEnv.hColumn);
  const scalar=checkedCall("core.scalar_application",span(cb,"  obtain ⟨hMNineNext","  exact GrowingMatchedNineZeroRay"),
    "shifted_zero_nine_scalar",scSig,
    ["(m (i+1))","(k (i+1))","(output m (i+1))","(carry m ((i+1)+1))",
     "hMNextBound","hKNextBound","hOut","hColumn"],coreEnv,{},true);
  Object.assign(coreEnv,tupleFields("core.scalar_return",scalar.result,["hMNineNext","hKNineNext"]));
  propositionEqual("core.scalar_return.hMNineNext",coreEnv.hMNineNext,"m (i+1)=9");
  propositionEqual("core.scalar_return.hKNineNext",coreEnv.hKNineNext,"k (i+1)=9");
  const raySig=H.signature(F.raySource,rn);
  eq("ray.exact_full14_arity",H.binders(raySig.header,rn).length,14);
  const rayCall=checkedCall("core.admitted_ray_full14",cb,"GrowingMatchedNineZeroRay."+rn,raySig,
    ["m","k","N","(i+1)","hm","hk","hNext","hGrow","hMK","hMNineNext","hKNineNext","hMLowNext","hMBackNext","hKBackNext"],coreEnv);
  same("core.exact_false_result",rayCall.result,cs.result);
  has("core.final_exact_call",cb,"exact GrowingMatchedNineZeroRay."+rn);
  ck("core.no_stronger_room",!cs.header.includes("i+2")&&!cs.header.includes("0<i"));
  const oldName="four_nongrowing_one_back_nine",invName="growing_matched_three_output_two_inverse";
  const oldSig=H.signature(F.parent240,oldName),invSig=H.signature(F.parent240,invName);
  const old=checkedCall("consumer.parent_full23",db,"SevenFourForwardContinuation."+oldName,oldSig,
    ["k","j","c","b","f","(N+1)","i","hk","hj","hc","hb","(by omega)",
    "hKNG","hJNG","hCNG","hBNG","hKJ","hJC","hCB","hBF","hLow","hBack","hK"],consumerEnv,{11:"i<N+1"});
  propositionEqual("consumer.entire_old_corridor_retained",old.result,X.project(ds.result,[1]));
  has("consumer.preserve_whole_old_value",db,"refine ⟨hOld, ?_⟩");
  const oldFields=tupleFields("consumer.old_fields",old.result,
    ["hC","hB","hF","hKNext","hCNext","hBNext","hJBackNext","hCBackNext","hBBackNext","hCases"]);
  Object.assign(consumerEnv,oldFields);
  has("consumer.exact_tuple_destructuring",db,"⟨hC,hB,hF,hKNext,hCNext,hBNext,hJBackNext,hCBackNext,hBBackNext,hCases⟩");
  const cases=disjs(consumerEnv.hCases,2);consumerEnv.hTwo=cases[0];consumerEnv.hFour=cases[1];
  propositionEqual("consumer.two_branch_exact",consumerEnv.hTwo,"k i=2 ∧ j i=4 ∧ carry j (i+1)=0 ∧ backCarry k (N+1) (i+1)=0");
  propositionEqual("consumer.four_branch_exact",consumerEnv.hFour,fourExpected);
  const inv=checkedCall("consumer.inverse_full11",db,"SevenFourForwardContinuation."+invName,invSig,
    ["m","k","N","i","h","hm","⟨hi0,by omega⟩","hMGrow","(hMK i (by omega))","hMatched","hTwo.1"],consumerEnv,
    {6:"0<i ∧ i<N",8:"nextColumns m N i=k i"});
  consumerEnv.hInv=inv.result;
  propositionEqual("consumer.inverse_complete_return",inv.result,
    "h=1 ∧ m i=9 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧ backCarry m N (i+1)=0");
  const newCall=checkedCall("consumer.shifted_full13",db,"GrowingMatchedNextZeroNineRay."+cn,cs,
    ["m","k","N","i","hm","hk","hNext","hMGrow","hMK",
     "hInv.2.1","hInv.2.2.1","hInv.2.2.2.1","hTwo.2.2.2"],consumerEnv);
  same("consumer.two_branch_false",newCall.result,"False");
  propositionEqual("consumer.four_branch_return",consumerEnv.hFour,X.project(ds.result,[2]));
  has("consumer.all_cases_closed",db,"rcases hCases with hTwo | hFour");
  has("consumer.false_elimination",db,"exact False.elim");
  has("consumer.exact_four_return",db,"· exact hFour");
  eq("consumer.explicit_phase_selection_only_derived",db.match(/by_cases/g)||[],[]);
  types.push({id:"shifted_index",from:"i",to:"i+1",strict_room:"i+1<N",map_room:"r<N+1",new_room:"none",later_reflected_bits:"not constrained by new callers"});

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





  function abstractTerm(s,replacements){
    const map=new Map(Object.entries(replacements).map(([k,v])=>[termKey(termParse(k)),v]));
    function go(n){
      const hit=map.get(termKey(n));if(hit!==undefined)return ["id",hit];
      if(n[0]==="num"||n[0]==="id")return n;
      if(n[0]==="app")throw Error("Unabstracted source term "+termPrint(n));
      if(n[0]==="bin")return["bin",n[1],go(n[2]),go(n[3])];
      throw Error("Unknown abstraction node");
    }return termPrint(termNorm(go(termParse(s))));
  }
  const atoms={
    "m i":"mi","k (i+1)":"kn","m (i+1)":"mn",
    "output m (i+1)":"out","carry m (i+1)":"low1","carry m ((i+1)+1)":"low2",
    "backCarry m N i":"mb0","backCarry m N (i+1)":"mb1","backCarry m N ((i+1)+1)":"mb2",
    "backCarry k (N+1) (i+1)":"kb1","backCarry k (N+1) ((i+1)+1)":"kb2"
  };
  function proveSource(id,positive,target){
    const ps=positive.map(s=>abstractTerm(s,atoms)),ts=abstractTerm(target,atoms);
    newProofs.push({id,source_premises:positive,source_conclusion:target,abstraction:atoms,scalar_premises:ps,scalar_conclusion:ts});
    return prove(id,ps,ts);
  }
  prove("room_current_in_M",["i+1<N"],"i<N");
  prove("room_successor_positive",[],"0<i+1");
  prove("room_successor_in_K_and_map",["i+1<N"],"i+1<N+1");
  prove("room_current_in_K_and_map",["i+1<N"],"i<N+1");
  prove("consumer_inverse_room",["0<i","i+1<N"],"0<i ∧ i<N");
  prove("successor_predecessor_uniqueness",["p+1=i+1"],"p=i");
  newProofs.push({id:"successor_predecessor_semantics",source_type:pred,
    justification:"For Nat, i+1 is positive and subtraction by one is the unique p with p+1=i+1; both positivity and uniqueness are checked. No assumption on i beyond Nat."});
  proveSource("zero_reflected_successor",[X.project(mb.result,[2]),coreEnv.hMNine,coreEnv.hMBack],coreEnv.hMBackNext);
  proveSource("shifted_output_nine",[mappedGM,coreEnv.hMNine,coreEnv.hMBack,coreEnv.hMBackNext],coreEnv.hOut);
  proveSource("next_m_upper_nine",[X.project(mbNext.result,[2]),coreEnv.hMBackNext],coreEnv.hMNextBound);
  proveSource("next_k_upper_nine",[X.project(kbNext.result,[2]),coreEnv.hKBackNext],coreEnv.hKNextBound);
  proveSource("next_column_low_one",[col.result,coreEnv.hMLowNext],coreEnv.hColumn);
  const scalarBody=body(H.block(F.shiftSource,"shifted_zero_nine_scalar").replace(/^private /,""),"shifted_zero_nine_scalar"),scalarBinders=H.binders(scSig.header,"shifted_zero_nine_scalar");
  const scalarPremises=scalarBinders.filter(x=>x.type!=="Nat").map(x=>x.type);
  const scalarOutZero=typedHave(scalarBody,"ho"),scalarLowOne=typedHave(scalarBody,"hn");
  same("scalar.intermediate_out_zero",scalarOutZero,"o=0");same("scalar.intermediate_low_one",scalarLowOne,"n=1");
  prove("scalar_output_zero",scalarPremises,scalarOutZero);
  prove("scalar_next_low_one",[...scalarPremises,scalarOutZero],scalarLowOne);
  prove("scalar_two_nines",[...scalarPremises,scalarOutZero,scalarLowOne],scSig.result);
  has("scalar.terminal_constructor",scalarBody,"constructor <;> omega");
  eq("new_core_omega_inventory",(cb.match(/\bomega\b/g)||[]).length,10);
  eq("new_scalar_omega_inventory",(scalarBody.match(/\bomega\b/g)||[]).length,3);
  eq("consumer_omega_inventory",(db.match(/\bomega\b/g)||[]).length,3);
  const omegaCoverage=[
    ["core.mb room","room_current_in_M"],["core.hMBackNext","zero_reflected_successor"],
    ["core.hPred","successor_predecessor_uniqueness"],["core.gm positive","room_successor_positive"],
    ["core.hMK shifted room","room_successor_in_K_and_map"],["core.hOut","shifted_output_nine"],
    ["core.kbNext room","room_successor_in_K_and_map"],["core.hMNextBound","next_m_upper_nine"],
    ["core.hKNextBound","next_k_upper_nine"],["core.hColumn","next_column_low_one"],
    ["scalar.ho","scalar_output_zero"],["scalar.hn","scalar_next_low_one"],["scalar.constructor","scalar_two_nines"],
    ["consumer.parent23 room","room_current_in_K_and_map"],["consumer.inverse11 room","consumer_inverse_room"],
    ["consumer.current map room","room_current_in_K_and_map"]
  ];
  for(const[label,id]of omegaCoverage)ck("coverage."+label,mathChecks.some(x=>x.id===id));
  math.push({scope:"new arithmetic and index obligations only",implications:mathChecks.length,omega_coverage:omegaCoverage,
    reused_generic_proofs:["admitted zero-ray14","Support240 full23 and full11","literal back_bounds","literal growth_identity"],
    older_scalar_reruns:0,new_search:0});


  const admission=JSON.parse(F.rayAdmission),accepted=admission.accepted_modules[rm],peer=JSON.parse(F.parentPeer);
  function computedPin(x){return{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.computed_git_blob};}
  eq("authority.ray_source",computedPin(accepted.source),U.pin(F.raySource));
  eq("authority.ray_audit",computedPin(accepted.audit),U.pin(F.rayAudit));
  eq("authority.ray_object",accepted.object.computed_git_blob,"f7e4da58c893ba31d7ceb5b86b77ecccbb73b329");
  eq("authority.ray_stages",accepted.completed_stages,["04-compile","05-replay","06-audit"]);
  eq("authority.ray_arity",accepted.full_explicit_arguments,14);
  eq("authority.ray_endpoint",accepted.endpoints,[rm+"."+rn]);
  eq("authority.scoped_only",admission.full_scope_exclusions.full_component_admission,false);
  eq("authority.excluded_failed_endpoint_count",admission.full_scope_exclusions.failed_or_unattempted_endpoints_admitted,0);
  eq("authority.scoped_stage_count",admission.scope.successful_native_stages,9);
  eq("authority.native_peer_record",computedPin(admission.independent_review_record),U.pin(F.nativePeer));
  eq("authority.projection_record",computedPin(admission.accepted_context_projection_record),U.pin(F.nativeProjection));
  eq("authority.parent240_source",peer.source,U.pin(F.parent240));
  eq("authority.parent240_audit",peer.audit,U.pin(F.parentAudit));
  eq("authority.parent240_counts",[peer.checks,peer.findings],[933,20]);
  eq("authority.parent240_source_only",peer.scope.source_only,true);
  eq("authority.parent240_native_zero",peer.scope.native,0);
  same("foundation.api_exact_column",JSON.parse(F.foundationAPI).declaration,H.block(F.foundation,"column_equation"));
  eq("metadata.core_source",meta.core.source,U.pin(F.shiftSource));eq("metadata.core_audit",meta.core.audit,U.pin(F.shiftAudit));
  eq("metadata.consumer_source",meta.consumer.source,U.pin(F.compositionSource));eq("metadata.consumer_audit",meta.consumer.audit,U.pin(F.compositionAudit));
  eq("history.initial_core_retained",history.source_scope_reduction.history.r0_core,U.pin(F.coreR0));
  eq("history.initial_consumer_retained",history.source_scope_reduction.history.r0_consumer,U.pin(F.consumerR0));
  eq("history.all_new_sources_native_zero",meta.activity.native,0);
  const author=JSON.parse(F.authorReport),authorRepro=JSON.parse(F.authorReproduction);
  eq("author.historical_counts",[author.checks,author.findings,authorRepro.author_checks,authorRepro.author_findings],[292,16,292,16]);
  eq("author.historical_arities",author.arities,[13,30]);eq("author.historical_two_reports",authorRepro.both_complete_outputs_equal,true);
  eq("history.author_checker_only",history.checker_history.source_mathematical_failures,0);
  eq("history.source_scope_reduction_only",red.source_failure,false);
  reused.push({kind:"native_scoped_dependency",source:U.pin(F.raySource),audit:U.pin(F.rayAudit),
    admission:U.pin(F.rayAdmission),native_peer:U.pin(F.nativePeer),projection:U.pin(F.nativeProjection),
    object:computedPin(accepted.object),arity:14,stages:accepted.completed_stages,full_batch_admitted:false,rerun:false});
  reused.push({kind:"source_peer_dependency",source:U.pin(F.parent240),audit:U.pin(F.parentAudit),
    reproduction:U.pin(F.parentPeer),checks:933,findings:20,endpoints:[oldName,invName],source_only:true,rerun:false});
  const descriptions=[
    "Both complete public interfaces pass: full13 shifted obstruction and full30 corridor composition; all43 imported audit arguments are applied.",
    "The shifted core permits i=0. Its only strict room premise is i+1<N; the admitted ray is applied at that successor, with no extra i+2<N assumption.",
    "The complete boundary-inclusive map r<N+1 is retained verbatim in the core and composition; its actual successor specialization is checked.",
    "Two private helpers are byte-identical to the admitted ray dependency. Their existing proofs are reused without execution.",
    "The current M=9 and reflected M=0 force the next reflected M=0 from the exact reflected upper inequality.",
    "The next M and K bounds use only their actual reflected zeros. The later reflected bits remain arbitrary Nat values; no unprovided binary restriction is introduced.",
    "The growing identity at i+1, exact predecessor rewrite, backCarry definition, and SAME map yield Knext=outputMnext+9.",
    "The new pure-Nat scalar contract forces output zero, next lower carry one, and both next columns nine. Each sequential implication is independently certified.",
    "All14 arguments of the admitted zero-ray theorem match the shifted rows, widths, maps, room and five carry/value ports exactly.",
    "The full30 result preserves the complete ten-field Support240 corridor as its first conjunct, including both original alternatives before exclusion.",
    "The full11 matched inverse is called on the SAME M/K pair at i. Its returned M9, next lower one and current reflected zero feed the new core directly.",
    "The K2/J4 branch supplies reflected Knext zero and closes by False.elim. The K4/J9 branch is returned unchanged with its complete next-carry correlations.",
    "The public matched phase h is not selected or strengthened. The new core and consumer add no palindrome guard or actual-orbit premise.",
    "All private call argument types, retained tuple projections, exact source/audit queries and source namespace identities pass.",
    "The original full19 draft and its consumer are retained as scope-reduction history. The selected full30 public type and audit remain literal.",
    "Author-only parser corrections and the initial replacement-character diagnostic remain historical. No mathematical rejection or native failure is inferred from them.",
    "Only the exact zero-ray dependency is native-admitted through the scoped three-module admission. The failed enclosing177 batch is not promoted or replayed.",
    "The Support240 full23 and full11 proofs retain their independent933/20 source-review scope; no new native credit is assigned.",
    "The independent arithmetic checks cover only the new scalar, index and main-core consequences. No author builder, census or earlier mathematical suite is executed.",
    "Both target modules remain SOURCE_ONLY_UNCOMPILED. This review does not establish an actual196 occurrence, a whole-branch closure or a P196 decision."
  ];
  descriptions.forEach((text,index)=>findings.push({number:index+1,status:"PASS_SOURCE_ONLY",text:text.replace(/\band\b/g,"和")}));
  const metrics={checks:checks.length,findings:findings.length,public_endpoints:2,public_arities:[13,30],
    full_imported_audit_arguments:43,supplier_call_arguments:apps.filter(a=>a.call!=="column_equation").reduce((n,a)=>n+a.arguments.length,0),
    foundation_call_arguments:apps.filter(a=>a.call==="column_equation").reduce((n,a)=>n+a.arguments.length,0),
    private_calls:privateCalls.length,private_call_arguments:privateCalls.reduce((n,a)=>n+a.arguments.length,0),
    proposition_checks:propositionChecks.length,argument_types:argumentTypes.length,projections:projections.length,
    new_affine_implications:mathChecks.length,negated_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0),
    old_suite_replays:0,author_builder_replays:0,native:0};
  return {schema:"p196-shifted-zero-nine-ray-independent-review-v1",decision:"PASS_SOURCE_ONLY_NEW_SCOPE",
    metrics,targets:types.filter(t=>t.module),files:Object.fromEntries(Object.entries(F).map(([k,v])=>[k,U.pin(v)])),
    checks,findings,interfaces:types,public_applications:apps,private_applications:privateCalls,
    argument_types:argumentTypes,propositions:propositionChecks,projections,
    new_source_arithmetic:newProofs,universal_affine_certificates:mathChecks,arithmetic_scope:math,
    reused,history:{source_scope_reduction:U.pin(F.reduction),author_history:U.pin(F.history),
      original_core:U.pin(F.coreR0),original_consumer:U.pin(F.consumerR0),selected_source_changes_after_freeze:0},
    limits:{source_only:true,native_compiler_run:0,host:0,actual24_edits:0,actual196_occurrence:false,P196:"UNDECIDED"}};
}
