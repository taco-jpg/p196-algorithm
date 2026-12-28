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

function reviewMatchedEightCurrentPorts(I){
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


  const sourceTypes=[],privateCalls=[],scalarContracts=[],propositionChecks=[],reuse=[];
  for(const [id,v]of Object.entries(I.files)){eq("input."+id,U.pin(v.raw),v.pin);F[id]=v.raw;}
  eq("source.identity",U.pin(F.source).git_blob,"292f578b3b64a7a825f45ca85ba78b4a588f4b6e");
  eq("audit.identity",U.pin(F.audit).git_blob,"c822f2e41fdfda238c3001d1a184a13baf6079e5");
  eq("foundation.identity",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  const module="P196.Direct196Nongrowth.MatchedEightCurrentPorts";
  const names=["matched_eight_current_ports"],arities=[32],sigs=names.map(n=>H.signature(F.source,n)),bodies=names.map(n=>body(F.source,n));
  const n=names[0],sig=sigs[0],bs=H.binders(sig.header,n);
  eq("imports.foundation_only",imports(F.source),["P196.Foundations.LychrelDigitSums"]);
  eq("public_inventory",publics(F.source),names);
  eq("public_arities",sigs.map((s,j)=>H.binders(s.header,names[j]).length),arities);
  eq("source.opens",F.source.match(/^open .*$/gm),["open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"]);
  has("namespace.open",F.source,"namespace "+module);has("namespace.close",F.source,"end "+module);
  ck("no_holes_extra_axioms_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(F.source));
  eq("source.queries",F.source.match(/^#print axioms .+$/gm),["#print axioms "+n]);
  eq("audit.queries",F.audit.match(/^#print axioms .+$/gm),["#print axioms "+module+"."+n]);
  eq("audit.import",imports(F.audit),[module]);
  const expected= ["f","a","e","d","u","r"].map(v=>[v,"Nat → Nat"]).concat(
    ["N","i","h"].map(v=>[v,"Nat"]),[
      ["hf","Admissible N f"],["ha","Admissible (N+1) a"],["he","Admissible (N+2) e"],
      ["hd","Admissible (N+3) d"],["hu","Admissible (N+3) u"],["hr","Admissible (N+3) r"],
      ["hi0","0<i"],["hi","i<N"],
      ["hFG","carry f N=1"],["hAG","carry a (N+1)=1"],["hEG","carry e (N+2)=1"],
      ["hDNG","carry d (N+3)=0"],["hUNG","carry u (N+3)=0"],
      ["hFA","nextColumns f N i=a i"],["hAE","nextColumns a (N+1) i=e i"],
      ["hED","nextColumns e (N+2) i=d i"],["hDU","nextColumns d (N+3) i=u i"],
      ["hUR","nextColumns u (N+3) i=r i"],
      ["hPrev","f (i-1)=8+9*h ∧ a (i-1)=11 ∧ e (i-1)=6"],
      ["hGrowLow","carry f i=h ∧ carry a i=1 ∧ carry e i=0"],
      ["hGrowBackPrevious","backCarry f N (i-1)=h ∧ backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=0"],
      ["hLow","carry d i=1 ∧ carry u i=0"],
      ["hBack","backCarry d (N+3) i=0 ∧ backCarry u (N+3) i=0"]
    ]);
  const result="e i=3 ∧ d i=9 ∧ u i=9 ∧ r i=18 ∧ carry e (i+1)=0 ∧ backCarry e (N+2) i=0 ∧ "+
    "carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ backCarry d (N+3) (i+1)=0 ∧ "+
    "backCarry u (N+3) (i+1)=0 ∧ backCarry r (N+3) i=1";
  typecheck("public."+n,F.source,n,expected,result);
  eq("return.field_count",seq(sig.result,11).length,11);
  const examples=auditExamples(F.audit);eq("audit.examples",examples.length,1);
  const ax=H.signature(examples[0],"",true);
  same("audit.complete_domain",ax.binders,sig.binders);same("audit.complete_result",ax.result,sig.result);
  same("audit.fully_applied",examples[0].slice(ax.header.length),":= by exact "+module+"."+n+" "+expected.map(x=>x[0]).join(" "));
  sourceTypes.push({module,name:n,arity:32,callers:bs,complete_result:sig.result,return_fields:seq(sig.result,11),complete_imported_example:examples[0]});
  const envs=[Object.fromEntries(bs.map(v=>[v.name,v.type]))];
  const oldNames=["back_bit","growing_balance","nongrowing_balance","column_constraints","narrow_high_back"];
  const newNames=["matched_eight_lower","eleven_after_large_current","six_after_small_current","zero_zero_after_seven_nines","nine_zero_image"];
  eq("private.exact_inventory",privates(F.source),oldNames.concat(newNames));
  for(const name of oldNames){
    const origin=name==="narrow_high_back"?F.d12Source:F.upstreamSource;
    eq("reuse.literal."+name,H.block(F.source,name),H.block(origin,name));
  }
  for(const [id,source,audit,count,groups]of [
    ["upstream",F.upstreamSource,F.upstreamAudit,245,18],
    ["d12",F.d12Source,F.d12Audit,195,19]]){
    const peer=JSON.parse(F[id+"Peer"]);
    eq("reuse."+id+".source",peer.source,U.pin(source));eq("reuse."+id+".audit",peer.audit,U.pin(audit));
    eq("reuse."+id+".checks",peer.checks,count);eq("reuse."+id+".findings",peer.findings,groups);
    reuse.push({id,source:U.pin(source),audit:U.pin(audit),peer:U.pin(F[id+"Peer"]),checks:count,findings:groups,old_suite_replayed:false});
  }
  const packet=JSON.parse(F.authorPacket),metadata=JSON.parse(F.metadata),history=JSON.parse(F.authorHistory);
  eq("author.publics",packet.publics.map(x=>[x.name,x.arity]),[[n,32]]);
  eq("author.selected_source",packet.source,U.pin(F.source));eq("author.selected_audit",packet.audit,U.pin(F.audit));
  eq("metadata.source",metadata.source,U.pin(F.source));eq("metadata.audit",metadata.audit,U.pin(F.audit));
  same("metadata.complete_header",metadata.publics[0].header,sig.header);
  eq("history.rejected_source_pin",history.rejected_source,U.pin(F.rejectedSource));
  eq("history.exact_two_edits",history.edits.length,2);
  let repaired=F.rejectedSource;
  for(const [j,e]of history.edits.entries())repaired=oneReplace(repaired,e.from,e.to,"history.forward."+j);
  eq("history.whole_forward",repaired,F.source);
  let inverse=F.source;
  for(const [j,e]of [...history.edits].reverse().entries())inverse=oneReplace(inverse,e.to,e.from,"history.inverse."+j);
  eq("history.whole_inverse",inverse,F.rejectedSource);
  eq("history.exact_byte_delta",U.pin(F.rejectedSource).bytes-U.pin(F.source).bytes,11);
  eq("history.public_type_literal",H.signature(F.rejectedSource,n).header,sig.header);
  eq("history.audit_unchanged",history.audit_changed,false);
  eq("history.public_unchanged",history.public_statement_changed,false);
  eq("history.native_failure_not_claimed",history.native_attempts,0);
  eq("history.failure_pin",history.failure,U.pin(F.authorFailure));
  eq("history.counterexample",history.counterexample,{private_lemma:"eleven_after_large_current",a:7,e:9,an:0,ab:0});
  ck("scope.no_guard_or_older_map",!/\b(?:DoubleLowGuard|Palindrome|orbit|nextColumns k)\b/.test(sig.header));
  ck("scope.afterR_reflected_free",!sig.result.includes("backCarry r (N+3) (i+1)"));
  ck("scope.public_no_fixed_A_lower",!sig.result.includes("carry a (i+1)"));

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
  function declarationSig(name){return psig(F.source,name);}
  function callPrivate(j,label,name,args,env){
    const text=bodies[j],offset=label==="$final"?text.indexOf("  exact "+name):text.indexOf("have "+label);
    if(offset<0)throw Error("Missing call label "+label);
    const sig=declarationSig(name),call=application(names[j]+"."+label,text.slice(offset),name,sig,args),inst=instantiate(sig,args),
      bs=H.binders(sig.header,name);
    bs.forEach((v,k)=>{
      if(v.type==="Nat"||v.type==="Nat → Nat")return;
      propositionEqual("call."+names[j]+"."+label+"."+v.name,proofType(env,args[k]),inst.requirements[k]);
    });
    if(label!=="$final")env[label]=inst.result;
    privateCalls.push({public:names[j],label,callee:name,arity:args.length,arguments:call.arguments,requirements:inst.requirements,result:inst.result,
      proof_scope:oldNames.includes(name)?"REUSED_LITERAL":"NEW_SCALAR_VERIFIED"});
    return inst.result;
  }
  function tupleInto(env,type,names,id){
    const fields=seq(type,names.length);names.forEach((n,j)=>{env[n]=fields[j];projections.push({id:id+"."+n,type:fields[j]});});
  }
  function checkRcCases(j,env,original,labels){
    has("destructure."+names[j]+"."+original,bodies[j],"rcases "+original+" with ⟨"+labels.join(",")+"⟩");
    tupleInto(env,env[original],labels,names[j]+"."+original);
  }
  function rewriteAt(j,env,label,equalities){
    has("rewrite."+names[j]+"."+label,bodies[j],"rw ["+equalities.join(",")+"] at "+label);
    env[label]=rewriteProposition(env[label],equalities.map(e=>proofType(env,e)));
  }
  function simpaFact(j,env,label,proof,rewrites){
    const stated=typedHave(bodies[j],label),start=bodies[j].indexOf("have "+label+" :"),
      end=bodies[j].indexOf("\n  have ",start+1),chunk=bodies[j].slice(start,end<0?undefined:end);
    has("simpa.source."+names[j]+"."+label,chunk,"using "+proof);
    has("simpa.allowed."+names[j]+"."+label,chunk,"simpa only [");
    const ns=(/simpa only \[([^\]]+)\]/.exec(chunk)||[])[1];
    if(ns===undefined)throw Error("Missing simpa list "+label);
    const used=ns.split(",").map(x=>x.trim()),actualRewrite=used.filter(x=>!x.startsWith("Nat."));
    eq("simpa.rewrite_inventory."+names[j]+"."+label,actualRewrite,rewrites);
    for(const x of used.filter(x=>x.startsWith("Nat.")))ck("simpa.Nat_lemma."+names[j]+"."+label+"."+x,
      ["Nat.add_zero","Nat.zero_add","Nat.mul_zero","Nat.mul_one"].includes(x));
    const actual=rewriteProposition(proofType(env,proof),rewrites.map(x=>proofType(env,x)));
    propositionEqual("simpa.type."+names[j]+"."+label,stated,actual);env[label]=stated;
  }
  function finalTuple(j,env,proofs){
    const target=seq(sigs[j].result,proofs.length);
    proofs.forEach((p,k)=>propositionEqual("return."+names[j]+"."+k,proofType(env,p),target[k]));
    has("return.source."+names[j],bodies[j],"exact ⟨"+proofs.slice(0,Math.min(proofs.length,6)).join(","));
  }

  const env=envs[0];
  for(const[original,labels]of [
    ["hPrev",["hFP","hAP","hEP"]],
    ["hGrowLow",["hFL","hAL","hEL"]],
    ["hGrowBackPrevious",["hFBP","hABP","hEBP"]],
    ["hLow",["hDL","hUL"]],
    ["hBack",["hDB","hUB"]]
  ])checkRcCases(0,env,original,labels);
  for(const[label,type,proof]of [
    ["hAi","i<N+1","Nat.lt_trans hi (Nat.lt_succ_self N)"],
    ["hEi","i<N+2","Nat.lt_trans hAi (Nat.lt_succ_self (N+1))"],
    ["hDi","i<N+3","Nat.lt_trans hEi (Nat.lt_succ_self (N+2))"]
  ]){
    env[label]=typedHave(bodies[0],label);
    same("width."+label,env[label],type);
    has("width.proof."+label,bodies[0],"have "+label+" : "+type+" := "+proof);
  }
  for(const[q,Q,w,adm,room]of [
    ["f","F","N","hf","hi"],
    ["a","A","(N+1)","ha","hAi"],
    ["e","E","(N+2)","he","hEi"],
    ["d","D","(N+3)","hd","hDi"],
    ["u","U","(N+3)","hu","hDi"],
    ["r","R","(N+3)","hr","hDi"]
  ])callPrivate(0,"h"+Q+"Col","column_constraints",[q,w,"i",adm,room],env);
  for(const[q,Q,w,adm,room,grow]of [
    ["f","F","N","hf","hi","hFG"],
    ["a","A","(N+1)","ha","hAi","hAG"],
    ["e","E","(N+2)","he","hEi","hEG"]
  ])callPrivate(0,"h"+Q+"Balance","growing_balance",[q,w,"i",adm,"hi0",room,grow],env);
  for(const[q,Q,adm,grow]of [["d","D","hd","hDNG"],["u","U","hu","hUNG"]])
    callPrivate(0,"h"+Q+"Balance","nongrowing_balance",[q,"(N+3)","i",adm,"hDi",grow],env);
  for(const[label,proof,rewrites]of [
    ["hH","hFCol.2.1",["hFL"]],
    ["hFLo","hFCol.2.2.2.2.2.1",["hFL"]],
    ["eF","hFBalance",["hFA","hFP","hFL","hFBP"]]
  ])simpaFact(0,env,label,proof,rewrites);
  callPrivate(0,"hALower","matched_eight_lower",
    ["(f i)","(a i)","h","(carry f (i+1))","(backCarry f N i)",
      "hFCol.1","hACol.1","hH","hFCol.2.2.1","hFCol.2.2.2.1","hFLo","eF"],env);
  env.hARange=typedHave(bodies[0],"hARange");
  propositionEqual("A_range.proof",env.hARange,proofType(env,"⟨hALower,hACol.1⟩"));
  has("A_range.source",bodies[0],"have hARange : 7≤a i ∧ a i≤18 := ⟨hALower,hACol.1⟩");
  for(const[label,proof,rewrites]of [
    ["hALo","hACol.2.2.2.2.2.1",["hAL"]],
    ["hAHi","hACol.2.2.2.2.2.2.1",["hAL"]],
    ["eA","hABalance",["hAE","hAP","hAL","hABP"]]
  ])simpaFact(0,env,label,proof,rewrites);
  callPrivate(0,"aRow","eleven_after_large_current",
    ["(a i)","(e i)","(carry a (i+1))","(backCarry a (N+1) i)",
      "hARange","hECol.1","hACol.2.2.1","hACol.2.2.2.1","hALo","hAHi","eA"],env);
  for(const[label,proof,rewrites]of [
    ["hELo","hECol.2.2.2.2.2.1",["hEL"]],
    ["hEHi","hECol.2.2.2.2.2.2.1",["hEL"]],
    ["eE","hEBalance",["hED","hEP","hEL","hEBP"]]
  ])simpaFact(0,env,label,proof,rewrites);
  callPrivate(0,"eRow","six_after_small_current",
    ["(e i)","(d i)","(carry e (i+1))","(backCarry e (N+2) i)",
      "(backCarry e (N+2) (i+1))","aRow","hDCol.1","hECol.2.2.1","hECol.2.2.2.1",
      "hECol.2.2.2.2.1","hELo","hEHi","hECol.2.2.2.2.2.2.2.1","hECol.2.2.2.2.2.2.2.2","eE"],env);
  env.hDRange=typedHave(bodies[0],"hDRange");
  propositionEqual("D_range.proof",env.hDRange,proofType(env,"⟨eRow.1,hDCol.1⟩"));
  has("D_range.source",bodies[0],"have hDRange : 7≤d i ∧ d i≤18 := ⟨eRow.1,hDCol.1⟩");
  for(const[label,proof,rewrites]of [
    ["hDBackHi","hDCol.2.2.2.2.2.2.2.2",["hDB"]],
    ["hUBackHi","hUCol.2.2.2.2.2.2.2.2",["hUB"]],
    ["hDLo","hDCol.2.2.2.2.2.1",["hDL"]],
    ["hDHi","hDCol.2.2.2.2.2.2.1",["hDL"]],
    ["eD","hDBalance",["hDU","hDL","hDB"]]
  ])simpaFact(0,env,label,proof,rewrites);
  callPrivate(0,"dRow","zero_zero_after_seven_nines",
    ["(d i)","(u i)","(carry d (i+1))","(backCarry d (N+3) (i+1))",
      "(backCarry u (N+3) (i+1))","hDRange","hUCol.1","hDCol.2.2.1","hDCol.2.2.2.2.1",
      "hUCol.2.2.2.2.1","hDBackHi","hUBackHi","hDLo","hDHi","eD"],env);
  const exactImp=implications(proofType(env,"eRow.2"),1);
  propositionEqual("E_exact.implication_argument",proofType(env,"dRow.1"),exactImp.guards[0]);
  env.eExact=exactImp.result;
  has("E_exact.source_application",bodies[0],"have eExact := eRow.2 dRow.1");
  for(const[label,proof,rewrites]of [
    ["hULo","hUCol.2.2.2.2.2.1",["hUL","dRow.2.1"]],
    ["eU","hUBalance",["hUR","hUL","hUB","dRow.2.1"]]
  ])simpaFact(0,env,label,proof,rewrites);
  callPrivate(0,"uRow","nine_zero_image",
    ["(r i)","(carry u (i+1))","(backCarry u (N+3) (i+1))",
      "hRCol.1","hUCol.2.2.1","hUCol.2.2.2.2.1","hULo","eU"],env);
  env.hRHigh=typedHave(bodies[0],"hRHigh");
  const rHighChoices=disjs(env.hRHigh,2);
  propositionEqual("R_high.right_branch",rHighChoices[1],proofType(env,"uRow.2.2"));
  has("R_high.source",bodies[0],"have hRHigh : r i=17 ∨ r i=18 := Or.inr uRow.2.2");
  callPrivate(0,"hRBack","narrow_high_back",
    ["(r i)","(backCarry r (N+3) i)","(backCarry r (N+3) (i+1))",
      "hRHigh","hRCol.2.2.2.1","hRCol.2.2.2.2.2.2.2.2"],env);
  finalTuple(0,env,["eExact.1","dRow.1","dRow.2.1","uRow.2.2","eExact.2.1","eExact.2.2",
    "dRow.2.2.1","uRow.1","dRow.2.2.2","uRow.2.1","hRBack"]);
  eq("private_applications.total",privateCalls.length,17);
  eq("private_applications.new_scalar_count",privateCalls.filter(x=>newNames.includes(x.callee)).length,5);
  ck("public_body.no_omega",!/\bomega\b/.test(bodies[0]));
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




  const specs={
    matched_eight_lower:{
      vars:"f a h fn fb",
      props:[["_hF","f≤18"],["_hA","a≤18"],["_hH","h≤1"],["_hFN","fn≤1"],["_hFB","fb≤1"],
        ["_hLo","10*fn≤f+h"],["_hEq","a+10*(fn+h)=f+(8+9*h)+h+fb"]],
      result:"7≤a"
    },
    eleven_after_large_current:{
      vars:"a e an ab",
      props:[["_hA","7≤a ∧ a≤18"],["_hE","e≤18"],["_hAN","an≤1"],["_hAB","ab≤1"],
        ["_hLo","10*an≤a+1"],["_hHi","a+1≤10*an+9"],
        ["_hEq","e+10*(an+1)=a+11+1+ab"]],
      result:"1≤e ∧ e≤11"
    },
    six_after_small_current:{
      vars:"e d en eb ebn",
      props:[["_hE","1≤e ∧ e≤11"],["_hD","d≤18"],["_hEN","en≤1"],["_hEB","eb≤1"],["_hEBN","ebn≤1"],
        ["_hLo","10*en≤e"],["_hHi","e≤10*en+9"],["_hBackLo","10*eb≤e+ebn"],
        ["_hBackHi","e+ebn≤10*eb+9"],["_hEq","d+10*en=e+6+eb"]],
      result:"7≤d ∧ (d=9 → e=3 ∧ en=0 ∧ eb=0)"
    },
    zero_zero_after_seven_nines:{
      vars:"d u dn dbn ubn",
      props:[["_hD","7≤d ∧ d≤18"],["_hU","u≤18"],["_hDN","dn≤1"],["_hDBN","dbn≤1"],["_hUBN","ubn≤1"],
        ["_hBackD","d+dbn≤9"],["_hBackU","u+ubn≤9"],
        ["_hLo","10*dn≤d+1"],["_hHi","d+1≤10*dn+9"],["_hEq","u+10*dn=2*d+1+dbn"]],
      result:"d=9 ∧ u=9 ∧ dn=1 ∧ dbn=0"
    },
    nine_zero_image:{
      vars:"r un ubn",
      props:[["_hR","r≤18"],["_hUN","un≤1"],["_hUBN","ubn≤1"],["_hLo","10*un≤9"],["_hEq","r+10*un=18+ubn"]],
      result:"un=0 ∧ ubn=0 ∧ r=18"
    }
  };
  eq("scalar.exact_inventory",Object.keys(specs),newNames);
  for(const[name,spec]of Object.entries(specs)){
    const raw=H.block(F.source,name).replace(/^private /,"");
    const expect=spec.vars.split(" ").map(v=>[v,"Nat"]).concat(spec.props);
    const tc=typecheck("new_scalar."+name,raw,name,expect,spec.result);
    scalarContracts.push({name,source_declaration:U.pin(H.block(F.source,name)),variables:spec.vars.split(" "),
      hypotheses:spec.props.map(([name,type])=>({name,type})),result:spec.result,arity:tc.binders.length,scope:"ALL_NAT"});
  }
  const positives=n=>specs[n].props.map(x=>x[1]);
  prove("matched_eight_lower_all_nat",positives("matched_eight_lower"),specs.matched_eight_lower.result,["h"]);
  has("scalar.source.matched_phase_split",H.block(F.source,"matched_eight_lower"),
    "have hCases : h=0 ∨ h=1 := by omega\n  rcases hCases with hZero | hOne <;> omega");
  prove("eleven_after_large_all_nat",positives("eleven_after_large_current"),specs.eleven_after_large_current.result,["an"]);
  has("scalar.source.corrected_A_split",H.block(F.source,"eleven_after_large_current"),
    "have hCases : an=0 ∨ an=1 := by omega\n  rcases hCases with hZero | hOne <;> omega");
  const eReturn=seq(specs.six_after_small_current.result,2),eConditional=implications(eReturn[1],1);
  prove("six_after_small_lower_all_nat",positives("six_after_small_current"),eReturn[0],["en","eb"]);
  prove("six_after_small_exact_all_nat",positives("six_after_small_current").concat(eConditional.guards),eConditional.result,["en","eb"]);
  const sixBody=H.block(F.source,"six_after_small_current");
  has("scalar.source.E_low_split",sixBody,"have hENCases : en=0 ∨ en=1 := by omega");
  has("scalar.source.E_back_split",sixBody,"have hEBCases : eb=0 ∨ eb=1 := by omega");
  has("scalar.source.E_conditional",sixBody,"· intro hNine");
  eq("scalar.source.E_two_complete_partitions",(sixBody.match(/rcases hENCases with hENZero \| hENOne <;>/g)||[]).length,2);
  eq("scalar.source.E_two_reflected_partitions",(sixBody.match(/rcases hEBCases with hEBZero \| hEBOne <;> omega/g)||[]).length,2);
  prove("zero_zero_after_seven_all_nat",positives("zero_zero_after_seven_nines"),specs.zero_zero_after_seven_nines.result,["dn"]);
  has("scalar.source.D_low_split",H.block(F.source,"zero_zero_after_seven_nines"),
    "have hCases : dn=0 ∨ dn=1 := by omega\n  rcases hCases with hZero | hOne <;> omega");
  prove("nine_zero_image_all_nat",positives("nine_zero_image"),specs.nine_zero_image.result);
  prove("three_shifted_width_rooms",["i<n"],"i<n+1 ∧ i<n+2 ∧ i<n+3");
  eq("new_math.implications",mathChecks.length,7);
  const mathCoverage=[
    {helper:"matched_eight_lower",ids:["matched_eight_lower_all_nat"],partition:"h0/h1 from exact stated h<=1"},
    {helper:"eleven_after_large_current",ids:["eleven_after_large_all_nat"],partition:"an0/an1 from exact stated an<=1"},
    {helper:"six_after_small_current",ids:["six_after_small_lower_all_nat","six_after_small_exact_all_nat"],partition:"en0/en1 and eb0/eb1 from exact stated bounds; D9 only for conclusion-side conditional"},
    {helper:"zero_zero_after_seven_nines",ids:["zero_zero_after_seven_all_nat"],partition:"dn0/dn1 from exact stated dn<=1"},
    {helper:"nine_zero_image",ids:["nine_zero_image_all_nat"],partition:"No added partition"}
  ];
  for(const row of mathCoverage)for(const id of row.ids)ck("math.coverage."+row.helper+"."+id,mathChecks.some(x=>x.id===id));
  eq("math.coverage_helpers",mathCoverage.map(x=>x.helper),newNames);
  const counterexample={a:7,e:9,an:0,ab:0};
  const c=counterexample;
  const premises=[7<=c.a,c.a<=18,c.e<=18,c.an<=1,c.ab<=1,10*c.an<=c.a+1,c.a+1<=10*c.an+9,c.e+10*(c.an+1)===c.a+11+1+c.ab];
  ck("history.counterexample_satisfies_all_private_premises",premises.every(Boolean),{counterexample,premises});
  ck("history.counterexample_rejects_old_extra_conjunct",c.an!==1,counterexample);
  ck("history.counterexample_preserves_selected_result",1<=c.e&&c.e<=11,counterexample);
  const repairValidation={source_edits:2,removed_bytes:11,public_type_changed:false,audit_changed:false,
    counterexample,all_old_private_premises_satisfied:true,rejected_conjunct:"an=1",selected_return:specs.eleven_after_large_current.result,
    downstream_call_now_uses:"aRow",old_source:U.pin(F.rejectedSource),selected_source:U.pin(F.source),history:U.pin(F.authorHistory),native_failure:false};
  findings.push(
    "The selected module has one public endpoint with all32 explicit arguments and exactly11 returned fields.",
    "Its imported audit retains the full type, applies all32 arguments, and includes the fully qualified axiom query.",
    "Only the exact accepted Foundation source is imported; no actual-orbit, guard, Q/S, or older K module is required.",
    "Four Foundation balance/bounds helpers and narrow_high_back are literal copies from the separately reviewed upstream54 and D12 scopes; no old proof suite was replayed.",
    "The original six Admissible rows and all five SAME maps retain the growing widthsN,N+1,N+2 and nongrowing widthN+3.",
    "Strict0<i<N is preserved; room atN+1,N+2,N+3 is derived internally with exact Nat transitivity.",
    "The incoming matched F phase remains a variable h and its bit bound is derived from the actual lower carry, without an added caller premise.",
    "The first new implication derives A>=7 from the complete growing balance under both actual h phases.",
    "The repaired A implication derives only1<=E<=11 and preserves both outgoing A lower carries.",
    "The rejected private A-next-low=1 conjunct is disproved by its recorded7/9/0/0 counterexample; the selected weaker result holds at that same valuation.",
    "Exactly two literal source edits remove11 bytes; the whole inverse, public type, and unchanged audit are checked.",
    "The E implication derives D>=7 and, only after D9 is known, E3 with lowerEafter0 and currentEback0.",
    "The two current reflected zeros and SAME nongrowing D map force D=U=9, lowerDafter1 and reflectedDafter0.",
    "The SAME U map with admissible R<=18 forces lowerUafter0, reflectedUafter0, and R18.",
    "The reused high-back helper then yields current reflectedR1, while its outgoing reflected bit remains free.",
    "All17 private applications, all used conjunction projections, rewrite equalities and exact scalar proof-argument types are checked.",
    "The complete11-field tuple is assembled from the verified eExact/dRow/uRow/high-back outputs, with no public-body omega obligation.",
    "Seven new exact all-Nat affine implications, including shifted-room arithmetic, are checked with complete justified binary partitions; the author9120 bounded valuations are not replayed.",
    "The preserved R0 diagnostic is a private source-contract failure, not a native failure or a failure of the unchanged public statement.",
    "This result is source/API/mathematics review only: no Lean elaboration, native object, imported audit execution, actual196 occurrence or global result is claimed."
  );
  return {
    schema:"p196-matched-eight-current-ports-independent-report-v1",
    status:"PASS_SOURCE_ONLY_CORRECTED_CURRENT",
    source:U.pin(F.source),audit:U.pin(F.audit),module,
    complete_public_types:sourceTypes,
    metrics:{checks:checks.length,findings:findings.length,public_endpoints:1,public_arities:[32],
      return_fields:11,full_argument_total:32,literal_reused_helpers:5,new_scalar_helpers:5,
      private_calls:privateCalls.length,projections:projections.length,proposition_checks:propositionChecks.length,
      new_affine_implications:mathChecks.length,negated_clauses:mathChecks.reduce((s,x)=>s+x.runs.length,0),
      author_bounded_domain_replay:0,old_suite_replays:0,native:0},
    scalar_contracts:scalarContracts,scalar_coverage:mathCoverage,
    private_applications:privateCalls,proof_argument_types:propositionChecks,projections,
    symbolic_math:mathChecks,repair_validation:repairValidation,reuse,checks,findings,
    history:{author_reproduction:U.pin(F.authorReproduction),author_history:U.pin(F.authorHistory),author_failure:U.pin(F.authorFailure)},
    reviewer_source_mutations:0,reviewer_audit_mutations:0,
    qualification:{source_only:true,native:0,host:0,actual24_edits:0,old_graph:0,old_census:0,
      actual196_occurrence:false,P196:"UNDECIDED",new_scope_only:true}
  };
}
