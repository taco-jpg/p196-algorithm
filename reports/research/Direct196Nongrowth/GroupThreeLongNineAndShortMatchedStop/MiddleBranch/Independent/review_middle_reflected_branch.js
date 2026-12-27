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

function compact(s){return s.replace(/\s+/g,"");}
function directAudit(a,n){return signature(a.replace(/^example\b/m,"theorem "+n).replace(" := @"," := by\n  exact @"),n);}

function reviewMiddleBackBranch(I){
 const checks=[],findings=[],evidence={};
 const ck=(n,p,d)=>{if(!p)throw Error(n+(d===undefined?"":": "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});};
 const eq=(n,a,b)=>ck(n,a===b,{actual:typeof a==="string"&&a.length>150?U.pin(a):a,expected:typeof b==="string"&&b.length>150?U.pin(b):b});
 const norm=(n,a,b)=>ck(n,compact(a)===compact(b));
 const pin=(n,raw,id)=>eq(n,U.pin(raw).git_blob,id);
 const S=I.source,A=I.audit,B=JSON.parse(I.author_input),P=JSON.parse(I.packet),M=JSON.parse(I.metadata),V=JSON.parse(I.provenance),F=B.foundation.body;
 const name="f_back_one_a_back_zero_future",g=signature(S,name),ag=directAudit(A,name),bs=binders(g.header,name),proof=S.slice(S.indexOf("theorem "+name)+g.header.length);
 pin("current source",S,"46997f0f7052991432dcf40dd6ef9d88623c2eb7");
 pin("current audit",A,"92c8ab1356b6df69f62d01e7393f611baca74b0b");
 pin("current packet",I.packet,"2898d3e35d5debbe31086f448bb19397f7ae359a");
 pin("complete saved author inputs read only",I.author_input,"396c34da753da71f93219929b21b39c1299ee73a");
 pin("metadata",I.metadata,"6ebd2ea2df8c65b894eb8e87685a912d267498ff");
 pin("provenance",I.provenance,"f1178a609e575ac7f18dcf7806ab33f54c840792");
 pin("actual Foundation body",F,"8a865176625283648a8a20dd2411ed77670eb0a2");
 pin("retained helper parent source",B.parent_source,"18c6d5fdec45daabf5da80f066d11b39e8fa706e");
 pin("public full7 supplier body",B.supplier.source,"baafd246d705251765a5e45f8f174ef5e0b1237d");
 pin("public full7 supplier audit",B.supplier.audit,"6313744cfc72286e302e393df41064527c40c35c");
 pin("full7 later independent report",I.supplier_review,"c89364ca96ec72e498fcd79f0da15a100e9f4d43");
 pin("full7 complete reproduction",I.supplier_reproduction,"f500a7d1c731acf1038e655878329c382ec1c787");
 pin("threshold259 review reused",I.threshold_review,"382ea0db77e488346008ca9a7b9f1247a70720be");
 const suppliedReview=JSON.parse(I.supplier_review);
 eq("supplier peer191",suppliedReview.checks_passed,191);
 eq("source metadata pin",JSON.stringify(M.source),JSON.stringify(U.pin(S)));
 eq("audit metadata pin",JSON.stringify(M.audit),JSON.stringify(U.pin(A)));
 eq("one public endpoint",M.endpoints.length,1);
 eq("full8 callers",bs.length,8);
 eq("full8 exact names",JSON.stringify(bs.map(x=>x.name)),JSON.stringify(["f","L","hf","hL","hp","h4","hFBack6","hABack7"]));
 const wanted=["Nat → Nat","Nat","Admissible L f","13 ≤ L","[f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12]=[18,16,13,5,f 4,6,9,9,9,9,9,9,9]","f 4=8 ∨ f 4=17","backCarry f L6=1","backCarry(nextColumns f L)(L+1)7=0"];
 for(let i=0;i<bs.length;i++)norm("caller "+bs[i].name,bs[i].type,wanted[i]);
 norm("full literal audit binders",ag.binders,g.binders);norm("full literal audit result",ag.result,g.result);
 norm("metadata complete full8 type",M.endpoints[0].complete_type,"∀ "+g.binders.trim()+", "+g.result);
 eq("imports exact",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1])),JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeUNineFuture"]));
 ck("backCarry and numeric normalization scope",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
 ck("safe source proof vocabulary",!/\b(?:sorry|admit|unsafe|native_decide|by_contra)\b/.test(S)&&!/^axiom /m.test(S));
 eq("all private copied helper names",JSON.stringify(V.literal_copies),JSON.stringify(["back_bit","back_step","back_nine_step","back_nines","growing_balance","nongrowing_balance","frame_F86","frame_F176","frame_A6"]));
 for(const n of V.literal_copies){
  eq("literal helper current-parent "+n,block(S,n),block(B.parent_source,n));
  eq("literal helper current-complete-input "+n,block(S,n),B.helpers[n].trimEnd());
  eq("helper provenance hash "+n,JSON.stringify(U.pin(block(S,n)+"\n")),JSON.stringify(V.helpers[n]));
 }
 ck("all used copied helpers are locally declared",V.literal_copies.every(n=>S.includes("private theorem "+n)));
 const signatures={};
 for(const n of ["free_e_prefix","free_d_prefix","frame_F86","frame_F176","frame_A6","back_nines","growing_balance","nongrowing_balance"]){
  signatures[n]=signature(block(S,n).replace("private theorem","theorem"),n).header;
  ck("complete local declaration "+n,signatures[n].includes(":"));
 }
 const eb=block(S,"free_e_prefix"),db=block(S,"free_d_prefix");
 norm("exact growing-column balance",signature(block(S,"growing_balance").replace("private theorem","theorem"),"growing_balance").result,"nextColumns q L i +10*(carry q(i+1)+backCarry q L(i-1))=q i+q(i-1)+carry q i+backCarry q L i");
 norm("exact nongrowing-column balance",signature(block(S,"nongrowing_balance").replace("private theorem","theorem"),"nongrowing_balance").result,"nextColumns q L i+10*(carry q(i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L(i+1)");
 ck("Foundation carry/output equations public",F.includes("theorem next_column_overflow_interior ")&&F.includes("theorem next_column_no_overflow ")&&F.includes("theorem folded_carry_transition "));

 eq("E input fixed prefix",JSON.stringify(B.e.prefix),JSON.stringify([10,6,9,2,4,9,12,6,9]));
 eq("D input fixed prefix",JSON.stringify(B.d.prefix),JSON.stringify([1,7,15,11,6,14,2,9]));
 eq("new E helper source provenance",JSON.stringify(U.pin(eb+"\n")),JSON.stringify(V.private_free_e));
 eq("new D helper source provenance",JSON.stringify(U.pin(db+"\n")),JSON.stringify(V.private_free_d));
 ck("E actual boundary stays free",eb.includes("have hb8Bound := back_bit q L 8 ha")&&!/have hb8\s*:/.test(eb));
 ck("D actual boundary stays free",db.includes("have hb9Bound := back_bit q L 9 ha")&&!/have hb9\s*:/.test(db));
 const ep=[10,6,9,2,4,9,12,6,9],dp=[1,7,15,11,6,14,2,9];
 for(const [tag,b,ps] of [["E",eb,ep],["D",db,dp]])for(let i=0;i<ps.length;i++){
  ck(tag+" literal coefficient "+i,b.includes("have hq"+i+" : q "+i+" = "+ps[i]+" := by"));
  ck(tag+" exact list projection "+i,b.includes("xs["+i+"]?.getD 0) hPrefix"));
 }
 const affine=v=>[v,0,0],add=(...xs)=>xs.reduce((a,b)=>a.map((v,i)=>v+b[i]),[0,0,0]),mul=(n,x)=>x.map(v=>n*v),range=x=>[x[0]+Math.min(0,x[1])+Math.min(0,x[2]),x[0]+Math.max(0,x[1])+Math.max(0,x[2])];
 function floor10(n,x){const r=range(x),lo=Math.floor(r[0]/10),hi=Math.floor(r[1]/10);eq(n+" floor interval constant",lo,hi);return affine(lo);}
 function equalAffine(n,a,b){eq(n,JSON.stringify(a),JSON.stringify(b));}
 const elow=[affine(0)];
 for(let i=0;i<ep.length;i++){
  elow.push(floor10("E low"+(i+1),add(affine(ep[i]),elow[i])));
  ck("E source low recurrence "+(i+1),eb.includes("change (q "+i+" + carry q "+i+") / 10 = "+elow[i+1][0]));
 }
 const eback=Array(9);eback[8]=[0,1,0];
 for(let i=7;i>=0;i--){
  eback[i]=floor10("E back"+i,add(affine(ep[i]),eback[i+1]));
  ck("E source reflected carry "+i,eb.includes("have hb"+i+" : backCarry q L "+i+" = "+eback[i][0]));
 }
 equalAffine("E growth from reflected0",eback[0],affine(1));
 const eout=[add(affine(ep[0]+1),mul(-10,elow[1]))];
 equalAffine("E outer D0",eout[0],affine(1));
 for(let i=1;i<9;i++){
  eout[i]=add(affine(ep[i]+ep[i-1]),elow[i],eback[i],mul(-10,add(elow[i+1],eback[i-1])));
  ck("E source actual growing API "+i,eb.includes("growing_balance q L "+i+" ha (by omega) (by omega) hGrow"));
  if(i<8){equalAffine("E emitted D"+i,eout[i],affine(dp[i]));ck("E source output"+i,eb.includes("have hn"+i+" : nextColumns q L "+i+" = "+dp[i]));}
 }
 equalAffine("E exact free ninth",eout[8],[15,1,0]);
 ck("E source exact free ninth equation",eb.includes("nextColumns q L 8 = 15 + backCarry q L 8"));
 const dcoef=dp.map(affine).concat([eout[8]]),dlow=[affine(0)];
 for(let i=0;i<dcoef.length;i++){
  dlow.push(floor10("D low"+(i+1),add(dcoef[i],dlow[i])));
  ck("D source lowcarry"+(i+1),db.includes("have hl"+(i+1)+" : carry q "+(i+1)+" = "+dlow[i+1][0]));
 }
 const dback=Array(10);dback[9]=[0,0,1];
 for(let i=8;i>=0;i--){
  dback[i]=floor10("D back"+i,add(dcoef[i],dback[i+1]));
  ck("D source reflected carry "+i,db.includes("have hb"+i+" : backCarry q L "+i+" = "+dback[i][0]));
 }
 equalAffine("D nongrowth from reflected0",dback[0],affine(0));
 const uout=[],up=[2,15,11,3,14,8,6,9];
 for(let i=0;i<9;i++){
  uout[i]=add(mul(2,dcoef[i]),dlow[i],dback[i+1],mul(-10,add(dlow[i+1],dback[i])));
  ck("D source actual nongrowing API "+i,db.includes("nongrowing_balance q L "+i+" ha (by omega) hGrow"));
  if(i<8){equalAffine("D emitted U"+i,uout[i],affine(up[i]));ck("D source output"+i,db.includes("have hn"+i+" : nextColumns q L "+i+" = "+up[i]));}
 }
 equalAffine("U8 exact affine free carries",uout[8],[10,2,1]);
 eq("whole affine U8 lower",range(uout[8])[0],10);eq("whole affine U8 upper",range(uout[8])[1],13);
 ck("D source only asserts range",db.includes("have hn8 : 10 ≤ nextColumns q L 8 ∧ nextColumns q L 8 ≤ 13"));
 evidence.affine={variables:{b:"actual backCarry E (L+2)8, 0≤b≤1",c:"actual backCarry D (L+3)9, 0≤c≤1"},convention:"[constant,b coefficient,c coefficient]; bounds on the entire real interval imply the integer bounds. No independent realizability of b/c is claimed.",E:{prefix:ep,low:elow,back:eback,next:eout},D:{prefix:dcoef,low:dlow,back:dback,next:uout}};
 ck("width13 reflection uses actual symmetry",proof.includes("have hi : L - 1 - 0 = 12 := by omega")&&proof.includes("using hf.2.2.2.1 0 (by omega)"));
 ck("width13 contradicts actual18/9",proof.includes("(18 : Nat) ≠ 9")&&proof.includes("(hf0.symm.trans (hs.trans hf12))"));
 ck("width14 internally derived",proof.includes("have hL14 : 14 ≤ L := by")&&!g.binders.includes("14 ≤ L"));
 for(let i=6;i<=12;i++)ck("actual fixed F nine "+i,proof.includes("have hf"+i+" : f "+i+" = 9"));
 for(let i=7;i<=12;i++)ck("actual fixed A nine "+i,proof.includes("have ha"+i+" : a "+i+" = 9"));
 ck("F reflected carry transport uses actual6→13",proof.includes("back_nines f L 6 13 hf")&&proof.includes("exact he.symm.trans hFBack6"));
 ck("A reflected carry transport uses actual7→13",proof.includes("back_nines a (L + 1) 7 13 hAdmA")&&proof.includes("exact he.symm.trans hABack7"));
 for(const n of ["frame_F86","frame_F176"])ck("both F4 branch supplied "+n,proof.includes(n+" f L hf hL14 hpx hFBack13"));
 ck("A frame receives actual width and unchanged prefix",proof.includes("frame_A6 a (L + 1) hAdmA (by omega) hAPrefix hABack13"));
 ck("E prefix9 exact take9",proof.includes("congrArg (fun xs : List Nat => xs.take 9) hEPrefix"));
 ck("new E full5 call",proof.includes("free_e_prefix e (L + 2) hAdmE (by omega) hEPrefix9"));
 ck("D boundary9 range derived only from actual E bit",proof.includes("have hb := back_bit e (L + 2) 8 hAdmE")&&proof.includes("have hDRange : 15 ≤ d 8 ∧ d 8 ≤ 16"));
 ck("new D full7 call",proof.includes("free_d_prefix d (L + 3) hAdmD (by omega) hDPrefix hDRange.1 hDRange.2"));
 const adm=signature(F,"admissible_next");
 ck("public admissible_next available",adm.header.includes("Admissible (nextWidth q L) (nextColumns q L)"));
 for(const [nm,row,width,prior] of [["A","f","L","hf"],["E","a","(L + 1)","hAdmA"],["D","e","(L + 2)","hAdmE"],["U","d","(L + 3)","hAdmD"]])
  ck("actual admissibility bridge "+nm,proof.includes("NormalizationBridge.admissible_next "+row+" "+width+" "+prior));
 const sn="u_eight_prefix_bounded_ninth_forces_thirteen",sg=signature(B.supplier.source,sn);
 eq("supplier7 arguments",binders(sg.header,sn).length,7);
 ck("supplier actual call exact",proof.includes("u (L + 3) hAdmU (by omega) hUPrefix hU8.1 hU8.2"));
 ck("supplier full ten-field projection retained",proof.includes("⟨_hUNg,hwU,_hAdmR,_hRNg,hwR,hAdmQ,_hQGrow,hwQ,hQPrefix,hS6⟩"));
 const aliases=[["a","f","L"],["e","a","(L + 1)"],["d","e","(L + 2)"],["u","d","(L + 3)"],["r","u","(L + 3)"],["q","r","(L + 3)"],["s","q","(L + 3)"]];
 for(const [n,row,width] of aliases)ck("SAME actual adjacent alias "+n,proof.includes("let "+n+" := nextColumns "+row+" "+width));
 const clocks=[1,1,1,0,0,0,1],widths=[0];for(const x of clocks)widths.push(widths.at(-1)+x);
 eq("seven actual width offsets",JSON.stringify(widths),JSON.stringify([0,1,2,3,3,3,3,4]));
 for(const [n,i,offset,rewrites] of [["U",4,3,"iterPairs,hwF,hwA,hwE,hwD"],["Q",6,3,"iterPairs,hwF,hwA,hwE,hwD,hwU,hwR"],["S",7,4,"iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ"]]){
  ck("whole iterPairs "+i+" state",proof.includes("have hSame"+n+" : iterPairs f L "+i+" = (L + "+offset+","+n.toLowerCase()+")"));
  ck("exact iterative rewrite "+n,proof.includes("simp only ["+rewrites+"]"));
 }
 const result=chain(g.result);eq("ten public result fields",result.length,10);
 const expected=["(iterPairs f L4).1=L+3","Admissible(L+3)(iterPairs f L4).2","[(iterPairs f L4).2 0,(iterPairs f L4).2 1,(iterPairs f L4).2 2,(iterPairs f L4).2 3,(iterPairs f L4).2 4,(iterPairs f L4).2 5,(iterPairs f L4).2 6,(iterPairs f L4).2 7]=[2,15,11,3,14,8,6,9]","10≤(iterPairs f L4).2 8","(iterPairs f L4).2 8≤13","(iterPairs f L6).1=L+3","Admissible(L+3)(iterPairs f L6).2","[(iterPairs f L6).2 0,(iterPairs f L6).2 1,(iterPairs f L6).2 2,(iterPairs f L6).2 3,(iterPairs f L6).2 4,(iterPairs f L6).2 5,(iterPairs f L6).2 6]=[11,2,7,16,17,15,7]","(iterPairs f L7).1=L+4","(iterPairs f L7).2 6=13"];
 for(let i=0;i<10;i++)norm("public result field"+i,result[i],expected[i]);
 ck("no additional cut/tail/selected domain",!/(?:cut|hNine|hRun|selected|Palindrome|Canonical)/.test(g.binders));
 ck("old pending supplier label preserved",B.supplier.new_full7_status==="SOURCE_ONLY; PEER_AND_NATIVE_PENDING");
 ck("later peer separately bound",P.dependencies.u_supplier.later_peer.git_blob===U.pin(I.supplier_review).git_blob);
 ck("no native claim in packet",P.actions.native===0&&P.actions.host===0);
 ck("both literal audits axiom names",A.includes("#print axioms P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture."+name)&&S.includes("#print axioms "+name));
 evidence.local_headers=signatures;evidence.supplier_full7=sg.header;evidence.actual_clocks=clocks;evidence.width_offsets=widths;
 findings.push("SOURCE_ONLY_UNCOMPILED; independent source/API/math review does not assert native elaboration.",
 "Exactly eight caller premises are preserved, including both F4=8 and F4=17 and the two actual reflected carries.",
 "The thirteen-column prefix plus admissible symmetry excludes L=13 internally and supplies L≥14.",
 "Nine local private helpers are literal copies from the previously reviewed source; no private imported name is assumed visible.",
 "The old F and A frame proofs and retained carry-table suites are not rerun.",
 "F-back6=1 transports across the same seven F nines to F-back13; A-back7=0 transports across six A nines to A-back13.",
 "The new E analytic frame gives the full D prefix and D8=15+actual backE8.",
 "The new D analytic frame retains actual backD9 and gives U8=10+2*backE8+backD9, hence10≤U8≤13.",
 "Both free boundary carries stay unassigned; no independent realizability of arbitrary bit combinations is claimed.",
 "Every new emitted-column equation is checked from the exact Foundation growing/nongrowing balance, with no graph/census.",
 "The exact public seven-input supplier is reused with its191+15 independent report and complete source.",
 "Seven nextColumns aliases and admissibility bridges identify the SAME iterPairs4/6/7.",
 "The complete public result gives U4 prefix8/range, Q6 width/admissibility/prefix7 and S7 width/coefficient13.",
 "All source, audit and metadata full types agree; no cut, tail, actual196 or selected-frame premise is introduced.",
 "The author's temporary imported-audit parser correction and frozen pending label remain historical, with the later peer bound separately.",
 "Native, host, provider-original, refs, activation, producer, old-review and old-census operations remain zero.");
 return JSON.stringify({schema:"p196-independent-middle-reflected-carry-branch-review-v1",status:"PASS_SOURCE_API_MATH_ONLY",checks_passed:checks.length,findings_count:findings.length,candidate:{packet:U.pin(I.packet),source:U.pin(S),audit:U.pin(A),metadata:U.pin(I.metadata)},checks,findings,complete_public_header:g.header,complete_literal_audit:A,all_evidence:evidence,reused_reviews:{threshold259:U.pin(I.threshold_review),full7_191:U.pin(I.supplier_review)},author_history:JSON.parse(I.author_history),reviewer_history:I.reviewer_history.concat([{"kind":"pre-execution reviewer input-schema correction","original_checker":{"bytes":25853,"sha256":"4bfe613e78512ab74a6ec6dfc4c5e5ccc00c418674f0eb7c9adcaed8da10cfe7","git_blob":"a986349dc5a6bf7a7277d74c4ae1314f83735d69"},"description":"Author e/d records are scalar arrays, not source strings. The independent checker binds their fixed prefixes and hashes actual private bodies against provenance; no source changed and the earlier checker was not executed."},{"kind":"reviewer-only JavaScript name collision","failure":{"checker":{"bytes":26383,"sha256":"77f2de3922357fdaf88588def04f690c4371335b1823126653eff8f5e23ef630","git_blob":"b391fc608e4b9face17e520a11ae17d098ed6684"},"input":{"bytes":696061,"sha256":"0ee947549467634c2b6dd1dfef81f1806d4a327ac9141d0f2cbaf09ad772d35e","git_blob":"0932e232ff0c074af90bd7b5825e32f8da6caab7"},"error":"SyntaxError: Identifier 'A' has already been declared","stack":"SyntaxError: Identifier 'A' has already been declared\n    at new Function (<anonymous>)\n    at exec_main.mjs:8:13"},"resolution":"Rename the local affine-constant constructor from A to affine so it does not collide with the audit-text variable. No Lean source or inputs changed."},{"kind":"reviewer-only completion of affine rename","failure":{"checker":{"bytes":27176,"sha256":"9a200eaf84c24d2964b05df14ebd8fc61e455237bbe777aa17d8ee0c721b6a91","git_blob":"1145ac323055afc4b8b2ad99d15e325676c7468d"},"input":{"bytes":696061,"sha256":"0ee947549467634c2b6dd1dfef81f1806d4a327ac9141d0f2cbaf09ad772d35e","git_blob":"0932e232ff0c074af90bd7b5825e32f8da6caab7"},"error":"TypeError: string \"import P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture\nopen DecimalDigits FoldedDecimal DecimalZer<...>\" is not a function","stack":"TypeError: string \"import P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture\nopen DecimalDigits FoldedDecimal DecimalZer<...>\" is not a function\n    at Array.map (<anonymous>)\n    at reviewMiddleBackBranch (eval at <anonymous> (exec_main.mjs:7:13), <anonymous>:157:17)\n    at exec_main.mjs:7:63"},"resolution":"Update the remaining dp.map(A) function reference to dp.map(affine). All checked source and input bytes remain exact."}]),actions:{native:0,host:0,provider_original:0,refs:0,activation:0,author_builder:0,old_review_suites:0,old_census:0}},null,2)+"\n";
}
