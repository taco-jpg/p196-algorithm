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

  function auditSig(a,name){
    const p=a.indexOf("example : ∀");if(p<0)return signature(a,"",true);
    const e=a.lastIndexOf(" := @");if(e<0)throw Error("Missing direct audit application");
    const q=a.slice(p+"example : ∀".length,e),pair=X.split(q,",");
    return signature("theorem "+name+" "+pair[0]+" : "+pair[1]+" := by\n",name);
  }
  function compact(s){return s.replace(/\s+/g,"");}
  function same(a,b){return compact(a)===compact(b);}
  function exactReplace(s,a,b){if(s.split(a).length!==2)throw Error("Nonunique replacement");return s.replace(a,b);}
  function disjunctions(s){const out=[];for(;;){try{const p=X.split(s,"∨");out.push(X.strip(p[0]));s=p[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}}}
  function arrowApply(s,n){for(let i=0;i<n;i++)s=X.split(s,"→")[1];return X.strip(s);}

function reviewSelectedExitShape(I){
  const checks=[],findings=[];
  function ck(name,ok,detail){if(!ok)throw Error(name+(detail?": "+JSON.stringify(detail):""));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
  function eq(name,a,b){ck(name,a===b,{actual:typeof a==="string"&&a.length>200?U.pin(a):a,expected:typeof b==="string"&&b.length>200?U.pin(b):b});}
  function norm(name,a,b){ck(name,same(a,b));}
  function pin(name,raw,expected){eq(name,U.pin(raw).git_blob,expected);}
  const S=I.source,A=I.audit,M=JSON.parse(I.metadata),D=JSON.parse(I.delta),B=JSON.parse(I.baseline_input),
    R=JSON.parse(I.shape_review),UR=JSON.parse(I.upper_review),P=JSON.parse(I.packet);
  const name="actual196_older_third_selected_exit_ports",g=signature(S,name),ga=auditSig(A,name),
    parentName="actual196_older_third_group3_matched_nine_exit",pg=signature(B.rich,parentName),pa=auditSig(B.rich_audit,parentName);
  pin("candidate source immutable",S,"81866591d0246be80f07cb75f779c91c39e1ab3e");
  pin("candidate audit immutable",A,"91cd2066698eae8f93a6aee6c3f9c4e3fc00a2cf");
  pin("source delta immutable",I.delta,"3ad9756134d9c910f78998a02c9ed9ab2bea8d61");
  pin("metadata immutable",I.metadata,"48622314c71033d89855ea3bac7a24268fc3d116");
  pin("candidate packet immutable",I.packet,"7576e122f2c2b81e25c9bc671f548a7335588ff1");
  pin("baseline complete input immutable",I.baseline_input,"30edc9823def9ef3230b1e05e8a11a73c5894f26");
  pin("earlier shape review immutable",I.shape_review,"7908949acb75591e5ce7a41eedbad677fda02c41");
  pin("earlier shape reproduction immutable",I.shape_reproduction,"1281de3578d35484cbaa727002e6d65598cd9901");
  pin("upper-bound review immutable",I.upper_review,"fb9d419693ae7a8ed76f0503b657772c49d32511");
  pin("upper-bound reproduction immutable",I.upper_reproduction,"5f38f70e6ab72a9183af8755e18ff3d4077007db");
  pin("Foundation exact authority",I.foundation,"8a865176625283648a8a20dd2411ed77670eb0a2");
  pin("public canonical uniqueness authority",I.prefix_authority,"bddb63494cb05566e4013ecc37bb0ad00c35c7d6");
  for(const [key,p] of Object.entries(B.pins))if(typeof B[key]==="string")eq("bound complete supplier "+key,JSON.stringify(U.pin(B[key])),JSON.stringify(p));
  eq("source packet pin",JSON.stringify(P.source),JSON.stringify(U.pin(S)));
  eq("audit packet pin",JSON.stringify(P.audit),JSON.stringify(U.pin(A)));
  eq("one public endpoint",M.endpoints.length,1);
  eq("public arity",binders(g.header,name).length,24);
  eq("original caller names",JSON.stringify(binders(g.header,name).map(x=>x.name)),JSON.stringify(["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]));
  eq("whole original domain literal",g.binders,pg.binders);
  norm("audit all24 domain",ga.binders,g.binders);
  norm("metadata complete actual type",M.endpoints[0].complete_type,"∀ "+g.binders.trim()+", "+g.result);
  eq("metadata no stale full_type",Object.hasOwn(M.endpoints[0],"full_type"),false);
  eq("public imports exact",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1])),JSON.stringify(["P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit","P196.Direct196Nongrowth.ActualPrecenterFirstHitBounds","P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111"]));
  ck("explicit DecimalZeroGap and FullProfiledFrontier scope",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&S.includes("open Direct196Nongrowth.FullProfiledFrontier"));
  ck("no sorry/admit/unsafe/native_decide",!/\b(?:sorry|admit|unsafe|native_decide)\b/.test(S));
  ck("no axiom declaration or bare by_contra",!/^axiom /m.test(S)&&!S.includes("by_contra "));
  const sr=X.split(g.result,"∧"),ar=X.split(ga.result,"∧");
  norm("complete richR3 parent source retained",X.strip(sr[0]),pg.result);
  norm("complete richR3 parent literal audit retained",X.strip(ar[0]),pa.result);
  norm("whole added source/audit conclusion literal",sr[1],ar[1]);
  const oldSource=exactReplace(exactReplace(S,D.proof.after,D.proof.before),D.statement.after,D.statement.before);
  const oldAudit=exactReplace(A,D.statement.after,D.statement.before);
  eq("whole source inverse to earlier e258",JSON.stringify(U.pin(oldSource)),JSON.stringify(D.source_before));
  eq("whole audit inverse to earlier e258",JSON.stringify(U.pin(oldAudit)),JSON.stringify(D.audit_before));
  eq("whole source forward exact",exactReplace(exactReplace(oldSource,D.statement.before,D.statement.after),D.proof.before,D.proof.after),S);
  eq("whole audit forward exact",exactReplace(oldAudit,D.statement.before,D.statement.after),A);
  eq("old24 domain unchanged by shape addition",signature(oldSource,name).binders,g.binders);
  for(const helper of ["OriginalExitPorts","RefinedExitPorts","refine_exit_ports","retained_third_six_f_prefix"])
    eq("shape addition retains helper "+helper,block(S,helper),block(oldSource,helper));
  eq("copied table helper body literal to reviewed227",block(S,"retained_third_six_f_prefix"),block(B.shape,"retained_third_six_f_prefix"));
  eq("reviewed table body not rerun",R.checks_passed,227);
  ck("earlier table peer source agrees",JSON.stringify(R).includes(U.pin(B.shape).git_blob));
  ck("richR3 history qualifier retained",R.parent_review_qualification.includes("standalone peer locator"));
  const proof=S.slice(S.indexOf("theorem "+name)+g.header.length);
  eq("single direct parent call",proof.split("ActualElevenOlderThirdGroupThreeMatchedNineExit."+parentName).length-1,1);
  ck("all24 actual arguments preserved",proof.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
  const oldSig=signature(oldSource,name),oldProof=oldSource.slice(oldSource.indexOf("theorem "+name)+oldSig.header.length);
  eq("proof inverse changes only advertised moved region",exactReplace(proof,D.proof.after,D.proof.before),oldProof);
  ck("parent first-conjunct retained explicitly",proof.includes("refine ⟨hOld, ?_⟩"));
  eq("same17 parent projection",X.project(pg.result,Array(17).fill(1)),R.parent17_projection);
  ck("proof uses exact17 projection",proof.includes("have hTwo := hOld"+".1".repeat(17)+"\n"));
  const clock=X.split(R.parent17_projection,"∧")[0],clockFields=chain(clock);
  norm("retained clock parent projection",clockFields[0],R.retained_clock_fields.reduceRight((v,x,i)=>i===R.retained_clock_fields.length-1?x:x+" ∧ "+v,""));
  for(const [name,index,expected] of [["hUB",9,"U=B"],["hAPrefix",1,"wordPrefix(columnSum a V)5=[9,16,11,9,r+7]"]])
    norm("retained clock field "+name,R.retained_clock_fields[index],expected);
  norm("retained CB equality",R.retained_CB_fields[3],"B=C");
  for(const [index,expected] of [[0,"Canonical(orbit196(t-6))j J"],[1,"Canonical(orbit196(t-7))k K"],[2,"J=C"],[3,"K=J"]])norm("original same rows "+index,R.retained_rows[index],expected);
  for(const [index,expected] of [[0,"Canonical(orbit196(t-8))m N"],[1,"K=N+1"],[2,"L=N+4"],[3,"13≤N"]])norm("original M field "+index,R.retained_M_record[index],expected);
  norm("original W canonical",R.retained_W_record[0],"Canonical(orbit196(t-11))w Q");
  const localBindings=[["hjCan","hRows.1"],["hkCan","hRows.2.1"],["hmCan","hM.1"],["hKN","hM.2.1"],["hLN","hM.2.2.1"],["hN13","hM.2.2.2.1"],["hJC","hRows.2.2.1"],["hKJ","hRows.2.2.2.1"]];
  for(const [n,e] of localBindings)ck("literal witness projection "+n,proof.includes("have "+n+" := "+e));
  for(const n of ["hJN","hCN","hBN","hUN"])ck("same widths derived "+n,proof.includes("have "+n+" : "+({hJN:"J",hCN:"C",hBN:"B",hUN:"U"}[n])+"=N+1 := by omega"));
  ck("same existing rows returned",proof.includes("refine ⟨j,k,m,w,J,K,N,Q,hjCan,hkCan,hmCan,hWRecord.1,\n    hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩"));
  ck("r6 and D5 remain conclusion-side",!g.binders.includes("hD5")&&!g.binders.includes("hThird")&&proof.includes("intro hr6 hD5 hThird"));
  ck("group3 and F6 remain conclusion-side",proof.includes("intro hM11 hGroup hF6")&&!g.binders.includes("hF6"));
  ck("same detailed stop extracted",proof.includes("obtain ⟨matchedStop, hMatchedRich, hMatchedMid⟩ := hDetailed"));
  const dbody=X.split(R.existing_detailed_stop,",")[1],rich=X.split(dbody,"∧")[0],mid=X.split(dbody,"∧")[1];
  norm("original midpoint exact",mid,"2*matchedStop≤N");
  const rc=chain(rich),hist=X.project(rich,[2,2,2,1]),ports=X.project(rich,[2,2,2,2,2,1]);
  ck("earlier nine list names remain matched",hist.includes("matchedStop")&&hist.includes("columnSum f U"));
  const originalDef=block(S,"OriginalExitPorts").split(":=")[1].trim(),refinedDef=block(S,"RefinedExitPorts").split(":=")[1].trim();
  const origCases=disjunctions(originalDef),newCases=disjunctions(refinedDef);
  eq("original eight port families",origCases.length,8);eq("refined eight port families",newCases.length,8);
  for(let i=0;i<8;i++)if(i!==6)eq("unmodified port arm "+(i+1),origCases[i],newCases[i]);
  norm("seventh original exact",origCases[6],"K=6 ∧ J=14 ∧ C=8 ∧ B=17+bc ∧ F=14+2*bc+bb ∧ lk=0 ∧ lj=1 ∧ lc=0 ∧ lb=1 ∧ bk=1 ∧ bj=0");
  norm("seventh refined exact",newCases[6],"K=6 ∧ J=14 ∧ C=8 ∧ B=17 ∧ F=14 ∧ lk=0 ∧ lj=1 ∧ lc=0 ∧ lb=1 ∧ bk=1 ∧ bj=0 ∧ bc=0 ∧ bb=0");
  const portMap={K:"(columnSum k K matchedStop)",J:"(columnSum j J matchedStop)",C:"(columnSum c C matchedStop)",B:"(columnSum b B matchedStop)",F:"(columnSum f U matchedStop)",lk:"(carry (columnSum k K) (matchedStop+1))",lj:"(carry (columnSum j J) (matchedStop+1))",lc:"(carry (columnSum c C) (matchedStop+1))",lb:"(carry (columnSum b B) (matchedStop+1))",bk:"(backCarry (columnSum k K) (N+1) (matchedStop+1))",bj:"(backCarry (columnSum j J) (N+1) (matchedStop+1))",bc:"(backCarry (columnSum c C) (N+1) (matchedStop+1))",bb:"(backCarry (columnSum b B) (N+1) (matchedStop+1))"};
  ck("original port application parentheses exactly40",([...ports.matchAll(/\(columnSum [kjcbf] [KJCBU]\) matchedStop/g)]).length===40);
  norm("actual original ports whole literal",ports.replace(/\(columnSum ([kjcbf]) ([KJCBU])\) matchedStop/g,"columnSum $1 $2 matchedStop"),X.subst(originalDef,portMap));
  const phelp=block(S,"refine_exit_ports");
  ck("seventh Nat coefficient argument",phelp.includes("have hBC : bc = 0 := by omega")&&phelp.includes("have hBB : bb = 0 := by omega"));
  ck("port helper uses only rows plus F bound",signature(phelp.replace("private theorem","theorem"),"refine_exit_ports").binders.includes("(hBound : F < 15)"));
  ck("Nat nonnegative coefficient proof",14+2*1+0>=15&&14+2*0+1>=15);
  ck("zero pair satisfies bound",14+2*0+0<15);
  ck("old seven branches passed literally",phelp.includes("exact Or.inl h1")&&phelp.includes("Or.inr h8"));
  const hfblock=block(I.foundation,"canonical_admissible");
  ck("canonical admissibility is public",hfblock.startsWith("theorem canonical_admissible"));
  ck("canonical admissibility complete output",hfblock.includes("Admissible L (columnSum d L)"));
  ck("actual F admissibility call exact",proof.includes("NormalizationBridge.canonical_admissible\n    (orbit 196 (t-3)) f U hf"));
  ck("six prefix exposes retained five plus hF6",proof.includes("simp only [h0.1, h1.1, h2.1, h3.1, h4.1, hF6]"));
  ck("new earlier interval includes index6",D.statement.after.includes("∀ i, 6≤i → i<matchedStop"));
  ck("index6 uses retained actual frame",proof.includes("exact hSixFrame.2.2.2.2.1"));
  ck("strictly later index uses same stop history",proof.includes("exact (hMatchedRich.2.2.2.1 i (by omega) hBefore).2.2.2.2"));
  ck("no new witness for stop",proof.includes("refine ⟨matchedStop,hMatchedRich,hMatchedMid,hfAdm,hPrefixSix,\n    hBeforeF,hRoomF,?_⟩"));
  ck("selected-run introduced after new shape",proof.indexOf("intro hCut runWidth terminal start hRun")>proof.indexOf("hBeforeF,hRoomF,?_⟩"));
  ck("strict F room derives from existing inclusive midpoint",proof.includes("have hRoomF : 2*matchedStop<U := by omega"));
  const upper=signature(B.bound,"actual_precenter_six_exit_lt_fifteen"),ub=binders(upper.header,"actual_precenter_six_exit_lt_fifteen");
  eq("actual selected upper supplier arity",ub.length,19);
  eq("upper reviewed81",UR.checks_count,81);
  ck("public upper supplier available",!B.bound.includes("private theorem actual_precenter_six_exit_lt_fifteen"));
  const call=proof.slice(proof.indexOf("ActualPrecenterFirstHitBounds.actual_precenter_six_exit_lt_fifteen")+"ActualPrecenterFirstHitBounds.actual_precenter_six_exit_lt_fifteen".length,proof.indexOf("  have hPorts :=")).trim();
  const actualArgs=words(call),expectedArgs=["t","U","runWidth","matchedStop","f","terminal","start","ht","hf","hRun","hCut","(by omega)","h0.1","h1.1","h2.1","h3.1","(Or.inr h4.1)","hF6","hBeforeF"];
  eq("upper19 exact actual application",JSON.stringify(actualArgs),JSON.stringify(expectedArgs));
  const upMap={t:"t",W:"U",L:"runWidth",cut:"matchedStop",f:"f",d:"terminal",s:"start"};
  const applied=ub.map(x=>({formal:x.name,type:X.subst(x.type,upMap)}));
  for(const [index,expected] of [[7,"3≤t"],[8,"Canonical(orbit196(t-3))f U"],[9,"FullProfiledRun(t+6)runWidth3 terminal start"],[10,"13≤matchedStop"],[11,"2*matchedStop<U"],[17,"columnSum f U5=6"],[18,"∀i,6≤i→i<matchedStop→columnSum f U i=9"]])norm("upper supplied premise "+index,applied[index].type,expected);
  const width=block(I.foundation,"numeric196_width_bounds");
  ck("numeric width supplier exact public",width.startsWith("theorem numeric196_width_bounds"));
  ck("numeric width upper",compact(width).includes("2*W≤K+7"));
  const ccols=block(I.prefix_authority,"canonical_columns_agree");
  ck("canonical width uniqueness public",ccols.startsWith("theorem canonical_columns_agree"));
  ck("canonical width equality field",ccols.includes("L = W")||ccols.includes("L = K"));
  ck("numeric current width transport literal",proof.includes("(DecimalPrefixObstruction.canonical_columns_agree\n      (orbit 196 t) d z L D hd hz).1"));
  ck("time lower bound follows minimal L17",2*(13+4)-7>=3);
  ck("selected bound result is conditional",sr[1].includes("13≤matchedStop")&&sr[1].includes("FullProfiledRun (t+6) runWidth 3 terminal start"));
  ck("port helper actual width stays N+1",proof.includes("hMatchedRich.2.2.2.2.2.1 hBound"));
  ck("full refined actual ports present",compact(sr[1]).includes(compact(X.subst(refinedDef,portMap))));
  ck("source and audit explicit axiom listings",S.includes("#print axioms "+name)&&A.includes("#print axioms P196.Direct196Nongrowth.ActualElevenOlderThirdSelectedExitPorts."+name));
  findings.push(
    "SOURCE_ONLY_UNCOMPILED: this review checks source/API/type and bounded composition; no Lean execution or kernel acceptance is asserted.",
    "All24 original caller premises and the complete richR3 parent result remain unchanged.",
    "The new shape fields concern the SAME existing j/k/m/w rows and SAME matchedStop witness.",
    "Admissibility is supplied by public canonical_admissible on the original F representation.",
    "The six-column F prefix is the existing five-column retained table consequence plus the existing F5=6 guard.",
    "The complete earlier-nine interval includes index6 from the same physical frame and all later indices from the existing stop history.",
    "Strict F room follows from 2*matchedStop≤N and U=N+1, retaining center equality in N.",
    "The selected FullProfiledRun and cut≥13 assumptions remain conclusion-side and guard only the original bound/port refinement.",
    "This also reviews the previously pending e258 scalar port refinement; no earlier independent approval of e258 is assumed.",
    "Seven port families are literal; only K6/J14/C8 is sharpened by F<15 to B17/F14/backC0/backB0.",
    "The scalar sharpening uses Nat nonnegativity, not a carry census or any new bit assumption.",
    "The exact public selected upper-bound theorem takes19 arguments, all supplied on the SAME F and matchedStop.",
    "The old seventeen-projection, retained table/helper and stop-history authority are reused from the227 review without replay.",
    "The upper-bound81 report is reused without replay of its precenter proof.",
    "All added source/audit statements agree literally after preserving the expanded parent audit; metadata carries the current complete type.",
    "The exact shape source/audit inverse retains the historical pending labels and previously frozen author history.",
    "The current richR3 source is fully bound; its separately unavailable standalone peer is not promoted to an admission.",
    "No producer, graph, census, native, host, provider-original, ref or activation operation was performed."
  );
  return JSON.stringify({schema:"p196-independent-selected-exit-shape-review-v1",status:"PASS_SOURCE_API_COMPOSITION_ONLY",checks_passed:checks.length,findings_count:findings.length,candidate:{source:U.pin(S),audit:U.pin(A),metadata:U.pin(I.metadata),packet:U.pin(I.packet)},checks,findings,complete_public_header:g.header,complete_literal_audit:A,original24_domain:g.binders,source_delta:D,same_witness_types:{rows:R.retained_rows,M:R.retained_M_record,W:R.retained_W_record,detailed_stop:R.existing_detailed_stop},actual_upper_application:{complete_header:upper.header,arguments:actualArgs,instantiated_premises:applied},refined_port_families:newCases,peer_bindings:{shape227:U.pin(I.shape_review),upper81:U.pin(I.upper_review)},reused_parent_qualification:R.parent_review_qualification,reviewer_history:I.reviewer_history.concat([{"kind":"pre-execution reviewer correction","original_checker":{"bytes":27617,"sha256":"bc63f6f4abd27758e2ef5c79d5c43443b8a9087657804def7c75b9465378ea1a","git_blob":"598d0338761dd8c7d7be96b63c67b06b819072ba"},"current_checker":{"bytes":27620,"sha256":"01cee31ed8e5c5e936a6ce68620c74ca02e7aea19d40129881e470833928b607","git_blob":"52c56b1f2170e34c7367e9c2528f9b2c45f1bb1a"},"description":"Use token-preserving whitespace normalization for the exact Foundation width inequality. No source changed; the earlier checker was saved but not executed."},{"kind":"reviewer-only parser correction","failure":{"checker":{"bytes":27620,"sha256":"01cee31ed8e5c5e936a6ce68620c74ca02e7aea19d40129881e470833928b607","git_blob":"52c56b1f2170e34c7367e9c2528f9b2c45f1bb1a"},"input":{"bytes":1309900,"sha256":"7da913a3443c6f95544b3217b50c6db398d239c9f7c9c323f3077df3390732af","git_blob":"95b41b3e65703085c540dcb9c57934e1931eecb2"},"error":"Error: Missing universal audit","stack":"Error: Missing universal audit\n    at auditSig (eval at <anonymous> (exec_main.mjs:8:18), <anonymous>:69:51)\n    at reviewSelectedExitShape (eval at <anonymous> (exec_main.mjs:8:18), <anonymous>:89:100)\n    at exec_main.mjs:8:72"},"resolution":"The older richR3 audit uses explicit example binders and ':= by'; the new audit uses 'example : ∀' with direct application. Handle both literal forms.","source_correction":false},{"kind":"reviewer-only application-format correction","failure":{"checker":{"bytes":29009,"sha256":"16c99ea39b504b8894f980fa155ae178a198556f12b2e1315dc35e2163dd6586","git_blob":"2fd677979ef834bf6463a4a28e14e01cb297e6cb"},"input":{"bytes":1309900,"sha256":"7da913a3443c6f95544b3217b50c6db398d239c9f7c9c323f3077df3390732af","git_blob":"95b41b3e65703085c540dcb9c57934e1931eecb2"},"error":"Error: actual original ports whole literal","stack":"Error: actual original ports whole literal\n    at ck (eval at <anonymous> (exec_main.mjs:10:18), <anonymous>:82:44)\n    at norm (eval at <anonymous> (exec_main.mjs:10:18), <anonymous>:84:27)\n    at reviewSelectedExitShape (eval at <anonymous> (exec_main.mjs:10:18), <anonymous>:167:3)\n    at exec_main.mjs:10:69"},"resolution":"Normalize only '(columnSum row width) matchedStop' to 'columnSum row width matchedStop' for the imported original-port expression. This is Lean function application association, not a statement change.","source_correction":false},{"kind":"reviewer-only report-schema correction","failure":{"checker":{"bytes":30235,"sha256":"0251ff9cd67ff7d633fae7fd493d3cef17eebb1df53440010604939bc90fbda7","git_blob":"787f449827340636dbedb7580f9ccaec97d9314f"},"input":{"bytes":1309900,"sha256":"7da913a3443c6f95544b3217b50c6db398d239c9f7c9c323f3077df3390732af","git_blob":"95b41b3e65703085c540dcb9c57934e1931eecb2"},"error":"Error: upper reviewed81: {\"expected\":81}","stack":"Error: upper reviewed81: {\"expected\":81}\n    at ck (eval at <anonymous> (exec_main.mjs:8:18), <anonymous>:82:44)\n    at eq (eval at <anonymous> (exec_main.mjs:8:18), <anonymous>:83:25)\n    at reviewSelectedExitShape (eval at <anonymous> (exec_main.mjs:8:18), <anonymous>:188:3)\n    at exec_main.mjs:8:69"},"resolution":"The reused upper-bound report records checks_count=81, not checks_passed. Source and reused report bytes remain unchanged.","source_correction":false}]),operations:{native:0,host:0,provider_original:0,refs:0,activation:0,author_builder:0,old_review_replay:0,census:0}},null,2)+"\n";
}
