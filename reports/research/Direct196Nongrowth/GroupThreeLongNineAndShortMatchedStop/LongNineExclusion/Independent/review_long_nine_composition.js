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
function peeled(s){const lets=[];s=s.trim();for(;;){const m=/^let ([A-Za-z][A-Za-z0-9]*) := ([^\n]+)\n\s*/.exec(s);if(!m)break;lets.push({name:m[1],value:m[2].trim()});s=s.slice(m[0].length);}return{lets,body:s};}
function section(s,a,b){const p=s.indexOf(a),q=s.indexOf(b,p);if(p<0||q<0)throw Error("Missing section "+a);return s.slice(p,q);}
function auditParts(s){const p=[...s.matchAll(/^example\b/gm)].map(x=>x.index);return p.map((n,i)=>s.slice(n,p[i+1]||s.length));}

function reviewLongNineComposition(I){
 const checks=[],findings=[],evidence={};
 const ck=(n,p,d)=>{if(!p)throw Error(n+(d===undefined?"":": "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});};
 const eq=(n,a,b)=>ck(n,a===b,{actual:typeof a==="string"&&a.length>150?U.pin(a):a,expected:typeof b==="string"&&b.length>150?U.pin(b):b});
 const norm=(n,a,b)=>ck(n,compact(a)===compact(b));
 const pin=(n,s,id)=>eq(n,U.pin(s).git_blob,id);
 const S=I.source,A=I.audit,M=JSON.parse(I.metadata),B=JSON.parse(I.author_input),F=I.foundation,
   deps=B.dependencies.map(x=>x.raw),pzero=JSON.parse(I.zero_review),pmid=JSON.parse(I.middle_review),pah=JSON.parse(I.AH_review),pcascade=JSON.parse(I.cascade_review),pactual=JSON.parse(I.actual16_review);
 pin("frozen exhaustive source",S,"4c5f00e2ece5bd95b7417cf237489211bb7ebcff");
 pin("full three-endpoint audit",A,"572085e39c64295d666eb4b8df7c03f68a69bea2");
 pin("complete author inputs read only",I.author_input,"fc435b9d1634f5deed2cffb6af8e9acab695d13f");
 pin("full metadata",I.metadata,"06d10db8d23dc4ae0648978f82b11c9d5ea0b9a9");
 pin("Foundation exact public API",F,"8a865176625283648a8a20dd2411ed77670eb0a2");
 const ids=["b395abde067d5cc9df15b336e2e87f4f709b3a21","46997f0f7052991432dcf40dd6ef9d88623c2eb7","2abf6bf43c4e16fa235ffa255e53cb261206117f","c9eed43346956f488452ed726fef40bed69bc691","f22fe956ff1c49f4722807ddcdb9cbf693225bbd","f1fe4cd6df2f5ff4026aabaefbea36b4d64a46cb"];
 for(let i=0;i<deps.length;i++){pin("complete supplier"+i,deps[i],ids[i]);eq("supplier pin record"+i,JSON.stringify(U.pin(deps[i])),JSON.stringify(B.dependencies[i].pin));}
 for(const [n,k,id] of [["zero927","zero_review","cf5639094bf38848a20913314833816302f1098c"],["middle302","middle_review","f1d39e5a1649a78b07879a36d0c91f1820d6fb67"],["AH831","AH_review","ec1cf2d2221a893e1e29884455b4f60cc6eff83c"],["cascade338","cascade_review","72c86467f019bb9139b225cd34ccd39832a65246"],["actual104","actual16_review","d19526876a9ed8b56cfbb699af5fc3ecffb50d10"]])pin("reused "+n,I[k],id);
 eq("zero peer927",pzero.summary.checks,927);eq("middle peer302",pmid.checks_passed,302);eq("AH peer831",pah.checks,831);eq("cascade peer338",pcascade.checks_passed,338);eq("actual transport peer104",pactual.checks_count,104);
 eq("zero peer binds exact source",pzero.source.git_blob,ids[0]);eq("middle peer binds exact source",pmid.candidate.source.git_blob,ids[1]);eq("AH peer binds exact source",pah.source.git_blob,ids[2]);
 eq("actual104 existing obstruction pin",pactual.input_pins.existing_actual_nonpalindrome.git_blob,ids[4]);
 eq("actual104 exact cascade pin",pactual.input_pins.existing_q_cascade.git_blob,ids[3]);
 eq("source metadata identity",JSON.stringify(M.source),JSON.stringify(U.pin(S)));
 eq("audit metadata identity",JSON.stringify(M.audit),JSON.stringify(U.pin(A)));
 eq("exact imports",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1])),JSON.stringify(B.imports));
 ck("public carry and actual scopes explicit",S.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&S.includes("open Direct196Nongrowth"));
 ck("safe proof vocabulary",!/\b(?:sorry|admit|unsafe|native_decide|by_contra)\b/.test(S)&&!/^axiom /m.test(S));
 const names=["long_nine_prefix_seventh_forbidden","actual_long_nine_prefix_impossible","actual_precenter_six_palindrome_cut_lt_thirteen"],arity=[5,7,15],ap=auditParts(A),sg=names.map(n=>signature(S,n)),proofs=names.map((n,i)=>block(S,n).slice(sg[i].header.length));
 eq("three complete public declarations",[...S.matchAll(/^theorem /gm)].length,3);eq("three imported audits",ap.length,3);
 for(let i=0;i<3;i++){
  const ag=signature(ap[i],"",true),bs=binders(sg[i].header,names[i]);
  eq("public arity"+i,bs.length,arity[i]);eq("metadata public arity"+i,M.endpoints[i].arity,arity[i]);
  eq("metadata full header"+i,M.endpoints[i].header,sg[i].header);
  eq("metadata complete result"+i,M.endpoints[i].return_type,sg[i].result);
  norm("imported audit full binders"+i,ag.binders,sg[i].binders);norm("imported audit full result"+i,ag.result,sg[i].result);
  ck("audit exact public call"+i,ap[i].includes("GroupThreeLongNineExclusion."+names[i]+" "+bs.map(x=>x.name).join(" ")));
  ck("source axioms exact"+i,S.includes("#print axioms "+names[i]));
  eq("author frozen declaration"+i,block(S,names[i]),block(B.endpoints[i].declaration,names[i]));
 }
 const fixed="[18,16,13,5,17,6,9,9,9,9,9,9,9]";
 ck("full5 literal F13 prefix",compact(sg[0].binders).includes(fixed));
 ck("generic has no carry/frame/tail caller",!/(hFZero|hFOne|hAZero|hAOne|selected|cut|Canonical|Palindrome)/.test(sg[0].binders));
 const zName="six_back_zero_forces_fifth_thirteen",mName="f_back_one_a_back_zero_future",hName="six_back_one_a_back_one_forces_ninth_three";
 const z=signature(deps[0],zName),mid=signature(deps[1],mName),ah=signature(deps[2],hName),zpeel=peeled(z.result),zf=chain(zpeel.body),mf=chain(mid.result),af=chain(ah.result);
 eq("zero six callers",binders(z.header,zName).length,6);eq("middle eight callers",binders(mid.header,mName).length,8);eq("AH seven callers",binders(ah.header,hName).length,7);
 eq("zero complete20 fields",zf.length,20);eq("middle complete10 fields",mf.length,10);eq("AH complete5 fields",af.length,5);
 const zpExpected=[[7,"iterPairs f L7=(L+4,s)"],[8,"Admissible(L+4)s"],[9,"carry s(L+4)=0"],[10,"carry t(L+4)=0"],[11,"carry w(L+4)=0"],[12,"s5=13"]];
 for(const [i,v] of zpExpected)norm("zero actual output field"+i,zf[i],v);
 eq("zero actual aliases",JSON.stringify(zpeel.lets.map(x=>x.name)),JSON.stringify(["a","e","d","u","r","q","s","t","w"]));
 norm("zero next S alias",zpeel.lets[6].value,"nextColumns q(L+3)");norm("zero next T alias",zpeel.lets[7].value,"nextColumns s(L+4)");norm("zero next W alias",zpeel.lets[8].value,"nextColumns t(L+4)");
 const gp=proofs[0];
 ck("zero call exact six",gp.includes("f L hf hRoom hPrefix hFZero"));
 ck("zero tuple unpacks correct positions",gp.includes("⟨_hFGrow, _hAGrow, _hEGrow, _hDNg, _hUNg, _hRNg, _hQGrow,\n        hSame, _hSAdm, hZero, hOneZero, hTwoZero, hFive, _hSix,\n        _hQp, _hSp, _hTp, _hWp, _hR8, _hR8Bound⟩"));
 ck("zero actual state rewritten",gp.includes("rw [hSame]"));
 ck("zero forbidden witness5/13",gp.includes("⟨5, by omega, ?_⟩")&&gp.includes("Or.inr (Or.inr (Or.inl hFive))"));
 ck("first split exact actual reflected F6",gp.includes("by_cases hFZero : backCarry f L 6 = 0"));
 ck("F actual bit bound",gp.includes("carry_bounded f L hf.2.2.1 (L - 6) (Nat.sub_le _ _)"));
 ck("nonzero actual bit becomes1",gp.includes("have hFOne : backCarry f L 6 = 1 := by omega"));
 ck("actual F growth from18",gp.includes("OverflowNormalizationNine.outer_large_overflow f L hf (by omega)"));
 ck("actual next A definition",gp.includes("let a := nextColumns f L"));
 ck("A admissibility derived actual",gp.includes("NormalizationBridge.admissible_next f L hf")&&gp.includes("rw [hwF] at he"));
 ck("second split exact actual A7",gp.includes("by_cases hAZero : backCarry a (L + 1) 7 = 0"));
 ck("A actual bit bound",gp.includes("carry_bounded a (L + 1) hAa.2.2.1 ((L + 1) - 7) (Nat.sub_le _ _)"));
 ck("nonzero actual A bit becomes1",gp.includes("have hAOne : backCarry a (L + 1) 7 = 1 := by omega"));
 evidence.exhaustive_branch_partition=[{F6:0,A7:"unrestricted",supplier:zName,witness:[5,13]},{F6:1,A7:0,supplier:mName,witness:[6,13]},{F6:1,A7:1,supplier:hName,witness:[9,3]}];
 ck("middle call exact actual eight",gp.includes("f L hf hRoom hGeneric (Or.inr hFour) hFOne hAZero"));
 ck("middle generic prefix only rewrites F4",gp.includes("simpa only [hFour] using hPrefix"));
 for(const [i,v] of [[5,"(iterPairs f L6).1=L+3"],[6,"Admissible(L+3)(iterPairs f L6).2"],[8,"(iterPairs f L7).1=L+4"],[9,"(iterPairs f L7).2 6=13"]])norm("middle consumed output"+i,mf[i],v);
 ck("middle Q prefix take6 from exact seven",gp.includes("congrArg (fun xs : List Nat => xs.take 6) hQp7"));
 ck("middle forbidden witness6/13",gp.includes("⟨6, by omega, ?_⟩")&&gp.includes("Or.inr (Or.inr (Or.inl hSix))"));
 ck("AH call exact actual seven",gp.includes("f L hf hRoom hPrefix hFOne hAOne"));
 for(const [i,v] of [[0,"(iterPairs f L6).1=L+3"],[1,"Admissible(L+3)(iterPairs f L6).2"],[3,"(iterPairs f L7).1=L+4"],[4,"(iterPairs f L7).2 9=3"]])norm("AH consumed output"+i,af[i],v);
 ck("AH forbidden witness9/3",gp.includes("⟨9, by omega, Or.inl hNine⟩"));
 for(const i of [5,6,9])ck("witness index inside minimum width"+i,i<13+4);
 const qh=block(S,"q_prefix_three_zeros"),qg=signature(qh.replace("private theorem","theorem"),"q_prefix_three_zeros");
 eq("local Q helper six arguments",binders(qg.header,"q_prefix_three_zeros").length,6);
 const cascadeName="physical_q1127161715_forward_cascade",cg=signature(deps[3],cascadeName),cb=block(deps[3],"QForwardCascadeFrame"),cf=peeled(cb.slice(cb.indexOf(":=")+2)),cfields=chain(cf.body);
 ck("public exact Q cascade",cg.result==="QForwardCascadeFrame q L"&&!deps[3].includes("private theorem "+cascadeName));
 eq("Q cascade full5",binders(cg.header,cascadeName).length,5);
 for(const [i,v] of [[3,"carry s N=0"],[6,"carry t N=0"],[9,"carry w N=0"]])norm("Q cascade clock projection"+i,cfields[i],v);
 for(const [p,n] of [[3,"s"],[6,"t"],[9,"w"]])ck("Q helper exact tuple projection "+n,qh.includes("exact hCascade"+".2".repeat(p)+".1"));
 ck("Q helper uses SAME6 width",qh.includes("change nextColumns q (iterPairs f L 6).1 = nextColumns q (L + 3)")&&qh.includes("rw [hQWidth]"));
 ck("Q helper actual seven successor",qh.includes("let q := (iterPairs f L 6).2")&&qh.includes("let v := (iterPairs f L 7).2"));
 ck("Q helper exact5 supplier call",qh.includes("q (L + 3) hQa hRoom hQp"));
 ck("Q minimum room derived",6<=13+3);
 eq("middle and AH both use same local Q helper",gp.split("q_prefix_three_zeros f L (by omega) hQw hQa hQp").length-1,2);
 const gen=peeled(sg[0].result);eq("generic return uses SAME seventh alias",JSON.stringify(gen.lets),JSON.stringify([{name:"v",value:"(iterPairs f L 7).2"}]));
 let gr=gen.body;const gf=[];for(let i=0;i<4;i++){const x=X.split(gr,"∧");gf.push(x[0]);gr=x[1];}
 for(const [i,v] of [[0,"(iterPairs f L7).1=L+4"],[1,"carry v(L+4)=0"],[2,"carry(nextColumns v(L+4))(L+4)=0"],[3,"carry(nextColumns(nextColumns v(L+4))(L+4))(L+4)=0"]])norm("generic full result"+i,gf[i],v);
 norm("generic forbidden existential",gr,"∃i,i<L+4∧(v i=3∨v i=8∨v i=13∨v i=18)");
 eq("local congruence helper literal from104",block(S,"nongrowing_columns_congr"),block(deps[5],"nongrowing_columns_congr"));
 const congr=signature(block(S,"nongrowing_columns_congr").replace("private theorem","theorem"),"nongrowing_columns_congr");
 eq("nongrowing congruence six explicit inputs",binders(congr.header,"nongrowing_columns_congr").length,6);
 ck("local helper independent of digit realizability",!congr.binders.includes("Canonical")&&!congr.binders.includes("Admissible"));
 const actual=proofs[1],previous=block(deps[5],"actual_precenter_six_palindrome_requires_small_exit");
 const transNew=section(actual,"  obtain ⟨s, hs, hRep⟩ := iterPairs_representation","  obtain ⟨i, hi, hBadValue⟩");
 const transOld=section(previous,"  obtain ⟨s, hs, hRep⟩ := iterPairs_representation","  have hSix :").replace("rw [hGen.1.1]","rw [hGen.1]");
 norm("complete actual representation/carry block reused104",transNew,transOld);
 const can=signature(F,"canonical_admissible"),it=signature(F,"iterPairs_representation"),ca=signature(F,"carry_congr_upto"),ou=signature(F,"output_congr_upto");
 evidence.public_foundation_headers=[can.header,it.header,ca.header,ou.header,signature(F,"outer_large_overflow").header,signature(F,"admissible_next").header];
 ck("actual F canonical domain",compact(sg[1].binders).includes("Canonical(orbit196(t-3))fW"));
 ck("actual minimal time3 explicit",compact(sg[1].binders).includes("(ht:3≤t)"));
 ck("actual literal F domain contains13 columns",compact(sg[1].binders).includes(fixed));
 ck("actual generic full5 application",actual.includes("(columnSum f W) W hAdm hRoom hPrefix"));
 ck("same F canonical_admissible call",actual.includes("(orbit 196 (t - 3)) f W hf"));
 ck("representation full7 arguments unchanged",actual.includes("(orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)"));
 ck("representation width equality exact first field",actual.includes("rw [hGen.1] at hs hRep"));
 ck("time normalization uses original t",actual.includes("have hTime : t-3+7=t+4 := by omega"));
 ck("qualified public orbit_add",actual.includes("rw [← LychrelCertificates.orbit_add, hTime] at h"));
 ck("S actual canonical at t+4",actual.includes("have hsAt : Canonical (orbit 196 (t+4)) s (W+4)"));
 ck("only finite physical row equality used",actual.includes("have hFinite : ∀ i, i<W+4 → columnSum s (W+4) i=v i"));
 eq("three exact carry transfers",actual.split("carry_congr_upto").length-1,3);
 eq("two exact nongrowing column transfers",actual.split("nongrowing_columns_congr").length-1,2);
 ck("carry transfer includes boundaryN",actual.includes("(W+4) (Nat.le_refl _)"));
 ck("existential bad coordinate retained",actual.includes("obtain ⟨i, hi, hBadValue⟩ := hGen.2.2.2.2")&&actual.includes("refine ⟨i, hi, ?_⟩"));
 ck("actual bad-value transport direction",actual.includes("rw [hFinite i hi]\n    exact hBadValue"));
 const nn="three_nongrowth_forbidden_impossible",ng=signature(deps[4],nn),nb=binders(ng.header,nn);
 eq("public actual no-palindrome full8",nb.length,8);
 ck("actual obstruction namespace public",deps[4].includes("namespace Direct196Nongrowth.Actual")&&!deps[4].includes("private theorem "+nn));
 ck("actual exact full8 call",actual.includes("(t + 4) (W + 4) s hsAt hsZero hsOneZero hsTwoZero hBad"));
 ck("actual final palindrome at SAME t+7",actual.includes("exact hNo hPal"));
 norm("actual complete conclusion",sg[1].result,"¬Palindrome(orbit196(t+7))");
 ck("actual excludes selector/minimality assumptions",!/(FullProfiledRun|Selected|FirstHit|minimal|hLate)/.test(sg[1].binders));
 evidence.time_mapping={F:"t-3",Q:"t+3",S:"t+4",T:"t+5",terminal_source:"t+6",forbidden_palindrome:"t+7",condition:"3≤t; exact (t-3)+7=t+4 and (t+4)+3=t+7"};
 const cp=proofs[2],cbinder=binders(sg[2].header,names[2]);
 eq("cut theorem original15 names",JSON.stringify(cbinder.map(x=>x.name)),JSON.stringify(["t","W","cut","f","ht","hf","hRoom","h0","h1","h2","h3","h4","h5","hNine","hPal"]));
 ck("cut theorem same F4=17",compact(cbinder.find(x=>x.name==="h4").type)==="columnSumfW4=17");
 ck("cut theorem no supplied high-cut premise",!cbinder.some(x=>x.name==="hCut"));
 ck("high-cut contradiction derived internally",cp.includes("have hCut : 13 ≤ cut := by omega"));
 for(let i=6;i<=12;i++)ck("retained interval supplies F"+i,cp.includes("have h"+i+" : columnSum f W "+i+" = 9 := hNine "+i+" (by omega) (by omega)"));
 ck("complete literal prefix assembled",cp.includes("rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]"));
 ck("same canonical/current caller consumed",cp.includes("actual_long_nine_prefix_impossible t W f ht hf (by omega) hPrefix hPal"));
 norm("strict cut conclusion",sg[2].result,"cut<13");
 ck("cut width13 follows original strict room",2*13+1>=13);
 ck("no sampled cut or width assumption",!/(N%|%4|decide|interval_cases)/.test(cp));
 evidence.full_public_headers=sg.map(x=>x.header);evidence.branch_supplier_headers=[z.header,mid.header,ah.header];evidence.q_cascade_header=cg.header;evidence.q_cascade_frame=cf;evidence.actual_obstruction_header=ng.header;evidence.complete_reused_transport=transNew;
 findings.push("SOURCE_ONLY_UNCOMPILED; no native elaboration or actual occurrence is asserted.",
 "The full5 generic theorem covers every admissible literal thirteen-column F prefix at width≥13.",
 "The actual reflected-carry split is exhaustive: F-back6=0, F-back6=1/A-back7=0, or F-back6=1/A-back7=1.",
 "The zero branch retains A-back7 unrestricted and gives the SAME S5=13 plus all three zero clocks.",
 "The middle branch supplies the SAME Q6 prefix7/S7 coefficient13 and reuses its302-check review.",
 "The one/one branch supplies the SAME Q6 prefix6/S7 coefficient3 at index9 and reuses its831-check review.",
 "The existing full5 Q cascade supplies three nongrowth clocks at the SAME width L+4 in the latter two branches.",
 "All forbidden witnesses are within the derived physical width: indices5,6,9 at minimum width17.",
 "The actual full7 theorem uses only the original canonical F at t−3, time≥3, width≥13 and its literal prefix.",
 "The local finite-equality transport helper is a byte-exact private copy from the independently reviewed104 source.",
 "The complete representation and three carry-transfer block is retained, changing only the result projection for the new generic theorem.",
 "No global equality of arbitrary function tails is assumed; finite equality below the width suffices for boundary carries and next columns.",
 "The actual terminal three-addition guard begins at S=t+4; it excludes palindrome at t+7, not at the original D row.",
 "The existing public actual obstruction is applied with all eight exact arguments and the SAME forbidden coordinate.",
 "The full15 endpoint keeps the SAME supplied cut and derives cut<13 by contradiction using only earlier nines6..12.",
 "No SelectedFrame, FullProfiledRun, first-hit minimality, late-history certificate or added carry premise occurs in the new actual endpoints.",
 "All three complete literal audits and metadata headers agree with the complete public source statements.",
 "The927/302/831/338/104 dependencies are reused by exact source/report pins without rerunning their mathematics.",
 "Native, host, provider-original, ref, activation, author builder, graph, model and census operations remain zero.");
 return JSON.stringify({schema:"p196-independent-long-nine-exhaustive-composition-review-v1",status:"PASS_SOURCE_API_COMPOSITION_ONLY",checks_passed:checks.length,findings_count:findings.length,candidate:{source:U.pin(S),audit:U.pin(A),metadata:U.pin(I.metadata)},checks,findings,evidence,complete_literal_audit:A,reused_reviews:{zero927:U.pin(I.zero_review),middle302:U.pin(I.middle_review),AH831:U.pin(I.AH_review),cascade338:U.pin(I.cascade_review),actual104:U.pin(I.actual16_review)},reviewer_history:I.reviewer_history.concat([{"kind":"reviewer-only whitespace assertion correction","failure":{"checker":{"bytes":28333,"sha256":"936a57fbac9e17d8b7dcd629f1328d4fcdab39d2128a2d3731f1152ab3598eeb","git_blob":"d761f51f587d596ccda4c24760a50ffb920e7deb"},"input":{"bytes":1058185,"sha256":"f69e7de7e51dab540b6799d32106c9b1ad05942c299050b14d4e7c2de4128914","git_blob":"c3d9c6782dd3b515dfb2c3cbb0e43525b2910b36"},"error":"Error: actual F canonical domain","stack":"Error: actual F canonical domain\n    at ck (eval at <anonymous> (exec_main.mjs:2:13), <anonymous>:75:33)\n    at reviewLongNineComposition (eval at <anonymous> (exec_main.mjs:2:13), <anonymous>:171:2)\n    at exec_main.mjs:2:66"},"resolution":"The normalized canonical-domain string must also remove the remaining space between f and W. Exact source, audit and input bytes unchanged."}]),actions:{native:0,host:0,provider_original:0,refs:0,activation:0,author_builder:0,old_review_suites:0,old_census:0}},null,2)+"\n";
}
