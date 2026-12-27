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


function reviewThresholdTenU(input) {
  const checks=[],findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n",norm=x=>x.replace(/\s+/g,"");
  function ck(name,ok,evidence=null){if(!ok)throw Error(name);checks.push({name,pass:true,evidence});}
  function eq(name,a,b){ck(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){eq(name,norm(X.strip(a)),norm(X.strip(b)));}
  function has(name,s,t){ck(name,s.includes(t),t.length>400?U.pin(t):t);}
  function once(name,s,t){eq(name,s.split(t).length-1,1);}
  function pin(name,raw,wanted){const p=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])eq(name+" "+k,p[k],wanted[k]);return p;}
  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function header(src,name){const b=block(src,name).replace(/^private theorem /,"theorem ");return X.signature(b,name);}
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  const packet=JSON.parse(input.packet.raw);pin("Whole current packet",input.packet.raw,input.packet.pin);
  eq("Fixed packet",input.packet.pin.git_blob,"438ff1265a0eeb518a16fcb3fdad9001cdc480e2");
  pin("Complete author reproduction envelope",input.author_reproduction.raw,input.author_reproduction.pin);
  eq("Ten complete artifacts",packet.files.length,10);
  eq("Exact input member set",Object.keys(input.files).sort().join("|"),packet.files.map(x=>x.path).sort().join("|"));
  for(const f of packet.files)pin("Whole "+f.path,input.files[f.path],f);
  const source=input.files["GroupThreePrecenterFuture.lean.txt"],audit=input.files["ImportedAudit.lean.txt"];
  const delta=JSON.parse(input.files["THRESHOLD_TEN_U_DELTA.json"]),meta=JSON.parse(input.files["ENDPOINTS.json"]);
  const bi=JSON.parse(input.files["BUILD_INPUTS.json"]);
  eq("Exact new source",U.pin(source).git_blob,"18c6d5fdec45daabf5da80f066d11b39e8fa706e");
  eq("Exact new audit",U.pin(audit).git_blob,"a5e15c369596ecf49e8d969c35c73b4ef5210e2e");
  for(const k of ["source","audit","metadata","packet"])pin("Baseline "+k,bi[k],bi.pins[k]);
  eq("Baseline source exact",U.pin(bi.source).git_blob,"16b6c59367f3856ccab643e6582ec4e397c7e2dc");
  eq("Baseline full3 audit exact",U.pin(bi.audit).git_blob,"723f95552c8c34789a1d7a05525afbafa90d68a5");
  for(const [k,v] of Object.entries(input.reused))pin("Reused "+k,v.raw,v.pin);
  const basePeer=JSON.parse(input.reused.precenter_report.raw),qPeer=JSON.parse(input.reused.q_report.raw);
  eq("Base1606 report",input.reused.precenter_report.pin.git_blob,"b3d2a00105867412b8d019fa4459cb246e812a38");
  eq("Base checks reused",basePeer.checks_count,1606);eq("Base findings reused",basePeer.findings_count,20);
  eq("Q81 report",input.reused.q_report.pin.git_blob,"89a68dea0107ac955092c4a2023bde5fd81aec37");
  eq("Q checks reused",qPeer.checks_count,81);eq("Q findings reused",qPeer.findings_count,15);
  const oldNames=["precenter_six_large_exit","precenter_fifteen_high_exit","precenter_six_large_exit_q_prefix"],name="precenter_six_high_exit_u_prefix";
  const oldDecl=block(bi.source,oldNames[0]),newDecl=block(source,name);
  const oldSig=X.signature(bi.source,oldNames[0]),sig=X.signature(source,name);
  for(const n of oldNames)eq("Whole old declaration "+n,block(source,n),block(bi.source,n));
  eq("Exactly four public endpoints",(source.match(/^theorem /gm)||[]).length,4);
  once("One literal inserted theorem",source,delta.source_insertion.text);
  eq("Whole source inverse",source.replace(delta.source_insertion.text,""),bi.source);
  once("One namespace insertion location",bi.source,delta.source_insertion.before);
  eq("Entire old imported audit literal prefix",audit.slice(0,bi.audit.length),bi.audit);
  eq("Exact new imported audit suffix",audit.slice(bi.audit.length),delta.audit_append);
  const expectedNames=["f","L","cut","hf","hCut","hRoom","h0","h1","h2","h3","h4","h5","hNine","hExit"];
  eq("Same fourteen argument names",U.args(sig.header,name).join("|"),expectedNames.join("|"));
  once("Single old threshold binder",oldSig.binders,"(hExit : 15 ≤ f cut)");
  eq("Only public threshold binder changes",sig.binders,oldSig.binders.replace("(hExit : 15 ≤ f cut)","(hExit : 10 ≤ f cut)"));
  const typed=binders(sig.header,name);
  const expectedTypes=[
    "Nat → Nat","Nat","Nat","Admissible L f","13 ≤ cut","2 * cut < L",
    "f 0 = 18","f 1 = 16","f 2 = 13","f 3 = 5","f 4 = 8 ∨ f 4 = 17","f 5 = 6",
    "∀ i, 6 ≤ i → i < cut → f i = 9","10 ≤ f cut"
  ];
  for(let i=0;i<14;i++)same("New domain "+typed[i].name,typed[i].type,expectedTypes[i]);
  const expectedResult="(iterPairs f L 4).1 = L + 3 ∧ Admissible (L + 3) (iterPairs f L 4).2 ∧ [(iterPairs f L 4).2 0, (iterPairs f L 4).2 1, (iterPairs f L 4).2 2, (iterPairs f L 4).2 3, (iterPairs f L 4).2 4, (iterPairs f L 4).2 5, (iterPairs f L 4).2 6, (iterPairs f L 4).2 7, (iterPairs f L 4).2 8] = [2,15,11,3,14,8,6,9,12]";
  same("Complete SAME U result",sig.result,expectedResult);
  const oldPrefix=oldDecl.slice(oldDecl.indexOf(" := by\n")+7,oldDecl.indexOf("  have hDLo9 :"));
  const newPrefix=newDecl.slice(newDecl.indexOf(" := by\n")+7,newDecl.indexOf("  have hwF :"));
  pin("Exact inherited old proof prefix",oldPrefix,delta.inherited_prefix.old);
  pin("Exact current proof prefix",newPrefix,delta.inherited_prefix.current);
  const expectedEdits=[
    {before:"  let r := nextColumns u (L + 3)\n",after:""},
    {before:"  let q := nextColumns r (L + 3)\n",after:""},
    {before:"  let s := nextColumns q (L + 3)\n",after:""},
    {before:"have hARange : 5 ≤ a cut ∧ a cut ≤ 8",after:"have hARange : 0 ≤ a cut ∧ a cut ≤ 8"},
    {before:"change 5 ≤ nextColumns f L cut ∧ nextColumns f L cut ≤ 8",after:"change 0 ≤ nextColumns f L cut ∧ nextColumns f L cut ≤ 8"},
    {before:"have hERange : 15 ≤ e cut ∧ e cut ≤ 18",after:"have hERange : 10 ≤ e cut ∧ e cut ≤ 18"},
    {before:"change 15 ≤ nextColumns a (L + 1) cut ∧ nextColumns a (L + 1) cut ≤ 18",after:"change 10 ≤ nextColumns a (L + 1) cut ∧ nextColumns a (L + 1) cut ≤ 18"},
    {before:"change 5 ≤ a cut ∧ a cut ≤ 8 at hARange",after:"change 0 ≤ a cut ∧ a cut ≤ 8 at hARange"},
    {before:"have hDRange : 5 ≤ d cut ∧ d cut ≤ 8",after:"have hDRange : 0 ≤ d cut ∧ d cut ≤ 8"},
    {before:"change 5 ≤ nextColumns e (L + 2) cut ∧ nextColumns e (L + 2) cut ≤ 8",after:"change 0 ≤ nextColumns e (L + 2) cut ∧ nextColumns e (L + 2) cut ≤ 8"}
  ];
  eq("Only three unused lets and seven range edits",JSON.stringify(delta.inherited_prefix.edits),JSON.stringify(expectedEdits));
  let derived=oldPrefix;
  for(let i=0;i<expectedEdits.length;i++){const e=expectedEdits[i];once("Exact forward edit "+i,derived,e.before);derived=derived.replace(e.before,e.after);}
  eq("Whole new prefix derived only by listed changes",derived,newPrefix);
  let reversed=newPrefix;
  for(const [i,e] of expectedEdits.slice(3).reverse().entries()){once("Exact range inverse "+i,reversed,e.after);reversed=reversed.replace(e.after,e.before);}
  const anchor="  let u := nextColumns d (L + 3)\n";
  once("Exact deleted-let restore location",reversed,anchor);
  reversed=reversed.replace(anchor,anchor+expectedEdits.slice(0,3).map(x=>x.before).join(""));
  eq("Complete inherited proof prefix inverse",reversed,oldPrefix);
  eq("Seven weakened range statements",expectedEdits.filter(e=>e.after!=="").length,7);
  eq("No later dependent r/q/s local definitions",(newDecl.match(/let [rqs] :=/g)||[]).length,0);
  for(const forbidden of ["hDLo9","hURange","hUCutBack","hUBackBand","frame_U6","frame_R6","frame_Q6"])
    ck("No later U barrier or future frame "+forbidden,!newDecl.includes(forbidden));
  const widthOld=oldDecl.slice(oldDecl.indexOf("  have hwF :"),oldDecl.indexOf("  have hwU :"));
  const widthNew=newDecl.slice(newDecl.indexOf("  have hwF :"),newDecl.indexOf("  have hSameU :"));
  eq("Four width proofs copied literally",widthNew,widthOld);
  eq("Author-held width fragment is same exact block",bi.width_block,widthNew);
  const helpers=["growing_balance","low_high","back_high","low_small","back_small","low_nines","back_nines","frame_F86","frame_F176","frame_A6","frame_E6","frame_D6"];
  const helperHeaders={};
  for(const n of helpers){eq("Local inherited helper unchanged "+n,block(source,n),block(bi.source,n));helperHeaders[n]=header(source,n).header;}
  same("Exact growing column balance",header(source,"growing_balance").result,
    "nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) = q i + q (i - 1) + carry q i + backCarry q L i");
  for(const n of ["low_high","back_high"]){
    has(n+" requires only ten",helperHeaders[n],"(hHigh : 10 ≤ q i)");
    same(n+" interior requirement",binders(helperHeaders[n],n).find(x=>x.name==="hi").type,"i < L");
  }
  for(const n of ["low_small","back_small"])has(n+" requires only upper eight",helperHeaders[n],"(hSmall : q i ≤ 8)");
  same("High forward carry is one",header(source,"low_high").result,"carry q (i + 1) = 1");
  same("High reflected carry is one",header(source,"back_high").result,"backCarry q L i = 1");
  same("Small forward carry is zero",header(source,"low_small").result,"carry q (i + 1) = 0");
  same("Small reflected carry is zero",header(source,"back_small").result,"backCarry q L i = 0");

  const boundaryCalls=[
    ["F high reflected cut","back_high f L cut hf (by omega) (by omega)"],
    ["F low at cut","have hli := hFLowBand cut (by omega) (by omega)"],
    ["F outgoing high carry","have hln := low_high f L cut hf (by omega) (by omega)"],
    ["F previous reflected carry","have hbp := hFBackBand (cut - 1) (by omega) (by omega)"],
    ["F coefficient upper bound","have hBound := hf.2.2.1 cut (by omega)"],
    ["A small reflected cut","back_small a (L + 1) cut hAdmA (by omega) hARange.2"],
    ["A low at cut","have hli := hALowBand cut (by omega) (by omega)"],
    ["A outgoing small carry","have hln := low_small a (L + 1) cut hAdmA (by omega) hARange.2"],
    ["A previous reflected carry","have hbp := hABackBand (cut - 1) (by omega) (by omega)"],
    ["E high reflected cut","back_high e (L + 2) cut hAdmE (by omega) (by omega)"],
    ["E low at cut","have hli := hELowBand cut (by omega) (by omega)"],
    ["E outgoing high carry","have hln := low_high e (L + 2) cut hAdmE (by omega) (by omega)"],
    ["E previous reflected carry","have hbp := hEBackBand (cut - 1) (by omega) (by omega)"],
    ["D small reflected cut","back_small d (L + 3) cut hAdmD (by omega) hDRange.2"]
  ];
  for(const [n,t] of boundaryCalls)has("Copied exact "+n,newPrefix,t);
  const phases=[
    {from:"F",to:"A",width:"L",start:6,coefficient:[1,0],range:[10,18],low:0,nextLow:1,back:1,previousBack:1,expectedOffset:-10,outCoefficient:[1,-10],outRange:[0,8]},
    {from:"A",to:"E",width:"L+1",start:7,coefficient:[1,-10],range:[0,8],low:1,nextLow:0,back:0,previousBack:0,expectedOffset:10,outCoefficient:[1,0],outRange:[10,18]},
    {from:"E",to:"D",width:"L+2",start:8,coefficient:[1,0],range:[10,18],low:0,nextLow:1,back:1,previousBack:1,expectedOffset:-10,outCoefficient:[1,-10],outRange:[0,8]}
  ];
  for(const p of phases){
    const offset=9+p.low+p.back-10*(p.nextLow+p.previousBack);
    eq("Analytic cut offset "+p.from+"→"+p.to,offset,p.expectedOffset);
    eq("Same original Fcut affine slope "+p.to,p.coefficient[0],p.outCoefficient[0]);
    eq("Same original Fcut affine intercept "+p.to,p.coefficient[1]+offset,p.outCoefficient[1]);
    eq("Interval lower "+p.to,p.range[0]+offset,p.outRange[0]);
    eq("Interval upper "+p.to,p.range[1]+offset,p.outRange[1]);
    ck("Natural nonnegative interval "+p.to,p.outRange[0]>=0);
    const bandNext=9+9+p.low+p.back-10*(p.low+p.back);
    eq("Uniform nine-band balance "+p.from,bandNext,9);
    ck("All cut carry bits "+p.from,[p.low,p.nextLow,p.back,p.previousBack].every(v=>v===0||v===1));
  }
  eq("Original high10 suffices for F",phases[0].range[0],10);
  eq("A upper8 is enough for both small-carry APIs",phases[0].outRange[1],8);
  eq("E lower10 suffices for both high-carry APIs",phases[1].outRange[0],10);
  eq("D upper8 suffices for reflected carry zero",phases[2].outRange[1],8);
  const inheritedBandText=[
    "have hFBackBand : ∀ i, 6 ≤ i → i ≤ cut → backCarry f L i = 1",
    "have hFLowBand : ∀ i, 6 ≤ i → i ≤ cut → carry f i = 0",
    "have hANine : ∀ i, 7 ≤ i → i < cut → a i = 9",
    "have hABackBand : ∀ i, 7 ≤ i → i ≤ cut → backCarry a (L + 1) i = 0",
    "have hALowBand : ∀ i, 7 ≤ i → i ≤ cut → carry a i = 1",
    "have hENine : ∀ i, 8 ≤ i → i < cut → e i = 9",
    "have hEBackBand : ∀ i, 8 ≤ i → i ≤ cut → backCarry e (L + 2) i = 1",
    "have hELowBand : ∀ i, 8 ≤ i → i ≤ cut → carry e i = 0",
    "have hDNine : ∀ i, 9 ≤ i → i < cut → d i = 9",
    "have hDBackBand : ∀ i, 9 ≤ i → i ≤ cut → backCarry d (L + 3) i = 0"
  ];
  inheritedBandText.forEach((t,i)=>has("Retained uniform band "+i,newPrefix,t));
  const numericRoom={cut_minimum:13,strict_width_lower:2*13+1,maximum_required_prefix_index:13,frames_room:14,previous_cut_minimum:12};
  eq("Uniform original width minimum",numericRoom.strict_width_lower,27);
  ck("All frame room14 requirements follow",numericRoom.strict_width_lower>=numericRoom.frames_room);
  ck("Reflected band target13 includes boundary cut13",numericRoom.cut_minimum>=numericRoom.maximum_required_prefix_index);
  ck("Previous cut is inside every used nine band",numericRoom.previous_cut_minimum>=9);
  for(const [n,boundary,growth] of [["frame_F86",1,1],["frame_F176",1,1],["frame_A6",0,1],["frame_E6",1,1],["frame_D6",0,0]]){
    const h=header(source,n),bs=binders(h.header,n);
    same("Exact frame boundary "+n,bs.find(x=>x.name==="hBoundary").type,"backCarry q L 13 = "+boundary);
    same("Exact frame room "+n,bs.find(x=>x.name==="hRoom").type,"14 ≤ L");
    same("Exact inherited width clock "+n,X.split(h.result,"∧")[0],"carry q L = "+growth);
  }
  for(const text of [
    "frame_F86 f L hf (by omega) hp hFBack13",
    "frame_F176 f L hf (by omega) hp hFBack13",
    "frame_A6 a (L + 1) hAdmA (by omega) hAPrefix hABack13",
    "frame_E6 e (L + 2) hAdmE (by omega) hEPrefix hEBack13",
    "frame_D6 d (L + 3) hAdmD (by omega) hDPrefix hDBack13"
  ])has("Actual inherited frame application",newPrefix,text);
  const expectedTail=
"  have hSameU : iterPairs f L 4 = (L + 3, u) := by\n"+
"    simp only [iterPairs, hwF, hwA, hwE, hwD]\n"+
"  have hUPrefix9 : [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8] = [2, 15, 11, 3, 14, 8, 6, 9, 12] := by\n"+
"    have he := congrArg (fun xs : List Nat => xs.take 9) hUPrefix\n"+
"    exact he\n"+
"  refine ⟨?_, ?_, ?_⟩\n"+
"  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameU\n"+
"  · simpa only [hSameU] using hAdmU\n"+
"  · simpa only [hSameU] using hUPrefix9";
  const actualTail=newDecl.slice(newDecl.indexOf("  have hSameU :"));
  eq("Whole new SAME-U exposure tail literal",actualTail,expectedTail);
  eq("Whole new proof consists only reviewed prefix and widths and tail",newDecl.slice(newDecl.indexOf(" := by\n")+7),newPrefix+widthNew+expectedTail);
  const states=[
    {index:0,state:"f",width:"L",growth:1,next:"a",nextWidth:"L+1"},
    {index:1,state:"a",width:"L+1",growth:1,next:"e",nextWidth:"L+2"},
    {index:2,state:"e",width:"L+2",growth:1,next:"d",nextWidth:"L+3"},
    {index:3,state:"d",width:"L+3",growth:0,next:"u",nextWidth:"L+3"}
  ];
  eq("Actual four-step width offsets",JSON.stringify([0,1,2,3,3]),JSON.stringify(states.reduce((a,p)=>a.concat(a[a.length-1]+p.growth),[0])));
  has("Same F→A definition",newPrefix,"let a := nextColumns f (L)\n");
  has("Same A→E definition",newPrefix,"let e := nextColumns a (L + 1)\n");
  has("Same E→D definition",newPrefix,"let d := nextColumns e (L + 2)\n");
  has("Same D→U definition",newPrefix,"let u := nextColumns d (L + 3)\n");
  has("U admissibility uses actual D next",newPrefix,"NormalizationBridge.admissible_next d (L + 3) hAdmD");
  const up=[2,15,11,3,14,8,6,9,12,9,9,9,9];
  has("Complete inherited U13 statement retained",newPrefix,"= [2, 15, 11, 3, 14, 8, 6, 9, 12, 9, 9, 9, 9] at hUPrefix");
  eq("Exact first nine projection",JSON.stringify(up.slice(0,9)),JSON.stringify([2,15,11,3,14,8,6,9,12]));
  const fullType="∀ "+sig.binders.trim()+",\n    "+sig.result;
  const fq="P196.Direct196Nongrowth.GroupThreePrecenterFuture."+name;
  const expectedAudit="example : "+fullType+" := @"+fq+"\n\n#print axioms "+fq+"\n\n";
  eq("Entire new full14 imported audit exact",delta.audit_append,expectedAudit);
  eq("Complete current audit exact",audit,bi.audit+expectedAudit);
  eq("Exactly four imported examples",(audit.match(/^example : /gm)||[]).length,4);
  eq("Exactly four endpoint axiom requests",(audit.match(/^#print axioms /gm)||[]).length,4);
  eq("Metadata has four full endpoints",meta.full_endpoints,4);
  eq("Three old metadata contracts literal",JSON.stringify(meta.endpoints.slice(0,3)),JSON.stringify(JSON.parse(bi.metadata).endpoints));
  eq("New complete metadata contract",meta.endpoints[3].full_type,fullType);
  eq("New full14 metadata arity",meta.endpoints[3].arguments,14);
  eq("Only correct Foundation import",source.split("\n").filter(s=>s.startsWith("import ")).join("\n"),"import P196.Foundations.LychrelDigitSums");
  has("backCarry lexical namespace available",source,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  ck("No placeholder or trust shortcut",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(newDecl+delta.audit_append));
  ck("New result makes no actual196 or terminal claim",!sig.type.includes("Canonical")&&!sig.type.includes("Palindrome")&&!sig.type.includes("FullProfiledRun"));
  findings.push(
    "The full source inverse preserves all three earlier public declarations, complete proof bodies, private helpers and imported audits literally.",
    "The fourth endpoint retains all fourteen original argument names; only hExit changes from fifteen to ten.",
    "The copied derivation is exact through actual U admissibility after precisely seven lower-bound substitutions and removal of three unused later r/q/s lets.",
    "The growing-balance equation uses outgoing low carry and the previous reflected carry on its left side. The review substitutes those exact actual carries without swapping reflected indices.",
    "Fcut in10..18 with low0/outgoing1 and reflected1 gives Acut=Fcut−10 in0..8.",
    "The A low1/outgoing0/reflected0 frame gives Ecut=Acut+10 in10..18, enough for both inherited high-carry APIs.",
    "The E low0/outgoing1/reflected1 frame gives Dcut=Ecut−10 in0..8, enough for the inherited reflected-small carry API.",
    "All three earlier uniform nine bands remain valid. Their indices and inclusive reflected boundaries are unchanged.",
    "The original cut≥13 and2cut<L provide room for every fixed frame, band target13 and previous-cut index, including cut=13 itself.",
    "Both original F4=8/17 alternatives are retained. The reviewed fixed-prefix frame proofs are reused literally rather than regenerated.",
    "Actual widths follow clocks1110 through F/A/E/D, yielding SAME iterPairs4 widthL+3 and actual U admissibility.",
    "The nine-element U prefix is a literal List.take9 projection of the inherited complete thirteen-element prefix.",
    "The old U-cut lower bound and subsequent U/R/Q/S barriers are outside the new proof; no high-U-cut fact is asserted.",
    "The full imported audit exposes exactly the new fourteen-input U contract while preserving the old three examples byte-for-byte.",
    "Base1606+20 and Q81+15 are reused; no old producer, scalar table, graph or source-review suite was executed.",
    "This is a source/API/mathematical delta verdict only. Native compilation and all imported audits remain separate; no actual196 reachability or palindrome result is claimed by this leaf."
  );
  const report={
    schema:"p196-threshold-ten-u-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    checks_passed:checks.length,findings_count:findings.length,
    candidate:{packet:U.pin(input.packet.raw),source:U.pin(source),audit:U.pin(audit),author_reproduction:input.author_reproduction.pin},
    baseline:{source:U.pin(bi.source),audit:U.pin(bi.audit)},
    complete_new_header:sig.header.trimEnd(),complete_new_audit:expectedAudit,
    public14:typed,exact_edits:expectedEdits,
    whole_source_inverse:{removed:U.pin(delta.source_insertion.text),baseline:U.pin(bi.source)},
    prefix_inverse:{old:U.pin(oldPrefix),current:U.pin(newPrefix),restored:U.pin(reversed)},
    complete_new_tail:actualTail,
    analytic_cut_transitions:phases,uniform_room:numericRoom,
    four_actual_states:states,helper_interfaces:helperHeaders,
    reused_authorities:Object.fromEntries(Object.entries(input.reused).map(([k,v])=>[k,v.pin])),
    checks,findings,reviewer_history:input.reviewer_history,
    operations:input.operations,
    qualification:"No author builder, old finite frame verification, native Lean, host process, provider intake, activation or ref action was run."
  };
  return{report:json(report)};
}
