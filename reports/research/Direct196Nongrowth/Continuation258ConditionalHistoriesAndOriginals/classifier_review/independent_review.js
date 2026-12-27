const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);

return function review(P,raw){
 const checks=[];const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>H.textPin(s),p=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),eqpin=(a,b)=>!!a&&!!b&&same(p(a),p(b));
 const ck=(name,ok,evidence)=>{if(!ok)throw Error(name);const r={name,passed:true};if(evidence!==undefined)r.evidence=evidence;checks.push(r);};
 const norm=s=>s.replace(/\s+/g,"");
 ck("Exact genuine complete repair packet",pin(raw).git_blob==="114623943d8f661fd08cb19998bf2fad9de6a06b",pin(raw));
 ck("Independent reviewer is distinct from repair author",P.author==="direct196_frontier; Root334 owns repair coordination");
 const F=P.files;
 ck("All thirteen exact proposal files retained",Object.keys(F).length===13);
 for(const[path,f]of Object.entries(F))ck("Exact complete proposal file: "+path,eqpin(pin(f.content),f),p(f));
 const I=JSON.parse(F["INPUTS.json"].content),C=I.files,source=F["SOURCE.lean.txt"].content,audit=F["ImportedAudit.lean.txt"].content,old=C["history/Original.lean.txt"].content,donor=C["context/ReviewedPreimage.lean.txt"].content,foundation=C["context/Foundation.lean.txt"].content;
 ck("All twelve complete inherited text inputs retained",Object.keys(C).length===12);
 for(const[path,f]of Object.entries(C))ck("Exact preserved original/source context: "+path,eqpin(pin(f.content),f.pin),p(f.pin));
 const M="P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming",N="nongrowing_spatial_seven_nine_ten_predecessors";
 const E=JSON.parse(F["ENDPOINTS.json"].content),OE=JSON.parse(C["history/OriginalEndpoints.json"].content),A=JSON.parse(F["SOURCE_PACKET.json"].content),R=JSON.parse(F["REPAIR.json"].content);
 const OP=JSON.parse(C["context/OriginalSourceReview.json"].content),DP=JSON.parse(C["context/ReviewedPreimageReview.json"].content);
 ck("Current source is the exact authorized0793 body",pin(source).git_blob==="07931447f45f57d19d32a7da3333c0e3693cab30"&&eqpin(pin(source),P.source)&&eqpin(pin(source),E.source)&&eqpin(pin(source),A.source)&&eqpin(pin(source),R.proposed_source));
 ck("Failed original source remains exact8365",pin(old).git_blob==="8365a45421f3f4a6541142c290f9c481a202d458"&&eqpin(pin(old),R.original_source)&&eqpin(pin(old),OE.source)&&eqpin(pin(old),A.original_source));
 ck("Complete literal audit is byte-identical to original",audit===C["ImportedAudit.lean.txt"].content&&pin(audit).git_blob==="a950288f604f1985e57e0dfbf9a7ebf030f76125"&&eqpin(pin(audit),P.audit)&&eqpin(pin(audit),R.audit)&&eqpin(pin(audit),E.audit)&&eqpin(pin(audit),A.audit)&&eqpin(pin(audit),OE.audit));
 ck("Both original full9 and donor full11 source reviews retained",C["context/OriginalSourceReview.json"].pin.git_blob==="54c239b90dd4d4b9f805207da284441c2fd39b21"&&C["context/ReviewedPreimageReview.json"].pin.git_blob==="adf655c8b9070c096fbcafba2696cd3d868f7ebe");
 ck("Original442+24 review binds both old source and audit",OP.check_count===442&&OP.checks_failed===0&&OP.finding_count===24&&eqpin(OP.sources[0],pin(old))&&eqpin(OP.audits[0],pin(audit))&&OP.source_correction_required===false);
 ck("Donor231+20 source-only review binds exact helper source",DP.check_count===231&&DP.finding_count===20&&DP.status==="PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY"&&eqpin(DP.source,pin(donor))&&pin(donor).git_blob==="16e3f8085ab69721ce82af089fa87f31c7fc8fd4");
 const s=U.signature(source,N),os=U.signature(old,N),ep=E.endpoints[0],oep=OE.endpoints[0],ope=OP.full_endpoint_table[0];
 ck("Exactly one full9 public endpoint retained",P.module===M&&P.endpoint===N&&P.argument_count===9&&P.full_endpoint_count===1&&E.module===M&&E.full_endpoint_count===1&&E.endpoints.length===1);
 ck("Every public hypothesis and conclusion byte-identical",s.header===os.header&&s.binderText===os.binderText&&s.returnType===os.returnType);
 ck("Exact nine arguments, no added domain or free carry",same(s.names,["q","L","i","hq","hi","hNG","h0","h1","h2"])&&same(ep.argument_names,s.names)&&ep.argument_count===9);
 ck("Complete metadata and prior peer header bindings",s.header.trimEnd()===ep.complete_public_header&&ep.complete_public_header===oep.complete_public_header&&ep.complete_public_header===ope.complete_public_header&&ep.fully_qualified_name===M+"."+N);
 ck("Complete source and expanded type are literal",ep.source_type===s.source_type&&ep.full_expanded_type===s.source_type&&oep.source_type===s.source_type);
 const example=s.header.trimEnd().replace("theorem "+N,"example")+" := by\n  exact @"+M+"."+N+"\n    "+s.names.join(" ")+"\n";
 const expectedAudit="import "+M+"\n\nopen DecimalDigits FoldedDecimal\n\n"+example+"\n#print axioms "+M+"."+N+"\n";
 ck("Full nine-argument imported audit independently reconstructs",audit===expectedAudit&&ep.audit_example===example&&ep.complete_literal_audit===audit);
 ck("Exactly one full example and one fully qualified axiom query",(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1);
 ck("Source adapter resolves exact source/audit/metadata files",A.module===M&&A.source_path==="SOURCE.lean.txt"&&A.audit_path==="ImportedAudit.lean.txt"&&eqpin(A.endpoints,pin(F["ENDPOINTS.json"].content))&&same(A.endpoint_argument_counts,[9]));
 ck("Adapter is explicit native-pending source authority",A.status==="PROOF_SCOPE_REPAIR_SOURCE_ONLY_NATIVE_PENDING"&&A.qualification.includes("Root must supply current source owner")&&A.qualification.includes("fresh original activation"));
 ck("Exact four bounded edit operations",R.operations.length===4&&R.operations[0].name==="private column proofs and quotient-free join");
 let forward=old;const steps=[];
 for(const op of R.operations){
  const at=forward.indexOf(op.before),occ=forward.split(op.before).length-1;
  ck("Unique exact forward span: "+op.name,occ===1&&at===op.character_offset_in_preimage,{offset:at,before:pin(op.before),after:pin(op.after)});
  forward=forward.slice(0,at)+op.after+forward.slice(at+op.before.length);
  steps.push({name:op.name,offset:at,before:op.before,after:op.after,postimage:pin(forward)});
 }
 ck("Whole forward source reconstruction exact",forward===source);
 let inverse=source;
 for(const op of [...R.operations].reverse()){
  const at=op.character_offset_in_preimage;
  ck("Exact inverse span including empty insertions: "+op.name,inverse.slice(at,at+op.after.length)===op.after);
  inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);
 }
 ck("Whole inverse recovers original failed source",inverse===old&&eqpin(pin(inverse),R.original_source));
 const options=src=>[...src.matchAll(/^set_option [^\n]+/gm)].map(x=>x[0]);
 const imports=src=>[...src.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]);
 ck("Only existing accepted Foundation import",same(imports(source),["P196.Foundations.LychrelDigitSums"])&&same(imports(source),imports(old))&&same(A.imports,imports(source))&&same(E.imports,imports(source)));
 ck("All original source elaboration options unchanged",same(options(source),options(old))&&same(options(source),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 ck("Original actual-cell balance body retained exactly",U.decl(source,"same_nongrowing_cell_balance")===U.decl(old,"same_nongrowing_cell_balance"));
 const helperTable=[];
 for(const n of ["seven_column","nine_column","ten_column"]){
  const decl=U.decl(source,n),sig=U.signature(source,n);
  ck("Literal reviewed private helper copy: "+n,decl===U.decl(donor,n)&&decl===DP.private_lemmas[n].body&&eqpin(pin(decl),DP.private_lemmas[n].pin),pin(decl));
  helperTable.push({name:n,source:p(C["context/ReviewedPreimage.lean.txt"].pin),prior_review:p(C["context/ReviewedPreimageReview.json"].pin),declaration:decl,pin:pin(decl),complete_header:sig.header,arguments:sig.names});
 }
 ck("Only three copied helpers and one new join added",(source.match(/^private theorem /gm)||[]).length===5&&(old.match(/^private theorem /gm)||[]).length===1&&(source.match(/^theorem /gm)||[]).length===1);
 ck("Reviewed helper source does not become a module dependency",!imports(source).some(x=>x.includes("ElevenFiveFourNongrowingSevenNineTenPreimage")));
 const join=U.decl(source,"six_rows_from_cell_profiles"),js=U.signature(source,"six_rows_from_cell_profiles");
 ck("New join has precisely eleven values and four exact profile premises",same(js.names,["x0","x1","x2","l0","l1","l2","l3","b0","b1","b2","b3","hB0Bound","hSeven","hNine","hTen"]));
 ck("New join has no quotient expression or actual source function",!join.includes("/")&&!join.includes("carry ")&&!join.includes("nextColumns")&&!join.includes("Admissible")&&!join.includes("interval_cases"));
 ck("Join exact first profile uses actual back b0",norm(js.binderText).includes(norm("(hB0Bound : b0≤1)"))&&norm(js.binderText).includes(norm("(hSeven : l0+b1=1 ∧ l1=b0 ∧ x0=3+10*b0)")));
 ck("Join retains both regular and silent-nine alternatives",norm(js.binderText).includes(norm("(hNine : l1+b2=1 ∧ ((x1=4+10*b1 ∧ l2=b1) ∨ (x1=9 ∧ l2=l1 ∧ b1=b2)))")));
 ck("Join exact ten profile has correlated b3,l3 and value",norm(js.binderText).includes(norm("(hTen : b3=l2 ∧ l3=b2 ∧ x2+l2=5+10*b2)")));
 let renamed=s.returnType;
 for(const [a,b]of [["carry q (L-(i+3))","b3"],["carry q (L-(i+2))","b2"],["carry q (L-(i+1))","b1"],["carry q (L-i)","b0"],["carry q (i+3)","l3"],["carry q (i+2)","l2"],["carry q (i+1)","l1"],["carry q i","l0"],["q (i+2)","x2"],["q (i+1)","x1"],["q i","x0"]])renamed=renamed.split(a).join(b);
 ck("Join conclusion is exactly the six-row public goal under actual substitution",norm(renamed)===norm(js.returnType));
 const arrays=[...s.returnType.matchAll(/=\s*\[([0-9,\s]+)\]/g)].map(x=>JSON.parse("["+x[1]+"]"));
 ck("Public goal contains exactly six coefficient/four-low/four-back triples",arrays.length===18);
 const rows=Array.from({length:6},(_,k)=>({coeff:arrays[3*k],low:arrays[3*k+1],high:arrays[3*k+2]}));
 const expected=[
  {coeff:[3,9,15],low:[0,0,0,1],high:[0,1,1,0]},
  {coeff:[3,14,14],low:[0,0,1,1],high:[0,1,1,1]},
  {coeff:[13,14,4],low:[0,1,1,0],high:[1,1,0,1]},
  {coeff:[3,4,15],low:[1,0,0,1],high:[0,0,1,0]},
  {coeff:[13,4,5],low:[1,1,0,0],high:[1,0,0,0]},
  {coeff:[13,9,4],low:[1,1,1,0],high:[1,0,0,1]}];
 ck("Exact original six rows and order preserved",same(rows,expected)&&same(rows,OP.six_source_rows));
 ck("Both silent-nine correlated states remain",rows[0].coeff[1]===9&&rows[5].coeff[1]===9&&same(rows[0].low,[0,0,0,1])&&same(rows[5].high,[1,0,0,1]));
 for(let r=0;r<rows.length;r++){
  const row=rows[r],q=row.coeff,l=row.low,b=row.high;
  ck("Declared row"+(r+1)+" values satisfy actual bounded ranges",q.length===3&&l.length===4&&b.length===4&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&[...l,...b].every(x=>x===0||x===1));
  for(let c=0;c<3;c++){
   ck("Declared row"+(r+1)+" cell"+c+" low quotient",l[c+1]===Math.floor((q[c]+l[c])/10),{x:q[c],low:l[c],next:l[c+1]});
   ck("Declared row"+(r+1)+" cell"+c+" reflected quotient",b[c]===Math.floor((q[c]+b[c+1])/10),{x:q[c],inner:b[c+1],back:b[c]});
   ck("Declared row"+(r+1)+" cell"+c+" emission",[7,9,10][c]+10*(l[c+1]+b[c])===2*q[c]+l[c]+b[c+1]);
  }
 }
 const cases=[
  {mode:"regular",b0:0,b1:0,index:3,path:["inr","inr","inr","inl"]},
  {mode:"regular",b0:0,b1:1,index:1,path:["inr","inl"]},
  {mode:"regular",b0:1,b1:0,index:4,path:["inr","inr","inr","inr","inl"]},
  {mode:"regular",b0:1,b1:1,index:2,path:["inr","inr","inl"]},
  {mode:"silent-nine",b0:0,index:0,path:["inl"]},
  {mode:"silent-nine",b0:1,index:5,path:["inr","inr","inr","inr","inr"]}
 ];
 const allCaseValues=[];
 for(const c of cases){
  const m=c.b0,n=c.b1;
  const row=c.mode==="regular"?{coeff:[3+10*m,4+10*n,15-n-10*m],low:[1-n,m,n,1-m],high:[m,n,1-m,n]}:{coeff:[3+10*m,9,15-11*m],low:[m,m,m,1-m],high:[m,1-m,1-m,m]};
  ck("Constructive affine derivation: "+c.mode+" b0="+m+(n===undefined?"":" b1="+n),same(row,rows[c.index]),{...c,row});
  const [x0,x1,x2]=row.coeff,[l0,l1,l2,l3]=row.low,[b0,b1,b2,b3]=row.high;
  ck("Case profile7 is exactly satisfied at row"+(c.index+1),l0+b1===1&&l1===b0&&x0===3+10*b0);
  ck("Case profile9 is exactly satisfied at row"+(c.index+1),l1+b2===1&&(c.mode==="regular"?(x1===4+10*b1&&l2===b1):(x1===9&&l2===l1&&b1===b2)));
  ck("Case profile10 is exactly satisfied at row"+(c.index+1),b3===l2&&l3===b2&&x2+l2===5+10*b2);
  allCaseValues.push({...c,row});
 }
 ck("Case split derives both bounded binary parameters from existing profiles",join.includes("have hB0Cases : b0=0 ∨ b0=1 := by omega")&&join.includes("have hB1Cases : b1=0 ∨ b1=1 := by omega")&&join.includes("rcases hNineCases with ⟨hNineValue,hNineCarry⟩ | ⟨hNineValue,hNineCarry,hNineBack⟩"));
 ck("Exactly six direct quotient-free linear state proofs",(join.match(/have hState :/g)||[]).length===6&&!join.includes("by_cases")&&!join.includes("first |"));
 const exactPaths=[...join.matchAll(/^\s*exact (Or\.[\s\S]*?)(?=\n\s*(?:·|have|end)|$)/gm)].map(x=>[...x[1].matchAll(/Or\.(inr|inl)/g)].map(y=>y[1]));
 ck("All six explicit Or introductions select the intended row",same(exactPaths,cases.map(x=>x.path)),exactPaths);
 const scalarStates=[...join.matchAll(/have hState : ([^\n]+) := by omega/g)].map(x=>x[1]);
 const expectedStates=[
 "x0 = 3 ∧ x1 = 4 ∧ x2 = 15 ∧ l0 = 1 ∧ l1 = 0 ∧ l2 = 0 ∧ l3 = 1 ∧ b2 = 1 ∧ b3 = 0",
 "x0 = 3 ∧ x1 = 14 ∧ x2 = 14 ∧ l0 = 0 ∧ l1 = 0 ∧ l2 = 1 ∧ l3 = 1 ∧ b2 = 1 ∧ b3 = 1",
 "x0 = 13 ∧ x1 = 4 ∧ x2 = 5 ∧ l0 = 1 ∧ l1 = 1 ∧ l2 = 0 ∧ l3 = 0 ∧ b2 = 0 ∧ b3 = 0",
 "x0 = 13 ∧ x1 = 14 ∧ x2 = 4 ∧ l0 = 0 ∧ l1 = 1 ∧ l2 = 1 ∧ l3 = 0 ∧ b2 = 0 ∧ b3 = 1",
 "x0 = 3 ∧ x2 = 15 ∧ l0 = 0 ∧ l1 = 0 ∧ l2 = 0 ∧ l3 = 1 ∧ b1 = 1 ∧ b2 = 1 ∧ b3 = 0",
 "x0 = 13 ∧ x2 = 4 ∧ l0 = 1 ∧ l1 = 1 ∧ l2 = 1 ∧ l3 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 1"];
 ck("Every linear state matches its actual constructive branch",same(scalarStates,expectedStates));
 const declarations=helperTable.map(x=>x.declaration);
 ck("Seven helper separates <=8,9,>=10 exactly",declarations[0].includes("by_cases hSmall : x≤8")&&declarations[0].includes("have hCases : x=9 ∨ 10≤x := by omega"));
 ck("Seven helper explicitly rules out wrap9 using both actual quotient carries",declarations[0].includes("have hLowAt : lowNext=low := by omega")&&declarations[0].includes("have hBackAt : back=inner := by omega"));
 ck("Nine helper retains x9 actual carry exchange",declarations[1].includes("exact Or.inr ⟨hNine,by omega,by omega⟩")&&norm(U.signature(source,"nine_column").returnType).includes(norm("(x=9 ∧ lowNext=low ∧ back=inner)")));
 ck("Ten helper needs no extra coefficient bound",!U.signature(source,"ten_column").names.includes("hx")&&declarations[2].includes("have hEqual : inner=low := by omega")&&declarations[2].includes("exact hLowDiv.trans hBackDiv.symm"));
 const proof=U.decl(source,N),oldProof=U.decl(old,N);
 const commonEnd="  rw [h2] at hEmit2\n";
 const expectedPrefix=oldProof.slice(0,oldProof.indexOf(commonEnd)+commonEnd.length).replace("  have bQ2 := hq.2.2.1 (i+2) (by omega)\n","").replace("  have bL3 := carry_bounded q L hq.2.2.1 (i+3) (by omega)\n","");
 ck("All actual index normalization and emissions are inherited byte-for-byte",proof.slice(0,proof.indexOf(commonEnd)+commonEnd.length)===expectedPrefix);
 const cellCalls=[
 {name:"seven_column",args:["q i","carry q i","carry q (L-(i+1))","carry q (i+1)","carry q (L-i)","bQ0","bL0","bH1","hLow1","hHigh0","hEmit0"],literal:"  have hAtSeven := seven_column (q i) (carry q i) (carry q (L-(i+1)))\n    (carry q (i+1)) (carry q (L-i)) bQ0 bL0 bH1 hLow1 hHigh0 hEmit0"},
 {name:"nine_column",args:["q (i+1)","carry q (i+1)","carry q (L-(i+2))","carry q (i+2)","carry q (L-(i+1))","bQ1","bL1","bH2","hLow2","hHigh1","hEmit1"],literal:"  have hAtNine := nine_column (q (i+1)) (carry q (i+1)) (carry q (L-(i+2)))\n    (carry q (i+2)) (carry q (L-(i+1))) bQ1 bL1 bH2 hLow2 hHigh1 hEmit1"},
 {name:"ten_column",args:["q (i+2)","carry q (i+2)","carry q (L-(i+3))","carry q (i+3)","carry q (L-(i+2))","bL2","bH3","hLow3","hHigh2","hEmit2"],literal:"  have hAtTen := ten_column (q (i+2)) (carry q (i+2)) (carry q (L-(i+3)))\n    (carry q (i+3)) (carry q (L-(i+2))) bL2 bH3 hLow3 hHigh2 hEmit2"}
 ];
 for(const c of cellCalls)ck("Exact actual argument map: "+c.name,proof.includes(c.literal)&&c.args.length===U.signature(source,c.name).names.length,{arguments:c.args,parameters:U.signature(source,c.name).names});
 ck("Final join uses only SAME actual eleven values and derived profiles",proof.includes("  exact six_rows_from_cell_profiles\n    (q i) (q (i+1)) (q (i+2))\n    (carry q i) (carry q (i+1)) (carry q (i+2)) (carry q (i+3))\n    (carry q (L-i)) (carry q (L-(i+1))) (carry q (L-(i+2))) (carry q (L-(i+3)))\n    bH0 hAtSeven hAtNine hAtTen"));
 ck("First reflected carry bound is derived from actual admissibility",proof.includes("have bH0 := carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le L i)"));
 ck("Full reflected fourth boundary remains allowed at zero",proof.includes("have bH3 := carry_bounded q L hq.2.2.1 (L-(i+3)) (Nat.sub_le L (i+3))")&&s.header.includes("(hi : i+2 < L)"));
 const apiHeaders={
 folded_carry_transition:"theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 ",
 next_column_no_overflow:"theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i) ",
 carry_bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1 "
 };
 const apiTable=[];
 ck("Foundation source pin remains exact8a865",pin(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 for(const[n,h]of Object.entries(apiHeaders)){const a=U.signature(foundation,n);ck("Exact public Foundation API: "+n,a.header===h);apiTable.push({name:n,complete_header:a.header});}
 ck("Admissibility supplies coefficient bound and symmetry",foundation.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧"));
 const bal=U.decl(source,"same_nongrowing_cell_balance");
 ck("Actual balance helper uses inherited public emissions with actual hNG",bal.includes("folded_carry_transition u U i hi hu.2.2.2.1")&&bal.includes("next_column_no_overflow u U i hi hu.2.2.2.1 hNG")&&bal.includes("rw [hIndex] at hHigh hEmit"));
 ck("Only existing i+2<L domain is assumed",!s.binderText.includes("0 < i")&&!s.binderText.includes("0<i")&&!s.binderText.includes("≤1")&&s.binderText.includes("carry q L = 0"));
 const result=JSON.parse(C["history/RESULT.json"].content),stage=JSON.parse(C["history/compile.json"].content),act=JSON.parse(C["history/ACTIVATION.json"].content),dep=JSON.parse(C["history/dependency-reuse.json"].content),log=C["history/compile.log"].content;
 ck("Original failed activation and exact original source authority preserved",C["history/ACTIVATION.json"].pin.git_blob==="80a14a5e8d4717aa5dc66270dc06e1309bd3ff22"&&result.activation_blob===C["history/ACTIVATION.json"].pin.git_blob&&act.source_commit==="67ca4ff7122e8ffa17efd40968f283d309a225e5"&&result.source_commit===act.source_commit&&eqpin(act.source,pin(old))&&eqpin(act.audit,pin(audit)));
 ck("Original failed stage/result retained without native credit",result.status==="FAILED"&&result.native_processes===1&&result.old_native===0&&result.acceptance_credit===0&&result.axioms===null&&result.stages.length===1&&same(result.stages[0],stage)&&stage.status==="FAIL"&&stage.exit_code===-9);
 ck("Original empty raw log and exact elapsed time preserved",log===""&&stage.log_sha256===pin(log).sha256&&stage.seconds===28.735116752002796);
 ck("Complete original dependency copy context retained",stage.dependency_reuse_sha256===C["history/dependency-reuse.json"].pin.sha256&&dep.old_native===0&&Object.keys(dep.files).length===3&&dep.files["P196/Foundations/LychrelDigitSums.lean"].sha256===pin(foundation).sha256);
 ck("Original immutable runtime limits retained",same(stage.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&stage.LEAN_NUM_THREADS==="1"&&stage.command.includes("-DwarningAsError=true")&&stage.command.includes("-j1"));
 ck("Repair accurately leaves failure cause unknown",R.failed_original.cause==="UNKNOWN"&&R.failed_original.no_replay_or_audit===true&&R.failed_original.no_object_credit===true&&I.original_object_absent_at_collection===true);
 ck("No native success or runtime improvement claim in adapter",E.axiom_policy.includes("no observed native axiom result yet")&&P.status==="SOURCE_ONLY_UNCOMPILED_PROPOSAL"&&E.status==="PROOF_SCOPE_REPAIR_SOURCE_ONLY_NATIVE_PENDING");
 const stripped=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("No proof bypass or unsupported bare tactic introduced",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|\bby_contra\b/.test(stripped));
 ck("No current native/provider/ref action claimed",P.native_actions===0&&P.provider_original_acquisitions===0&&P.ref_actions===0&&I.native_actions===0&&I.provider_original_acquisitions===0&&I.ref_actions===0);
 const findings=[
 "The complete original nine-argument public header, every hypothesis, all six correlated rows, all eight carry coordinates per row, and the1964-byte imported audit remain byte-identical.",
 "The repair is restricted to four exact reversible edits: insert three literal reviewed private column helpers plus one new join, remove two unused bounds, and replace the final large-context classification block by profile composition.",
 "Both forward and reverse application of the complete edit recipe reproduce the whole current/original sources exactly; no original source text is silently discarded.",
 "The three copied helper declarations exactly match source16e3 and its completed231+20 source review. They are literal bodies, not calls to private names from another module.",
 "The only module import remains accepted Foundation. No uncompiled helper-source module is added to the native dependency closure.",
 "The unchanged actual-cell balance helper obtains both quotient equations and the emission equation from public Foundation identities on the same admissible nongrowing row.",
 "All cell bounds and index changes before the final composition are unchanged except removal of bQ2 and bL3. Those bounds are unnecessary for the ten-column profile and the join.",
 "The seven-column helper derives opposite incoming bits. The coefficient9 wrap is incompatible with output7; the two other coefficient ranges give value3+10*back and equal outgoing carries.",
 "The nine-column helper preserves both the regular value4+10*back profile and the coefficient9 wrap profile. The wrap exchanges the actual low/reflected roles exactly.",
 "The ten-column helper uses parity plus identical quotient numerators to derive inner=low, lowNext=back, and x+low=5+10*back; no coefficient upper bound is needed.",
 "The new join contains only natural-number linear equations and a binary b0 bound. It contains no division, carry function, source function, or scalar assignment census.",
 "In the regular profile, b1 is binary from l0+b1=1; b0 is binary from its actual carry bound. Four explicit choices determine all eleven values uniquely.",
 "In the silent-nine profile, l1=b0, l1+b2=1, b1=b2, and l2=l1 leave exactly the two b0 alternatives. These yield the two retained middle-nine rows.",
 "All six direct Or introduction paths select the intended original disjunct. The nine-field hState values, tuple projections, and final simplifications were checked branch by branch.",
 "The actual public application maps x0..x2 to q at i,i+1,i+2, lows to the next four actual low carries, and backs to the same four reflected carries. No free carry variable enters the public interface.",
 "The only public room premise remains i+2<L. It permits i=0 and permits the final reflected coordinate L-(i+3) to be0; the proof does not silently require stricter interiority.",
 "Direct checks of the six declared rows verify all three low recurrences, all three reflected recurrences, and all three emission balances. This corroborates supplied rows only and is not a search for additional assignments or a global realizability claim.",
 "Original compile exit-9 after28.735116752002796 seconds and its empty raw log remain preserved. There was no object, replay, audit, or acceptance credit; the failure cause remains unknown.",
 "No source correction was needed during this independent review. Source-level readiness is approved, but compilation success and resource improvement remain unmeasured until a fresh Root-owned native original.",
 "The future adapter carries fresh source and metadata pins while retaining the original full audit and original failure authority. It explicitly requires Root to supply the actual new source owner and activation.",
 "The original Foundation copy receipt and immutable8GiB/1200CPU/1200wall/j1 records are retained. This review does not reacquire old binaries or execute any old or new native process.",
 "All executed reviewer checks are pure JavaScript source/hash/data checks in cloud memory. The host remains offline; no local execution, provider-original acquisition, or ref mutation is claimed."
 ];
 return {schema:"p196-independent-spatial-seven-nine-ten-proof-repair-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"support_witness_lean",source_author:P.author,passed:checks.length,failed:0,findings_count:findings.length,checks,findings,source_correction_required:false,source_ready_for_root_native:true,native_success_not_asserted:true,source_packet:pin(raw),module:M,source:pin(source),audit:pin(audit),metadata:pin(F["ENDPOINTS.json"].content),adapter:pin(F["SOURCE_PACKET.json"].content),full_endpoint_count:1,argument_count:9,full_endpoint:{name:N,fully_qualified_name:M+"."+N,argument_names:s.names,complete_public_header:s.header.trimEnd(),complete_literal_audit:audit},complete_reviewed_public_proof:proof,original:{source:pin(old),prior_source_review:p(C["context/OriginalSourceReview.json"].pin),activation:p(C["history/ACTIVATION.json"].pin),source_owner:act.source_commit,result:p(C["history/RESULT.json"].pin),compile_record:p(C["history/compile.json"].pin),raw_log:p(C["history/compile.log"].pin),dependency_receipt:p(C["history/dependency-reuse.json"].pin),complete_failed_result:result,cause:"UNKNOWN",acceptance_credit:0},exact_edit_recipe:steps,helper_copies:helperTable,new_join:{complete_header:js.header,complete_declaration:join,pin:pin(join),case_derivations:allCaseValues,quotient_free:true},six_declared_rows:rows,actual_cell_argument_maps:cellCalls.map(({literal,...x})=>x),foundation_api_table:apiTable,qualifications:{public_statement_unchanged:true,audit_unchanged:true,all_six_rows_retained:true,middle_nine_cases_retained:true,no_new_domain_premise:true,no_performance_claim:true,no_native_acceptance:true},execution:{pure_js:true,source_changes:0,native:0,provider_original_acquisitions:0,ref_mutations:0,local_host_execution:0}};
};
