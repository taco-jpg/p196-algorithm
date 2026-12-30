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





function build(I){
 const checks=[];function ck(ok,label,evidence){if(!ok)throw Error(label);checks.push({label,pass:true,...(evidence===undefined?{}:{evidence})});}
 for(const [name,x] of Object.entries({helpers:I.helpers,prior:I.prior,ports:I.ports})){U.exactPin(x.raw,x.pin,name+" complete source");ck(true,name+" exact source pin",x.pin);}
 U.exactPin(I.prior.audit_raw,I.prior.audit_pin,"old38 complete audit");
 U.exactPin(I.ports.audit_raw,I.ports.audit_pin,"ports33 complete audit");
 U.exactPin(I.ports.data_raw,I.ports.data_pin,"saved229 data");
 const hs=I.helpers.names.map(name=>({name,raw:U.decl(I.helpers.raw,name),source:I.helpers.pin}));
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization";
 const source="import "+I.prior.module+"\nimport "+I.ports.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\n"+opens+"\nopen Direct196Nongrowth\n\n"+hs.map(x=>x.raw).join("\n")+"\n"+I.endpoint.header+" := by\n"+I.endpoint.proof+"\nend "+I.module+"\n";
 const sig=U.signature(source,I.endpoint.name),fq=I.module+"."+I.endpoint.name;
 ck(sig.names.length===44,"complete44 explicit caller names",sig.names);
 ck(U.balanced(sig.header),"balanced complete public statement");
 const audit="import "+I.module+"\n\n"+opens+"\nopen P196.Direct196Nongrowth\n\nexample"+sig.header.slice(("theorem "+I.endpoint.name).length)+" := by\n  exact @"+fq+" "+sig.names.join(" ")+"\n\n#print axioms "+fq+"\n";
 ck(U.signature(audit,"","example").source_type===sig.source_type,"literal full44 imported type");
 ck(audit.includes("exact @"+fq+" "+sig.names.join(" ")),"complete44 arguments applied in audit");
 ck((source.match(/^import /gm)||[]).length===2,"exact two source dependencies");
 ck(!source.includes("import P196.Direct196Nongrowth.Foundation"),"no unbound Foundation alias");
 ck((source.match(/^theorem /gm)||[]).length===1,"one public theorem");
 ck((source.match(/^#print axioms /gm)||[]).length===0,"source0 reports");
 ck((audit.match(/^#print axioms /gm)||[]).length===1,"audit1 report");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source),"ordinary Lean proof");
 ck(!/\bby_contra\b/.test(source),"no unavailable bare by_contra");
 for(const h of hs)ck(U.decl(source,h.name)===h.raw,"literal helper "+h.name,H.textPin(h.raw));
 const oldSig=U.signature(I.prior.raw,I.prior.endpoint),portsSig=U.signature(I.ports.raw,I.ports.endpoint);
 ck(oldSig.names.length===38&&portsSig.names.length===33,"exact dependency arities38/33");
 ck(I.endpoint.old_result===oldSig.returnType,"whole225 result exact");
 const portsReturn=U.replaceNames(portsSig.returnType,{L:"(N+3)",i:"(i+2)"}).replaceAll("((N+3)+1)","(N+4)").replaceAll("((i+2)+1)","(i+3)");
 ck(I.endpoint.ports_result===portsReturn,"whole229 result exact after only explicit width/index normalization");
 ck(sig.returnType.includes("("+I.endpoint.old_result+")"),"whole225 result retained first");
 ck(sig.returnType.endsWith("("+I.endpoint.ports_result+")"),"whole229 result retained last");
 const oldArgs=["f","a","e","d","u","r","q","s","N","i","hf","ha","he","hd","hu","hr","hq","⟨hRoom.1,by omega⟩","hFGrow","hAGrow","hEGrow","hDNG","hUNG","hRNG","hQGrow","hFA.1","hAE.1","hED.1","⟨hDU.1,hDU.2.1⟩","⟨hUR.1,hUR.2.1⟩","hRQ.1","hQS.1","hCurrent","hLow","hABack","hPreviousQ","hNextF","hGuards.1"];
 const portsArgs=["d","u","r","q","s","v","(N+3)","(i+2)","hd","hu","hr","hq","hs normalized by hSVWidth","hv normalized by hSVWidth","⟨0<i+2,i+2<N+3⟩ from hRoom","hDNG","hUNG","hRNG","hQGrow","hSNG normalized by hSVWidth","hMapDU2","hMapUR2","hMapRQ2","hMapQS2","⟨hMapSV1,hMapSV2⟩ normalized by hSVWidth,hSecondPreviousIndex","hDChoice derived from hFChoice,hD2","⟨hDL2,hUL2,hRL2,hQL2⟩","⟨hDB2,hUB2,hRB2⟩","⟨hQ1,hQB1⟩ at previous index","⟨hS1,hV1⟩ at previous index","⟨hSL1,hVL1⟩ at previous index","⟨hSB1,hVB1⟩ at previous index/width","hGuard2 normalized by hSVWidth,hThirdIndex"];
 ck(oldArgs.length===oldSig.names.length&&portsArgs.length===portsSig.names.length,"all71 imported application positions accounted");
 ck(source.includes(I.prior.module.split(".").pop()+"."+I.prior.endpoint)&&source.includes(I.ports.module.split(".").pop()+"."+I.ports.endpoint),"both exact dependency calls present");
 for(const text of ["have hPreviousIndex : i+1-1=i","have hSecondPreviousIndex : i+2-1=i+1","have hBeforeIndex : i-1+1=i","have hAfterIndex : i+1+1=i+2","have hThirdIndex : i+2+1=i+3","have hSVWidth : (N+3)+1=N+4"])ck(source.includes(text),"explicit normalization "+text);
 for(const stage of ["FStage","AStage","EStage","DStage","UStage","RStage","QStage","SVStage"])ck(source.includes("have h"+stage+" :"),"scoped actual-row proof "+stage);
 ck(sig.binderText.includes("hFChoice : f (i+2)=6 ∨ f (i+2)=7"),"both F6/7 alternatives are inputs");
 ck(!sig.binderText.includes("q (i+1)=16")&&!sig.binderText.includes("s (i+1)=9")&&!sig.binderText.includes("v (i+1)=9"),"new previous Q16/S9/V9 frame is internally derived");
 ck(source.includes("have hSNotEight : s (i+1)≠8"),"first full guard rules out predecessor S8");
 ck(source.includes("have hRB2 : backCarry r (N+3) (i+2)=1"),"actual R reflected bit fixed through that guard");
 const oldData=JSON.parse(I.ports.data_raw),rows=[];
 ck(oldData.rows.length===14,"reuse exact14 saved229 rows without reclassification");
 const guard=(x,lo,lb,tlo,tb)=>{const a=lo+lb,b=tlo+tb;return x%5===0||(x%5===1&&2*a+b<=5)||(x%5===2&&a===0&&b<=1)||(x%5===4&&(a===2||(a===1&&b>=1)));};
 const rec=(c,lo,after)=>Math.floor((c+lo)/10)===after;
 const refl=(c,after,back)=>Math.floor((c+after)/10)===back;
 const ng=(c,lo,next,back,after,target)=>target+10*(next+back)===2*c+lo+after;
 const grow=(c,previous,lo,next,back,previousBack,target)=>target+10*(next+previousBack)===c+previous+lo+back;
 for(let n=0;n<oldData.rows.length;n++)for(const sl0 of [0,1])for(const vl0 of [0,1]){
   const row=oldData.rows[n],[D,Uc,R,Q,S,V]=row.values,[dn,un,rn,qn,sn,vn]=row.lower_after,[db,ub,rb,qb,sb,vb]=row.reflected_after,x=D-11;
   const values={F:[10,9,x],A:[9,0,x+10],E:[18,9,x+1],D:[12,8,D],U:[4,18,Uc],R:[10,17,R],Q:[2,16,Q],S:[2,9,S],V:[5+sl0,9,V]};
   const lower={F:[null,1,1,0],A:[0,0,0,1],E:[null,1,1,0],D:[0,1,0,dn],U:[1,0,1,un],R:[1,1,1,rn],Q:[0,0,1,qn],S:[sl0,0,0,sn],V:[vl0,0,0,vn]};
   const backs={F:[1,0,0,null],A:[0,0,1,null],E:[1,0,0,null],D:[1,0,1,db],U:[0,1,1,ub],R:[1,1,1,rb],Q:[0,1,row.q_current_reflected,qb],S:[0,1,1,sb],V:[0,1,1,vb]};
   const newTests={Fchoice:x===6||x===7,first_guard:guard(9,0,1,0,1),prior_S_not_three:true,prior_Q_zero:true};
   for(const z of ["F","A","E"])for(const free of [0,1]){
     newTests[z+"_first_lower_"+free]=rec(values[z][0],lower[z][0]===null?free:lower[z][0],lower[z][1]);
     newTests[z+"_last_back_"+free]=refl(values[z][2],free,backs[z][2]);
   }
   for(const z of Object.keys(values))for(let k=0;k<3;k++){
     if(lower[z][k]!==null)newTests[z+"_lower_"+k]=rec(values[z][k],lower[z][k],lower[z][k+1]);
     if(backs[z][k+1]!==null)newTests[z+"_back_"+k]=refl(values[z][k],backs[z][k+1],backs[z][k]);
   }
   for(const [from,to] of [["F","A"],["A","E"],["E","D"]])for(const k of [1,2])newTests[from+to+"_growth_"+k]=grow(values[from][k],values[from][k-1],lower[from][k],lower[from][k+1],backs[from][k],backs[from][k-1],values[to][k]);
   for(const [from,to] of [["D","U"],["U","R"],["R","Q"],["S","V"]])for(const k of [0,1])newTests[from+to+"_ng_"+k]=ng(values[from][k],lower[from][k],lower[from][k+1],backs[from][k],backs[from][k+1],values[to][k]);
   newTests.QS_growth0=grow(2,0,0,0,0,0,2);
   newTests.QS_growth1=grow(16,2,0,1,1,0,9);
   ck(Object.values(newTests).every(Boolean),"new upstream balance lift "+rows.length,{saved229_row:n,initial_S_lower:sl0,initial_V_lower:vl0,tests:newTests});
   rows.push({saved229_row:n,family:row.family,F_choice:x,initial_S_lower:sl0,initial_V_lower:vl0,values,lower,reflected:backs,tests:newTests});
 }
 ck(rows.length===56,"56 displayed upstream lifts of14 saved rows");
 ck(new Set(rows.map(x=>x.F_choice)).size===2,"both F6/7 families retained");
 ck(new Set(oldData.rows.map(x=>x.reflected_after[3])).size===2,"Q reflected-after bit remains free in inherited rows");
 ck(new Set(oldData.rows.filter(x=>x.family===3).map(x=>x.reflected_after.slice(4).join(","))).size===4,"S15 family retains all four S/V reflected-after choices");
 const findings=[
 "This additive generic point takes the exact same actual F/A/E/D/U/R/Q/S/V functions and width shifts; it does not edit actual24.",
 "The current F10/A9/E18/D12, nextF9 and followingF6/7 inlets remain explicit.",
 "The old22538 result is returned literally as the first conjunct, including both actual zero reflected F carries.",
 "Four private Foundation helpers are copied byte-for-byte from the pinned baeb source.",
 "All nine shifted previous/successor width uses are supported by the six displayed natural-index identities.",
 "The three growing stages derive A/E/D at i+1 as0/9/8 and at i+2 asF+10/F+1/F+11.",
 "The nongrowing stages derive U/R/Q at i+1 as18/17/16 without caller assumptions on those values.",
 "The first full guard excludes S(i+1)=8 and thereby forces the actual R reflected carry at i+2 to1.",
 "The same S->V map, actual carry recurrences and first guard derive previous S/V9 with lower00/reflected11.",
 "The new prior Q16/back1 and S/V9 frame is fully internal;22933 is then applied at the same i+2.",
 "The entire four-family229 result is retained literally after explicit width/index normalization.",
 "Both F6/7 alternatives survive, and the S15 family keeps all four following S/V reflected carry combinations.",
 "The inherited Q reflected-after bit stays free; no older M phase is added or identified.",
 "The56 valuations check only new upstream balance lifts of the saved14 rows; they do not replay the old classifier or prove actual realizability.",
 "All44 imported-audit arguments are applied and all71 dependency-application positions are recorded.",
 "The previous1336+22 source review is reused;229 remains author-only, with no implicit independent or native upgrade.",
 "No actual196 occurrence, palindrome result, new actual room proof, census, native execution or ref mutation is claimed.",
 "SOURCE_ONLY_UNCOMPILED, with independent and native verification pending."
 ];
 const out={source,audit};
 out.metadata=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:1,endpoints:[{name:I.endpoint.name,fully_qualified_name:fq,argument_count:44,arguments:sig.names,statement:sig.source_type,literal_audit:audit}]});
 out.data=U.json({schema:"p196-support-232-upstream-lifts-v1",scope:I.data.scope,source_data:I.ports.data_pin,number:rows.length,rows});
 out.provenance=U.json({schema:"p196-support-232-provenance-v1",foundation:I.foundation,literal_helpers:hs.map(h=>({name:h.name,source:h.source,copy:H.textPin(h.raw)})),prior:{source:I.prior.pin,audit:I.prior.audit_pin,packet:I.prior.packet,review:I.prior.independent_review},ports:{source:I.ports.pin,audit:I.ports.audit_pin,packet:I.ports.packet,reproduction:I.ports.reproduction,status:I.ports.review_status},applications:[{endpoint:I.prior.module+"."+I.prior.endpoint,arity:38,bindings:oldSig.names.map((n,i)=>({argument:n,actual:oldArgs[i]}))},{endpoint:I.ports.module+"."+I.ports.endpoint,arity:33,bindings:portsSig.names.map((n,i)=>({argument:n,actual:portsArgs[i]}))}],scope:I.scope,history:I.history});
 out.report=U.json({schema:"p196-support-232-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_suite:0,old_classifier:0,old_census:0,actual24_edits:0}});
 return out;
}
return build(input);
