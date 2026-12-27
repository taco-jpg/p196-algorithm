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


function reviewCutEightFourFollowing(raw){
 const input=JSON.parse(raw),f=input.files,checks=[],findings=[],Q=s=>s.replace(/\s+/g,"");
 const ev=x=>typeof x==="string"&&x.length>1800?{whole_text:U.pin(x)}:x;
 const C=(id,ok,e)=>{if(!ok)throw Error(id+": "+JSON.stringify(e));checks.push({id,status:"PASS",...(e===undefined?{}:{evidence:e})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:ev(a),expected:ev(b)});
 const has=(id,s,t)=>C(id,Q(s).includes(Q(t)),{required:t});
 const pins={"source":"48c48de8360b63c64a33071cc3f00429ff2d8277","audit":"7b4c149f64db67d147e30af3ced52464c896a5f1","metadata":"c8190cbcf73979a1b8ffcf6bd26d628e41c4f341","actualSource":"408b92a0c239bf93a3a87af014d855afae1a964d","actualAudit":"23a41ff460628ce6e0cf2627b4ae9fbad52db8c0","actualMetadata":"f601f7b6aa5ef91b635b2949065a2bf0a1b24763","packet":"f88ccca6e465692d4892d0fb69c6e1f5113ced16","authorRepro":"d1306835040d9fa3bdca2df1dd0ed6eda3f09bd1","provenance":"f1a17a490fc341ec9af10acba2dd31ffdc11968a","oldSource":"d74b2a4f5aa324de58109529cc52d363fa2ba6cf","oldAudit":"20ae1b257d4a237736886b8941b806c0078d76af","oldActual":"d3b9d24d348c4076a850353d3d8a092b4b3e4f4b","oldActualAudit":"a00c8ad293ad0af2ae41eab02615b615f4a69468","oldPacket":"60c9959a9a847081432b8842269939a222f5d3b3","oldAuthorRepro":"806ecaca9ef831ef52c5e6da3494a7b1e11037c9","parentRepro":"72091777188fd5c6045dd75d36ef093784329a60","adjacentRepro":"ec5ab45e5fc9fff3d1caa95729ad66cc385cd58c","foundation":"8a865176625283648a8a20dd2411ed77670eb0a2","helperSource":"60a36d598cb38e1036cb4195067e540a844eaff5","parentSource":"96bf5d91c3a7aba836c95746213fec8df2bd2016","parentMetadata":"49d8143242980ea8d01181c7ea307c0a7b52f635","actualParent":"1fa58a1e507c2aade5c42ae102b74111729b0572","actualParentMetadata":"f2ba3926cd7955d6d44a84d39f051f0fbeda07dd","parentAudit":"3096d28cc56f2a4d9a7fd7802fb70ff753edaf1c","actualParentAudit":"70a344adca3fc1bfcb0eae07a8ade8f5728ec386","double":"a10df83304707039c299ff7737d31a057e5f1749"};
 eq("input.schema",input.schema,"p196-independent-cut-eight-four-following-input-v1");
 eq("input.files",Object.keys(f).sort(),Object.keys(pins).sort());
 for(const[k,id]of Object.entries(pins)){eq("pin."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const s=f.source.raw,a=f.actualSource.raw,gm="P196.Direct196Nongrowth.GroupThreeCutEightFourFollowing",am="P196.Direct196Nongrowth.GroupThreeCutEightActualFourFollowing";
 const names=["tenth_eighth_excludes_first_fourth_ninth","physical_fourth_following_unique_ports","tenth_eighth_excludes_tenth_thirteenth_ninth","nongrowing_following_ten_thirteen_restricts_back_bits"];
 const actualNames=["actual_tenth_eighth_following_restrictions","actual_tenth_eighth_following_wrap_restrictions"];
 const gs=names.map(n=>H.signature(s,n)),as=actualNames.map(n=>H.signature(a,n)),bodies=names.map((n,i)=>H.block(s,n).slice(gs[i].header.length)),abodies=actualNames.map((n,i)=>H.block(a,n).slice(as[i].header.length));
 const meta=JSON.parse(f.metadata.raw),ameta=JSON.parse(f.actualMetadata.raw),packet=JSON.parse(f.packet.raw),prov=JSON.parse(f.provenance.raw);
 const argumentLists=[
 ["f","L","hf","hL","hp","hF8"],
 ["k","j","c","b","f","L","i","hk","hj","hc","hb","hRoom","hKNG","hJNG","hCNG","hBNG","hKJ","hJC","hCB","hBF","hLow","hBack","hK4","hExcluded"],
 ["f","L","hf","hL","hp","hF8"],
 ["b","f","L","i","hb","hRoom","hNG","hBF","hLow","hBack","hExcluded"]
 ],actualArguments=["t","W","f","ht","hf","hRoom","hPrefix"];
 function publicNames(src){return[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);}
 eq("generic.public_inventory",publicNames(s),names);eq("actual.public_inventory",publicNames(a),actualNames);
 const helperNames=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 eq("generic.private_inventory",[...s.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),helperNames);
 eq("actual.private_inventory",[...a.matchAll(/^private theorem (\w+)/gm)].length,0);
 for(const n of helperNames){eq("helper.literal_existing."+n,H.block(s,n),H.block(f.helperSource.raw,n));eq("helper.literal_ninth."+n,H.block(s,n),H.block(f.parentSource.raw,n));}
 for(const[key,src,module,imports]of[["generic",s,gm,["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeCutEightNinthObstruction"]],["actual",a,am,["P196.Direct196Nongrowth.GroupThreeCutEightActualNinthObstruction",gm]]]){
  eq(key+".imports",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),imports);
  has(key+".namespace",src,"namespace "+module);has(key+".end",src,"end "+module);
  for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has(key+".option."+opt,src,opt);
  for(const ns of ["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"])C(key+".open."+ns,src.split("\n").some(l=>l.startsWith("open ")&&l.split(/\s+/).includes(ns)));
  C(key+".ordinary_proof",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(src));
 }
 C("actual.canonical_scope",a.includes("open Lychrel196 "));has("actual.guard_scope",a,"open Direct196Nongrowth");
 for(const[key,file]of[["generic_source","source"],["generic_audit","audit"],["generic_metadata","metadata"],["actual_source","actualSource"],["actual_audit","actualAudit"],["actual_metadata","actualMetadata"],["provenance","provenance"]]){
  const p=packet.files.find(x=>x.key===key);C("packet.member."+key,!!p);eq("packet.pin."+key,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},f[file].pin);
 }
 for(const[key,current,old,module]of[["generic",s,f.oldSource.raw,gm],["actual",a,f.oldActual.raw,am]]){
  const span=prov.append_spans[key];eq(key+".append_occurrences",current.split(span).length-1,1);
  eq(key+".whole_byte_inverse",current.replace(span,"\n"),old);
  eq(key+".whole_byte_forward",old.replace("\nend "+module,span+"end "+module),current);
 }
 eq("generic.old_two_declarations",names.slice(0,2).map(n=>H.block(s,n)),names.slice(0,2).map(n=>H.block(f.oldSource.raw,n)));
 eq("actual.old_declaration",H.block(a,actualNames[0]),H.block(f.oldActual.raw,actualNames[0]));
 C("generic.old_audit_literal_prefix",f.audit.raw.startsWith(f.oldAudit.raw));C("actual.old_audit_literal_prefix",f.actualAudit.raw.startsWith(f.oldActualAudit.raw));
 eq("wrap.same_six_binders",gs[2].binders,gs[0].binders);
 let newProof=bodies[0];eq("wrap.proof_edit_count",prov.wrap_derivation_edits.length,7);
 for(const[i,[before,after]]of prov.wrap_derivation_edits.entries()){eq("wrap.unique_forward."+i,newProof.split(before).length-1,1);newProof=newProof.replace(before,after);}
 eq("wrap.exact_proof_forward",newProof,bodies[2]);
 let oldProof=bodies[2];for(const[i,[before,after]]of [...prov.wrap_derivation_edits].reverse().entries()){eq("wrap.unique_inverse."+i,oldProof.split(after).length-1,1);oldProof=oldProof.replace(after,before);}
 eq("wrap.exact_proof_inverse",oldProof,bodies[0]);
 const parentG=H.signature(f.parentSource.raw,"lower_ninth_three_twelve_excluded"),parentA=H.signature(f.actualParent.raw,"actual_lower_ninth_three_twelve_excluded");
 eq("actual.original_seven_binders",as[0].binders,parentA.binders);eq("actual.successor_seven_binders",as[1].binders,as[0].binders);
 eq("actual.entire_ninth_parent",Q(X.project(as[0].result,[1])),Q(X.strip(parentA.result)));
 eq("actual.entire_first_following_parent",Q(X.project(as[1].result,[1])),Q(X.strip(as[0].result)));
 eq("actual.original_room",Q(H.binders(as[0].header,actualNames[0])[5].type),"9≤W");
 eq("actual.original_canonical",Q(H.binders(as[0].header,actualNames[0])[4].type),"Canonical(orbit196(t-3))fW");
 function peelLets(t){t=X.strip(t);const lets=[];for(;;){const m=/^let (\w+) := ([^\n]+)\n\s*/.exec(t);if(!m)break;lets.push({name:m[1],value:m[2].trim()});t=t.slice(m[0].length);}return{lets,body:t.trim()};}
 const ge=peelLets(gs[0].result),ge2=peelLets(gs[2].result);
 eq("generic.same_aliases",ge.lets,[{name:"N",value:"L+3"},{name:"a",value:"nextColumns f L"},{name:"e",value:"nextColumns a (L+1)"},{name:"d",value:"nextColumns e (L+2)"},{name:"u",value:"nextColumns d N"},{name:"r",value:"nextColumns u N"},{name:"q",value:"nextColumns r N"},{name:"s",value:"nextColumns q N"}]);
 eq("wrap.same_aliases",ge2.lets,ge.lets);
 for(const[i,entry]of[[0,ge],[2,ge2]]){const imp1=X.split(entry.body,"→"),imp2=X.split(imp1[1],"→");eq("generic.D0."+i,Q(imp1[0]),"backCarrydN8=0");eq("generic.S8_guard."+i,Q(imp2[0]),Q("_root_.Direct196Nongrowth.DoubleLowGuard (s 8) (carry s 8+carry s (N+1-1-8)) (carry (nextColumns s (N+1)) 8+carry (nextColumns s (N+1)) (N+1-1-8))"));eq("generic.exclusion."+i,Q(imp2[1]),i===0?"f9≠1∧f9≠4":"f9≠10∧f9≠13");}
 for(let i=0;i<2;i++){let t=X.project(as[i].result,[2]);const p=X.split(t,"→"),q=X.split(p[1],"→");eq("actual.conclusion_palindrome."+i,Q(p[0]),"Palindrome(orbit196(t+7))");eq("actual.conclusion_F8."+i,Q(q[0]),"columnSumfW8=10");eq("actual.conclusion_F9."+i,Q(q[1]),i===0?"columnSumfW9≠1∧columnSumfW9≠4":"columnSumfW9≠10∧columnSumfW9≠13");}
 const guardDef=H.block(f.double.raw,"DoubleLowGuard").split("\n\n/--")[0].trimEnd(),guardBody=guardDef.slice(guardDef.indexOf(":=")+2).trim();
 eq("guard.definition",Q(guardBody),Q("a%5=0 ∨ (a%5=1 ∧ 2*s+t≤5) ∨ (a%5=2 ∧ s=0 ∧ t≤1) ∨ (a%5=4 ∧ (s=2 ∨ (s=1 ∧ 1≤t)))"));
 function expandGuards(text,label){const marker="_root_.Direct196Nongrowth.DoubleLowGuard";let count=0,pos=0;for(;;){const at=text.indexOf(marker,pos);if(at<0)break;let end=at+marker.length,args=[];for(let k=0;k<3;k++){while(/\s/.test(text[end]||""))end++;const start=end;C(label+".guard_arg."+count+"."+k,text[end]==="(");let depth=0;do{if(text[end]==="(")depth++;if(text[end]===")")depth--;end++;if(end>text.length)throw Error("Unterminated guard");}while(depth);args.push(text.slice(start,end));}const replacement="("+X.subst(guardBody,{a:args[0],s:args[1],t:args[2]})+")";text=text.slice(0,at)+replacement+text.slice(end);pos=at+replacement.length;count++;}return{text,count};}
 function auditExamples(au){const m=[...au.matchAll(/^example\b/gm)];return m.map((v,i)=>au.slice(v.index,i+1<m.length?m[i+1].index:au.length).trimEnd());}
 const endpoints=[];
 for(const[label,src,au,m,module,sigs,nms,arglists]of[["generic",s,f.audit.raw,meta,gm,gs,names,argumentLists],["actual",a,f.actualAudit.raw,ameta,am,as,actualNames,[actualArguments,actualArguments]]]){
  eq(label+".metadata.source",m.source,f[label==="generic"?"source":"actualSource"].pin);eq(label+".metadata.audit",m.audit,f[label==="generic"?"audit":"actualAudit"].pin);eq(label+".metadata.module",m.module,module);
  eq(label+".metadata.inventory",m.endpoints.map(e=>e.name),nms);
  const examples=auditExamples(au);eq(label+".audit.example_count",examples.length,nms.length);eq(label+".audit.imports",[...au.matchAll(/^import (.+)$/gm)].map(v=>v[1]),[module]);
  for(let i=0;i<nms.length;i++){
   const sig=sigs[i],name=nms[i],ep=m.endpoints[i],arglist=arglists[i],example=examples[i],audsig=H.signature(example.replace(/:=\s*@/,":= by\n exact @"),"",true),expanded=expandGuards(sig.type,label+"."+i);
   eq(label+"."+i+".arguments",H.binders(sig.header,name).map(x=>x.name),arglist);eq(label+"."+i+".metadata_arguments",ep.arguments,arglist);eq(label+"."+i+".arity",ep.argument_count,arglist.length);
   eq(label+"."+i+".full_public_type",Q(ep.complete_type),Q(sig.type));eq(label+"."+i+".full_literal_audit",Q(audsig.type),Q(expanded.text));eq(label+"."+i+".metadata_audit",Q(ep.expanded_audit_type),Q(audsig.type));
   eq(label+"."+i+".fully_qualified_name",ep.fully_qualified_name,module+"."+name);
   const application=example.slice(example.lastIndexOf(":=")).split("\n#check")[0].replace(/^:=\s*/,"").trim();
   eq(label+"."+i+".explicit_full_application",H.words(application),["@"+ep.fully_qualified_name,...arglist]);has(label+"."+i+".print_axioms",example,"#print axioms "+ep.fully_qualified_name);has(label+"."+i+".check",example,"#check @"+ep.fully_qualified_name);
   eq(label+"."+i+".expanded_guard_count",expanded.count,label==="generic"?(i===0||i===2?1:0):1);
   endpoints.push({name:ep.fully_qualified_name,arity:arglist.length,complete_public_header:sig.header,complete_return_type:sig.result,complete_proof:H.block(src,name).slice(sig.header.length),complete_literal_audit:example,guard_expansions:expanded.count});
  }
 }
 const pgCore=X.project(parentG.result,[1]),pgFrame=peelLets(X.project(pgCore,[1])),pgRestriction=peelLets(X.project(pgCore,[2]));
 const guardImp1=X.split(pgRestriction.body,"→"),guardImp2=X.split(guardImp1[1],"→"),restrictions=H.chain(guardImp2[1]),frame=H.chain(pgFrame.body);
 eq("parent.restriction_count",restrictions.length,10);eq("parent.frame_count",frame.length,15);
 eq("parent.R9_rule",Q(restrictions[5]),Q("r 8=9 → f 8=10 ∧ backCarry d N 9=0 ∧ backCarry u N 9=0 ∧ backCarry r N 9=0 ∧ r 8=9 ∧ q 8=9"));
 eq("parent.R10_rule",Q(restrictions[6]),Q("r 8=10 → backCarry r N 9=1"));
 eq("parent.clock",Q(frame[6]),Q("[carry f L,carry a (L+1),carry e (L+2),carry d N,carry u N,carry r N,carry q N]=[1,1,1,0,0,0,1]"));
 for(const[i,t]of[[11,"a 8+10=f 8"],[12,"e 8=f 8"],[13,"d 8+3=f 8"]])eq("parent.upstream."+i,Q(frame[i]),Q(t));
 function conjuncts(t,n){const out=[];for(let i=0;i<n-1;i++){const pair=X.split(t,"∧");out.push(X.strip(pair[0]));t=pair[1];}out.push(X.strip(t));return out;}
 const lowerCase=X.split(frame[14],"∨")[1],lower=conjuncts(lowerCase,16);
 eq("parent.lower_case_count",lower.length,16);
 eq("parent.U8",Q(lower[3]),Q("u 8=2*d 8+backCarry d N 9"));eq("parent.R8",Q(lower[7]),Q("r 8+19=2*u 8+backCarry u N 9"));
 for(const[i,body]of[[0,bodies[0]],[2,bodies[2]]]){
  for(const t of ["GroupThreeCutEightNinthObstruction.lower_ninth_three_twelve_excluded f L hf hL hp h8lo h8hi","have hGen := hParent.1","have hRestricted := hGen.2 hD0 hGuard8","have hA8 : a 8+10=f 8 := hA8Raw","have hE8 : e 8=f 8 := hE8Raw","have hD8 : d 8+3=f 8 := hD8Raw","have hDOne : backCarry d N 8=1 := hUpper.1","exact False.elim hFalse","have hUEight : u 8=14 := by omega","have hULowNine : carry u 9=1 := by omega","obtain ⟨_hf,_hd,_hu,hRBackNine,_hr,_hq⟩ := hRNine hRNineValue","have hRBackNine := hRTen hRTenValue"])has("proof."+i+"."+U.pin(t).git_blob.slice(0,10),body,t);
 }
 // Explicit numeral types are independently regenerated from the local helper formulas.
 const typed=[];
 for(const endpointIndex of [0,2]){
  const body=bodies[endpointIndex],matches=[...body.matchAll(/^[ \t]+(low_bounds|back_bounds|column_equation)[ \t]+[^\n]+$/gm)];
  eq("specializations.count."+endpointIndex,matches.length,22);
  for(const m of matches){
   const call=m[0].trim(),words=H.words(call),starts=[...body.slice(0,m.index).matchAll(/^[ \t]+have \w+\s*:/gm)],start=starts.at(-1)?.index;C("typed.declaration."+typed.length,start!==undefined);
   const declaration=body.slice(start,m.index+m[0].length),dm=/^[ \t]*have (\w+)\s*:\s*([\s\S]*?)\s*:=\s*([\s\S]*)$/.exec(declaration);C("typed.parser."+typed.length,!!dm);
   const name=dm[1],type=dm[2].trim();eq("typed.rhs."+endpointIndex+"."+name,Q(dm[3]),Q(call));
   let expected,q=words[1],width,index;
   if(words[0]==="low_bounds"){index=+words[2];expected="10 * carry "+q+" "+(index+1)+" ≤ "+q+" "+index+" + carry "+q+" "+index+" ∧ "+q+" "+index+" + carry "+q+" "+index+" ≤ 10 * carry "+q+" "+(index+1)+" + 9";}
   else if(words[0]==="back_bounds"){width=words[2];index=+words[3];expected="10 * backCarry "+q+" "+width+" "+index+" ≤ "+q+" "+index+" + backCarry "+q+" "+width+" "+(index+1)+" ∧ "+q+" "+index+" + backCarry "+q+" "+width+" "+(index+1)+" ≤ 10 * backCarry "+q+" "+width+" "+index+" + 9";}
   else{index=+words[2];expected="output "+q+" "+index+" + 10 * carry "+q+" "+(index+1)+" = "+q+" "+index+" + carry "+q+" "+index;}
   C("typed.index."+endpointIndex+"."+name,index===8||index===9);eq("typed.formula."+endpointIndex+"."+name,Q(type),Q(expected));typed.push({endpoint:names[endpointIndex],name,call,type});
  }
  for(const[name,q,width,next,adm,clock]of[["hFA9","f","L","a","hf","hFGrow"],["hAE9","a","(L+1)","e","hAdmA","hAGrow"],["hED9","e","(L+2)","d","hAdmE","hEGrow"]]){
   has("growth.call."+endpointIndex+"."+name,body,"have "+name+" := growth_identity "+q+" "+width+" 9 "+adm+" "+clock+" (by decide) (by omega)");
   has("growth.change."+endpointIndex+"."+name,body,"change "+next+" 9+10*backCarry "+q+" "+width+" 8= output "+q+" 9+"+q+" 8+backCarry "+q+" "+width+" 9 at "+name);
  }
  for(const[name,q,next,adm,clock]of[["hDU9","d","u","hAdmD","hDNG"],["hUR9","u","r","hAdmU","hUNG"]]){
   has("NG.call."+endpointIndex+"."+name,body,"have "+name+" := ng_relation "+q+" N 9 "+adm+" (by omega) "+clock);
   has("NG.change."+endpointIndex+"."+name,body,"change "+next+" 9+10*(carry "+q+" 10+backCarry "+q+" N 9)=2*"+q+" 9+carry "+q+" 9+backCarry "+q+" N 10 at "+name);
  }
 }
 // New arithmetic is a short analytic interval derivation, not a carry census.
 const f8={F:10,A:0,E:10,D:7,low9:[1,0,1,0],back8:[1,0,1,0]};
 eq("interval.column8_A",f8.A+10,f8.F);eq("interval.column8_E",f8.E,f8.F);eq("interval.column8_D",f8.D+3,f8.F);
 for(const [j,value]of [10,0,10,7].entries()){
  eq("interval.low9."+j,[Math.floor(value/10),Math.floor((value+1)/10)],[f8.low9[j],f8.low9[j]]);
  if(j<3)eq("interval.back8."+j,[Math.floor(value/10),Math.floor((value+1)/10)],[f8.back8[j],f8.back8[j]]);
 }
 const cases=[];
 for(const v of [1,4,10,13]){
  const fLowNext=Math.floor((v+1)/10),fOut=(v+1)%10,fBack=Math.floor(v/10);
  eq("F9."+v+".back_bit_independent",[Math.floor(v/10),Math.floor((v+1)/10)],[fBack,fBack]);
  const A=fOut+10+fBack-10,E=A,D=E+1;
  eq("F9."+v+".A_map",A,fOut+f8.F+fBack-10*f8.back8[0]);
  eq("F9."+v+".E_map",E,A+f8.A+0-10*f8.back8[1]);
  eq("F9."+v+".D_map",D,E+1+f8.E+0-10*f8.back8[2]);
  C("F9."+v+".A_E_small",2<=A&&A<=5&&A===E);eq("F9."+v+".low_A_E_next",[Math.floor(A/10),Math.floor((E+1)/10)],[0,0]);
  eq("F9."+v+".back_A_E",[Math.floor(A/10),Math.floor((A+1)/10),Math.floor(E/10),Math.floor((E+1)/10)],[0,0,0,0]);
  C("F9."+v+".D_values",D===3||D===6);eq("F9."+v+".D_low_back",[Math.floor(D/10),Math.floor((D+1)/10)],[0,0]);
  const U=[2*D,2*D+1],uBack=[Math.floor(U[0]/10),Math.floor((U[1]+1)/10)],uLowNext=[Math.floor((U[0]+1)/10),Math.floor((U[1]+1)/10)];
  eq("F9."+v+".U_back_constant",uBack,[D===3?0:1,D===3?0:1]);eq("F9."+v+".U_low_constant",uLowNext,uBack);
  const U8=14,R8=2*U8+uBack[0]-19,R=[2*U[0]+1-20*uBack[0],2*U[1]+2-20*uBack[0]],requiredBack=R8===9?0:1;
  eq("F9."+v+".R8",R8,D===3?9:10);
  const lowTotal=R[0],highTotal=R[1]+1;C("F9."+v+".reflected_R_contradiction",requiredBack===0?lowTotal>=10:highTotal<=9,{R8,R9_interval:R,requiredBack,R9_plus_next_back:[lowTotal,highTotal]});
  cases.push({F9:v,actual_F_carry10:fLowNext,F_output9:fOut,F_back9:fBack,A9:A,E9:E,D9:D,U9_interval:U,U_back9:uBack[0],U_low10:uLowNext[0],R8,R9_interval:R,guard_requires_R_back9:requiredBack,contradiction:requiredBack===0?"R9>=13 but R-back9=0":"R9+next-back<=9 but R-back9=1"});
 }
 // The arbitrary-index K=4 point follows from four NG equations.
 const portSteps=[
 {name:"K",value:4,low:0,back:0,nextLow:0,nextBack:1,out:9},
 {name:"J",value:9,low:1,back:1,nextLow:1,nextBack:1,out:0},
 {name:"C",value:0,low:0,back:0,nextLow:0,nextBack:0,out:0},
 {name:"B",value:0,low:1,back:0,nextLow:0,nextBack:1,out:2}
 ];
 eq("point.K_next_low",Math.floor(4/10),0);eq("point.J_possible_interval",[2*4,2*4+1],[8,9]);
 C("point.J_back_one_forces_nine",8+1<10&&9+1>=10);eq("point.J_low_next",Math.floor((9+1)/10),1);eq("point.C_value",2*9+1+1-10*(1+1),0);
 eq("point.B_interval",[0,1],[0,1]);
 eq("point.B_zero_F_options",[2*0+1,2*0+2],[1,2]);eq("point.B_one_F_options",[2*1+1,2*1+2],[3,4]);
 eq("point.survivor_after_1_3_4",[1,2,3,4].filter(x=>![1,3,4].includes(x)),[2]);
 for(const p of portSteps){eq("point."+p.name+".low",Math.floor((p.value+p.low)/10),p.nextLow);eq("point."+p.name+".back",Math.floor((p.value+p.nextBack)/10),p.back);eq("point."+p.name+".NG",p.out+10*(p.nextLow+p.back),2*p.value+p.low+p.nextBack);}
 const pointExpected="j i=9 ∧ c i=0 ∧ b i=0 ∧ f i=2 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ carry b (i+1)=0 ∧ backCarry k L (i+1)=1 ∧ backCarry j L (i+1)=1 ∧ backCarry c L (i+1)=0 ∧ backCarry b L (i+1)=1";
 eq("point.exact_all_twelve_fields",Q(gs[1].result),Q(pointExpected));
 for(const t of ["rw [hKJ] at ek","rw [hJC] at ej","rw [hCB] at ec","rw [hBF] at eb","exact ⟨hJNine,hCZero,hBZero,hFTwo,hKNext,hJNext,hCNext,hBNext,hKBackNext,hJBackNext,hCBackNext,hBBackNext⟩"])has("point.proof."+U.pin(t).git_blob.slice(0,10),bodies[1],t);
 const bitCases=[{B:4,nextLow:0,F_affine_base:9,excluded:10,requiredNextBack:0},{B:9,nextLow:1,F_affine_base:9,excluded:10,requiredNextBack:0},{B:6,nextLow:0,F_affine_base:13,excluded:13,requiredNextBack:1}];
 for(const p of bitCases){eq("bits."+p.B+".low",Math.floor((p.B+1)/10),p.nextLow);eq("bits."+p.B+".base",2*p.B+1-10*p.nextLow,p.F_affine_base);eq("bits."+p.B+".remaining", [0,1].filter(beta=>p.F_affine_base+beta!==p.excluded),[p.requiredNextBack]);}
 eq("bits.exact_return",Q(gs[3].result),Q("((b i=4 ∨ b i=9) → backCarry b L (i+1)=0) ∧ (b i=6 → backCarry b L (i+1)=1)"));
 has("bits.actual_map_rewrite",bodies[3],"rw [hBF,hLow,hBack] at he");
 // SAME actual row, exact old parent projections, and all seven caller applications.
 const paImp=X.split(X.project(parentA.result,[1]),"→"),paFields=conjuncts(paImp[1],4),forward=peelLets(paFields[3]);
 eq("actual.old_forward.D0",Q(X.project(forward.body,[1])),"backCarrydN8=0");
 has("actual.old_forward.all_guards",X.project(forward.body,[2,1]),"∀ i, i<N+1 → _root_.Direct196Nongrowth.DoubleLowGuard (s i)");
 for(let i=0;i<2;i++){
  const body=abodies[i],prefix=i===0?"hParent":"hParent.1";
  has("actual."+i+".parent_application",body,(i===0?"GroupThreeCutEightActualNinthObstruction.actual_lower_ninth_three_twelve_excluded":actualNames[0])+" t W f ht hf hRoom hPrefix");
  has("actual."+i+".whole_parent",body,"refine ⟨hParent,?_⟩");
  has("actual."+i+".width_projection",body,"obtain ⟨hWidth,_hNotThree,_hNotTwelve⟩ := "+prefix+".2 hPal");
  has("actual."+i+".forward_projection",body,"obtain ⟨_hF8lo,_hF8hi,_hLower,hForward⟩ := "+prefix+".1 hPal");
  has("actual."+i+".canonical_admissible",body,"NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf");
  has("actual."+i+".same_forward",body,"obtain ⟨hD0,hGuards,_hRestrictions⟩ := hForward");
  has("actual."+i+".generic_full_six",body,"GroupThreeCutEightFourFollowing."+names[i===0?0:2]+" (columnSum f W) W hAdm hWidth hPrefix hF8");
  has("actual."+i+".guard8",body,"have hGuard8 := hGuards 8 (by dsimp only [N]; omega)");
  has("actual."+i+".apply_same_D0_G8",body,"exact hNew hD0 hGuard8");
  eq("actual."+i+".same_aliases",peelLets(gs[i===0?0:2].result).lets.map(x=>({name:x.name,value:Q(X.subst(x.value,{L:"W",f:"(columnSum f W)"}))})),[...body.matchAll(/^  let (\w+) := ([^\n]+)/gm)].map(m=>({name:m[1],value:Q(m[2])})));
 }
 for(const t of ["theorem column_equation","theorem back_column_equation","theorem carry_bounded","theorem output_bounded","theorem next_column_overflow_interior","theorem admissible_next","theorem canonical_admissible"])has("Foundation.public_API."+t,f.foundation.raw,t);
 const peer=JSON.parse(f.parentRepro.raw),adj=JSON.parse(f.adjacentRepro.raw);
 eq("reuse.ninth_status",peer.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse.ninth_count",peer.checks,450);eq("reuse.ninth_source",peer.candidate.generic_source,f.parentSource.pin.git_blob);eq("reuse.ninth_actual",peer.candidate.actual_source,f.actualParent.pin.git_blob);
 eq("reuse.adjacent_status",adj.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse.adjacent_count",adj.checks,456);
 const pointBindings=H.binders(gs[1].header,names[1]),bitBindings=H.binders(gs[3].header,names[3]);
 eq("point.domain.low",Q(pointBindings[20].type),"carryki=0∧carryji=1∧carryci=0∧carrybi=1");eq("point.domain.back",Q(pointBindings[21].type),"backCarrykLi=0∧backCarryjLi=1∧backCarrycLi=0∧backCarrybLi=0");
 eq("point.domain.exclusions",Q(pointBindings[23].type),"fi≠1∧fi≠3∧fi≠4");eq("bits.domain.exclusions",Q(bitBindings[10].type),"fi≠10∧fi≠13");
 findings.push(
 {id:"scope",text:"Complete review of the previously author-only60c995 additions and the f88 additive successor: generic arities6/24/6/11 and actual7/7. No previous source suite was executed."},
 {id:"parent_inverse",text:"Removing exactly the appended spans recovers both original source files byte for byte; original generic two audits and actual first audit are literal prefixes."},
 {id:"same_generic_domain",text:"The two F9 exclusion endpoints keep identical six callers, including F8=10 and width at least10. D-back8=0 and the SAME S8 guard remain conclusion-side antecedents."},
 {id:"old_exclusions",text:"F9=1 or4 leads to A9=E9=2 or5 and D9=3 or6. Their necessary U9/R9 intervals contradict the retained R8=9/10 reflected-carry rules."},
 {id:"wrapped_exclusions",text:"F9=10 or13 has actual F-back9=1 and F-output9=F9−9; the growing equations then reach exactly the same A9/E9/D9 intervals. Seven explicit proof edits invert exactly to the old proof."},
 {id:"all_widths",text:"Every new column9 use has room from L≥10 and SAME widths L,L+1,L+2,L+3. Reflected endpoint bits at10 remain actual bounded carries, with no new chosen-width assumption."},
 {id:"literal_indices",text:"Each of the two exclusion proofs has22 explicitly typed low/back/column specializations. Their8→9 and9→10 formulas are regenerated independently from the local helper definitions."},
 {id:"helpers",text:"All seven local private helpers are literal copies of the reviewed helper provider and ninth source. No imported private theorem name is assumed visible."},
 {id:"point_K4",text:"The arbitrary-index four-NG point uses actual low0101 and reflected0100. K=4 and J-back=1 force J=9,C=0; excluding F=1,3,4 selects B=0,F=2."},
 {id:"point_full_ports",text:"The K4 conclusion returns all four next low bits in K/J/C/B order as0,1,0,0 and reflected bits1,1,0,1. Every one of the twelve literal conclusion fields is checked."},
 {id:"bit_lemma",text:"The separate full11 point states B=4 or9⇒next B-back0, and B=6⇒next B-back1, under actual B-low1/back0 and F≠10,13. It is not an unconditional K9=5 theorem."},
 {id:"actual_domain",text:"Both actual endpoints retain t,W,f,t≥3,canonical F at t−3,width≥9 and the exact first8. Palindrome and F8=10 are conclusion-side guards."},
 {id:"actual_parent",text:"The first actual result retains the entire ninth result; the successor retains that entire first-following result. All earlier F8 alternatives and fields remain present."},
 {id:"actual_width",text:"The existing actual palindrome consequence supplies width10 internally before the new generic call. No new public width, carry or future-guard premise is added."},
 {id:"same_row",text:"All eight aliases N/A/E/D/U/R/Q/S are the identical iterated nextColumns values. The old actual forward conjunction supplies D-back8=0 and index8 of the SAME universal S guard."},
 {id:"audit_application",text:"All six imported audit examples fully apply every explicit argument. DoubleLowGuard is independently expanded from its exact definition, including the complete retained actual results."},
 {id:"visibility",text:"Both modules use the correct Foundation/module imports, local DecimalZeroGap and OverflowCarryNormalization openings, and public parent APIs. No scope alias or imported private call was introduced."},
 {id:"reuse",text:"The sealed ninth450/20 and adjacent456/20 records are bound without replay. The adjacent theorem is not a new mathematical premise of this pair."},
 {id:"arithmetic_method",text:"Independent new arithmetic uses four fixed contradiction branches and symbolic NG interval deductions; neither the old740-state projection nor any author builder, census or graph is rerun."},
 {id:"status",text:"SOURCE_ONLY_UNCOMPILED. This report checks source/type/API/algebra and exact bytes; native compilation, kernel replay, original evidence and final admission remain separate."}
 );
 return JSON.stringify({schema:"p196-independent-cut-eight-four-following-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{packet:f.packet.pin,source:f.source.pin,audit:f.audit.pin,actual_source:f.actualSource.pin,actual_audit:f.actualAudit.pin},checks,findings,complete_endpoints:endpoints,typed_specializations:typed,independent_arithmetic:{column8:f8,F9_contradiction_intervals:cases,four_NG_point:portSteps,bit_restrictions:bitCases,census_executed:false},whole_parent_inverses:{source_bytes:true,audit_prefixes:true,actual_complete_results:true,callers_changed:0},reused:{ninth450:f.parentRepro.pin,adjacent456:f.adjacentRepro.pin,replayed:false},reviewer_history:input.reviewer_history,operations:input.operations},null,2)+"\n";
}
