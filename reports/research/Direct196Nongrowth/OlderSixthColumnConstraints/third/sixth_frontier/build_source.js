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


return function build(input) {
 const g=input.generic,a=input.actual;
 const parent=U.signature(input.parent_source,"actual196_older_six_thirteen_excluded");
 const genericSource=g.preamble+g.definitions+g.nongrowing_helper+g.prefix_helper+g.arithmetic+
   "theorem "+g.endpoint+"\n"+g.binders+" :\n"+g.return_type+" := by\n"+g.proof+
   "\n#print axioms "+g.endpoint+"\nend "+g.module+"\n";
 const actualSource=a.preamble+a.helpers+"theorem "+a.endpoint+parent.binderText+
   ":\n    ("+parent.returnType+") ∧\n"+a.extra+" := by\n"+a.proof+
   "\n#print axioms "+a.endpoint+"\nend "+a.module+"\n";
 function body(name){const d=U.decl(g.definitions,name);return d.slice(d.indexOf(":=")+2).trim();}
 function instantiate(s,keys,terms){return U.replaceNames(s,Object.fromEntries(keys.map((k,i)=>[k,terms[i]])));}
 const allKeys=["x","y","z","w","v","lk","lj","lh","lg","bk","bj","bh","bg"];
 const publicKeys=["z","w","v","lh","lg","bh","bg"];
 const allTerms=["(k 5)","(j 5)","(h 5)","(g 5)","(f 5)","(carry k 6)","(carry j 6)","(carry h 6)","(carry g 6)","(backCarry k W 6)","(backCarry j W 6)","(backCarry h W 6)","(backCarry g W 6)"];
 const publicTerms=["(h 5)","(g 5)","(f 5)","(carry h 6)","(carry g 6)","(backCarry h W 6)","(backCarry g W 6)"];
 const actualTerms=["(columnSum c C 5)","(columnSum b B 5)","(columnSum f U 5)","(carry (columnSum c C) 6)","(carry (columnSum b B) 6)","(backCarry (columnSum c C) C 6)","(backCarry (columnSum b B) B 6)"];
 const app1="SixthProfile (k 5) (j 5) (h 5) (g 5) (f 5)\n      (carry k 6) (carry j 6) (carry h 6) (carry g 6)\n      (backCarry k W 6) (backCarry j W 6)\n      (backCarry h W 6) (backCarry g W 6)";
 const app2="PublicSixthProfile (h 5) (g 5) (f 5)\n      (carry h 6) (carry g 6) (backCarry h W 6) (backCarry g W 6)";
 const app3="OlderThirdBranchSixthFrontier.PublicSixthProfile\n        (columnSum c C 5) (columnSum b B 5) (columnSum f U 5)\n        (carry (columnSum c C) 6) (carry (columnSum b B) 6)\n        (backCarry (columnSum c C) C 6) (backCarry (columnSum b B) B 6)";
 const gs=U.signature(genericSource,g.endpoint),as=U.signature(actualSource,a.endpoint);
 let gt=U.one(gs.returnType,app1,"("+instantiate(body("SixthProfile"),allKeys,allTerms)+")","full profile expansion");
 gt=U.one(gt,app2,"("+instantiate(body("PublicSixthProfile"),publicKeys,publicTerms)+")","public profile expansion");
 const oldTmp=input.parent_audit.replace(/^example/m,"theorem audit_binding");
 const oldAud=U.signature(oldTmp.slice(0,oldTmp.lastIndexOf(":="))+" := by\n  skip\n","audit_binding");
 const extraExpanded=U.one(a.extra,app3,"("+instantiate(body("PublicSixthProfile"),publicKeys,actualTerms)+")","actual profile expansion");
 const at="("+oldAud.returnType+") ∧\n"+extraExpanded;
 const genericAudit="import "+g.module+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap\n\nexample"+
   gs.binderText+":\n    "+gt+" :=\n  "+g.module+"."+g.endpoint+" "+gs.names.join(" ")+
   "\n\n#print axioms "+g.module+"."+g.endpoint+"\n";
 const actualAudit="import "+a.module+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory\n"+
   "open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate\nopen P196.Direct196Nongrowth\n\nexample"+
   as.binderText+":\n    "+at+" :=\n  "+a.module+"."+a.endpoint+" "+as.names.join(" ")+
   "\n\n#print axioms "+a.module+"."+a.endpoint+"\n";
 function metadata(part,source,audit,sig,dir) {
  return {
   schema:"p196-full-public-endpoints-v1",module:part.module,status:"SOURCE_ONLY_UNCOMPILED",
   full_endpoint_count:1,public_argument_counts:[sig.names.length],source:H.textPin(source),audit:H.textPin(audit),
   source_path:dir+"/"+part.module.split(".").pop()+".lean.txt",audit_path:dir+"/ImportedAudit.lean.txt",
   literal_imports:[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),
   endpoints:[{name:part.endpoint,fully_qualified_name:part.module+"."+part.endpoint,
     argument_count:sig.names.length,argument_names:sig.names,complete_public_header:sig.header,
     source_type:sig.source_type,definition_expanded_imported_example:audit.slice(audit.indexOf("example"),audit.indexOf("\n#print")).trimEnd()+"\n"}],
   source_dependencies:dir==="generic"?
     [{module:"P196.Foundations.LychrelDigitSums",status:"ACCEPTED_EXISTING_FOUNDATION",source:H.textPin(input.foundation)}]:
     [{module:"P196.Direct196Nongrowth.ActualElevenOlderSixThirteenExclusion",status:"INDEPENDENT_SOURCE_REVIEWED_NATIVE_PENDING",
       source:H.textPin(input.parent_source),audit:H.textPin(input.parent_audit),packet:input.authorities.parent_packet,
       independent:input.authorities.parent_source_review},
      {module:g.module,status:"NEW_SOURCE_ONLY_UNCOMPILED",source:H.textPin(genericSource),audit:H.textPin(genericAudit)}],
   scope:input.scope,whole_parent_preserved:dir==="actual",new_actual_public_hypotheses:0,
   native:0,host:0,provider_original:0,refs:0
  };
 }
 const gm=metadata(g,genericSource,genericAudit,gs,"generic");
 const am=metadata(a,actualSource,actualAudit,as,"actual");
 return {generic_source:genericSource,generic_audit:genericAudit,actual_source:actualSource,actual_audit:actualAudit,
   generic_metadata:gm,actual_metadata:am,generic_metadata_raw:U.json(gm),actual_metadata_raw:U.json(am)};
};
