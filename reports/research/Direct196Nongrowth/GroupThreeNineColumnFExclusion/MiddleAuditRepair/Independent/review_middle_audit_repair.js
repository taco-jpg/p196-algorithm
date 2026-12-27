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

const H=(function(X){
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

return {signature,block,binders,chain,words};
})(X);
const EXPECTED={
  "source": {
    "bytes": 41050,
    "sha256": "789781f5f0e20850c0edb35529bc1d4dfaa1488f381d62d355b633e1123f7a67",
    "git_blob": "46997f0f7052991432dcf40dd6ef9d88623c2eb7"
  },
  "oldAudit": {
    "bytes": 1421,
    "sha256": "4d1399a4d2b3e2759ba4175760425e8182a9798dd6b70120361cd1945740f189",
    "git_blob": "92c8ab1356b6df69f62d01e7393f611baca74b0b"
  },
  "audit": {
    "bytes": 1453,
    "sha256": "c7d57de54ee16cb05b08143d1ea15ef03c38d085d8b1052a6eaabdf7aa3b7df2",
    "git_blob": "d912c669eca24436d93a7b903ccf5e9883856a1b"
  },
  "oldMetadata": {
    "bytes": 2273,
    "sha256": "aa1b5ee68632635b6b779c6036f5cc4e38273757f4af836690cbe28faf50642f",
    "git_blob": "6ebd2ea2df8c65b894eb8e87685a912d267498ff"
  },
  "metadata": {
    "bytes": 2273,
    "sha256": "c7535b95849565b7d3eea1232af18cafaa139b6b43d6d98ad6b43aa85341c03b",
    "git_blob": "652b18d25a6e317ab25fa3894fe5b88aa4731b9d"
  },
  "oldBuilder": {
    "bytes": 11266,
    "sha256": "eb038c078a87911762098eda02c399d51ea58c3357c4d7c4b965565fe7103c1b",
    "git_blob": "286244f9801b364515613ce5e5ccc5cd763407cd"
  },
  "builder": {
    "bytes": 11422,
    "sha256": "5846619bb131dbd71b7b350baae9182df865c2d178b0689ba6913f1fddc9d344",
    "git_blob": "39349c90f3e91a50348e9a25dec444603aab0021"
  },
  "authorInput": {
    "bytes": 461366,
    "sha256": "1ff3c4d043ce998ec2a39eab28dace19e05385832c3103888d238a3135001687",
    "git_blob": "396c34da753da71f93219929b21b39c1299ee73a"
  },
  "provenance": {
    "bytes": 4139,
    "sha256": "6ae40e5f23f17af0037211136e74972a4cd7150b9689524e938e83086908ac80",
    "git_blob": "f1178a609e575ac7f18dcf7806ab33f54c840792"
  },
  "amendment": {
    "bytes": 49127,
    "sha256": "c90ab22971d3ee3dcee1022441d76aca8106b1713a96a2cad0d112751df5e335",
    "git_blob": "205c35bf6781ea14208adb3c2cca65688e11c8c0"
  },
  "reproduction": {
    "bytes": 4215,
    "sha256": "a53289fc2ac5a3285531bc75471801b8e7c9a8e3a554eaf3d81d29bdb310682b",
    "git_blob": "3a21eb5400b28380c227a28a9d2aa1f99c80e2e3"
  },
  "authorReport": {
    "bytes": 10348,
    "sha256": "1bb22b8cb0cda665b03c0aab809ac7a9b7c51251459748b585472db0105c6995",
    "git_blob": "94e8f138bfee44fd899a4ec8d917e250a12040d6"
  },
  "priorPeer": {
    "bytes": 65099,
    "sha256": "01dc4fb24cf306080ef3e72a07a31105afc79fdf2023266756bfe971dbe5fcb1",
    "git_blob": "f1d39e5a1649a78b07879a36d0c91f1820d6fb67"
  },
  "finding": {
    "bytes": 4956,
    "sha256": "7ddaa9b6b4ca24dffe216bebe7d0e9eff56c6378198cb3cc70adb01eb59e9f49",
    "git_blob": "fbeacf3c412bdad95c8573d7192c0a60aebacc83"
  }
};

function reviewMiddleAuditRepair(I){
 const checks=[],findings=[];
 const norm=s=>s.replace(/\s+/g,"");
 function c(name,pass,detail={}){checks.push({name,passed:!!pass,detail});if(!pass)throw Error(JSON.stringify({name,detail}));}
 const ev=x=>typeof x==="string"&&x.length>300?U.pin(x):x;
 function eq(name,a,b){c(name,JSON.stringify(a)===JSON.stringify(b),{actual:ev(a),expected:ev(b)});}
 function same(name,a,b){c(name,norm(a)===norm(b),{actual:U.pin(a),expected:U.pin(b)});}
 function p3(r){return{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob};}
 const F=I.files;
 eq("input schema",I.schema,"p196-middle-audit-independent-supplement-inputs-v1");
 eq("source-only input status",I.status,"SOURCE_ONLY_UNCOMPILED");
 eq("complete raw input set",Object.keys(F).sort(),Object.keys(EXPECTED).sort());
 for(const k of Object.keys(EXPECTED).sort()){eq("full immutable "+k,U.pin(F[k].raw),EXPECTED[k]);eq("declared immutable "+k,F[k].pin,EXPECTED[k]);}
 const source=F.source.raw,old=F.oldAudit.raw,current=F.audit.raw,A=JSON.parse(F.amendment.raw),M=JSON.parse(F.metadata.raw),OM=JSON.parse(F.oldMetadata.raw),R=JSON.parse(F.reproduction.raw);
 const name="f_back_one_a_back_zero_future",full="P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture."+name,args=["f","L","hf","hL","hp","h4","hFBack6","hABack7"],addition=" "+args.join(" ");
 const sig=H.signature(source,name),params=H.binders(sig.header,name);
 eq("unchanged source arity",params.length,8);eq("all argument names",params.map(x=>x.name),args);
 function parse(a){const start=a.indexOf("example"),stop=a.indexOf(" := @",start);if(start<0||stop<0)throw Error("Explicit example form");const prefix=a.slice(start,stop);return{signature:H.signature(prefix+" := by\n","",true),prefix,call:a.slice(stop+4).split("\n")[0].trim(),stop};}
 const oldA=parse(old),newA=parse(current);
 eq("exact audit binder/result prefix unchanged",newA.prefix,oldA.prefix);
 eq("audit binder types match public source",H.binders(newA.signature.header,"example"),params);
 same("audit complete result matches source",newA.signature.result,sig.result);
 eq("old unapplied call reproduced",oldA.call,"@"+full);
 eq("new complete call",newA.call,"@"+full+addition);
 eq("old audit truly binds eight local arguments",H.binders(oldA.signature.header,"example").length,8);
 c("old term omits arguments under explicit example binders",oldA.call==="@"+full&&!oldA.prefix.startsWith("example : ∀"));
 eq("new term supplies exactly eight arguments",H.words(newA.call).slice(1),args);
 c("new term retains explicit constant invocation",newA.call.startsWith("@"+full+" "));
 eq("one-span audit forward",old.replace(" := @"+full+"\n"," := @"+full+addition+"\n"),current);
 eq("one-span audit inverse",current.replace(" := @"+full+addition+"\n"," := @"+full+"\n"),old);
 eq("unique old proof occurrence",old.split(" := @"+full+"\n").length-1,1);
 eq("exact inserted byte count",U.pin(current).bytes-U.pin(old).bytes,U.pin(addition).bytes);
 eq("exact inserted byte count32",U.pin(addition).bytes,32);
 eq("imports retained",[...current.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...old.matchAll(/^import (.+)$/gm)].map(x=>x[1]));
 eq("axiom requests retained",[...current.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[full]);
 eq("Strip selected audit body",A.selected_audit.body,current);
 eq("Strip historical audit body",A.original_audit.body,old);
 eq("Strip unchanged whole source body",A.theorem_source.body,source);
 eq("Strip source record",p3(A.theorem_source.record),F.source.pin);
 eq("Strip original audit record",p3(A.original_audit.record),F.oldAudit.pin);
 eq("Strip current audit record",p3(A.selected_audit.record),F.audit.pin);
 eq("Strip entire public header",A.public_header,sig.header);
 eq("Strip explicit argument order",A.explicit_arguments,args);
 eq("single repair pair",A.inverse.pairs,1);eq("single repair stage",A.inverse.stages,1);eq("single repair position",A.inverse.positions,1);
 const position=A.inverse.stage.positions[0];
 eq("empty old span",position.before,"");eq("exact inserted span",position.after,addition);
 eq("UTF16 position forward",old.slice(0,position.offset_utf16)+addition+old.slice(position.offset_utf16),current);
 eq("UTF8 insertion position",U.pin(old.slice(0,position.offset_utf16)).bytes,position.offset_utf8);
 eq("whole source/public statement unmodified",A.unchanged_source_body&&A.unchanged_public_statement,true);
 eq("mathematical claim unchanged",A.mathematical_claim_change,false);
 eq("no original current execution claimed",A.current_execution,null);
 eq("no actual acceptance claimed",A.current_actual_acceptance,null);
 eq("metadata source unchanged",M.source,F.source.pin);
 eq("metadata current audit selected",M.audit,F.audit.pin);
 const changedMeta=JSON.parse(F.oldMetadata.raw);changedMeta.audit=F.audit.pin;
 eq("metadata differs only by audit pin",M,changedMeta);
 eq("metadata arity retained",M.endpoints[0].arguments,8);
 eq("metadata names retained",M.endpoints[0].argument_names,args);
 same("metadata complete public function type",M.endpoints[0].complete_type,"∀ "+sig.binders.trim()+",\n"+sig.result);
 const before='+sig.returnType+" := @"+module+"."+name+"\\n\\n#print';
 const after='+sig.returnType+" := @"+module+"."+name+" "+sig.names.join(" ")+"\\n\\n#print';
 const anchor='ck("complete literal audit result",U.signature(af,"audit_endpoint").returnType===sig.returnType);\n';
 const newCheck='ck("explicit audit application includes all eight arguments",audit.includes(" := @"+module+"."+name+" "+sig.names.join(" ")+"\\n"));\n';
 eq("builder audit origin unique",F.oldBuilder.raw.split(before).length-1,1);
 eq("builder validation anchor unique",F.oldBuilder.raw.split(anchor).length-1,1);
 eq("builder exact two changes",F.oldBuilder.raw.replace(before,after).replace(anchor,anchor+newCheck),F.builder.raw);
 eq("builder exact inverse",F.builder.raw.replace(after,before).replace(newCheck,""),F.oldBuilder.raw);
 eq("new builder invocation check once",F.builder.raw.split(newCheck).length-1,1);
 for(const[key,path]of [["builder","BUILD_R1.js"],["authorInput","INPUTS.json"],["source","GroupThreeFOneAZeroFuture.lean.txt"],["audit","ImportedAudit.lean.txt"],["amendment","STRIP_AMENDMENT.json"],["metadata","ENDPOINTS_R1.json"],["provenance","PROVENANCE.json"],["authorReport","AUTHOR_REPORT_R1.json"]]){
  const f=R.files.find(x=>x.path===path);c("reproduction member "+path,!!f);eq("reproduction immutable "+path,p3(f),F[key].pin);
 }
 eq("author reproduction binds original builder",R.original_builder,F.oldBuilder.pin.git_blob);
 eq("author reproduction binds old audit",R.original_audit,F.oldAudit.pin.git_blob);
 eq("author reproduction binds selected audit",R.selected_audit,F.audit.pin.git_blob);
 eq("author reproduction binds exact amendment",R.exact_amendment,F.amendment.pin.git_blob);
 eq("author provenance remains exact source",M.source,OM.source);
 eq("author keeps source change false",R.source_and_public_type_changed,false);
 eq("author old peer qualification is explicit",R.previous_peer_scope_qualification,"Retain source/math verdict only; prior audit example omission was not detected by it.");
 const peer=JSON.parse(F.priorPeer.raw),finding=JSON.parse(F.finding.raw),author=JSON.parse(F.authorReport.raw);
 eq("historical peer302 retained",peer.checks_passed,302);eq("historical peer findings16 retained",peer.findings_count,16);
 eq("historical peer binds unchanged source",peer.candidate.source,F.source.pin);
 eq("historical peer binds defective old audit",peer.candidate.audit,F.oldAudit.pin);
 eq("finding binds old audit",finding.audit,F.oldAudit.pin);eq("finding binds unchanged source",finding.source,F.source.pin);
 eq("finding required exact corrected invocation",finding.expected_narrow_correction,newA.call);
 eq("author report selected source",author.source,F.source.pin);eq("author report selected audit",author.audit,F.audit.pin);
 eq("author report97 is provenance only",author.checks.length,97);
 c("author report includes explicit invocation test",author.checks.some(x=>x.name==="explicit audit application includes all eight arguments"&&x.passed));
 findings.push(
  {topic:"Historical coverage correction",result:"The earlier independent302 review compared the full example statement but missed that the example had already bound eight inputs while its proof was the unapplied theorem constant. That audit-invocation coverage was insufficient; the historical report is not rewritten."},
  {topic:"Exact repair",result:"Strip's selected d912 audit appends only the eight required arguments f L hf hL hp h4 hFBack6 hABack7, in order. The unique32-byte insertion and its whole-file inverse are exact."},
  {topic:"Unchanged source",result:"The complete41050-byte46997 source and public full8 type are unchanged. No source/math theorem is re-proved in this supplement."},
  {topic:"Type/application correspondence",result:"All eight local audit binder types match the public theorem, and the repaired explicit @ application supplies those very binders. The full conclusion remains literal."},
  {topic:"Metadata",result:"The endpoint metadata changes only the audit pin. All source, imports, arity, argument names and complete public type remain exact."},
  {topic:"Reproduction",result:"The author builder changes only the audit argument suffix and an explicit completeness check. A two-change forward/inverse is checked statically; its source generator and provenance body remain unchanged. The author builder is not executed."},
  {topic:"Binding",result:"The complete Strip amendment205c, source, historical/current audits, prior302 report, findingfbeacf and selected reproduction3a21 are bound as full immutable raw inputs."},
  {topic:"Scope",result:"This supplement establishes source-level audit invocation correctness. Compilation, original native evidence, axiom observations and actual admission remain pending and separate."}
 );
 return JSON.stringify({schema:"p196-independent-middle-audit-coverage-supplement-v1",status:"PASS_NARROW_AUDIT_APPLICATION_DELTA_ONLY",checks_passed:checks.length,findings_count:findings.length,current:{source:F.source.pin,audit:F.audit.pin,metadata:F.metadata.pin,strip_amendment:F.amendment.pin,author_reproduction:F.reproduction.pin},historical:{audit:F.oldAudit.pin,peer:F.priorPeer.pin,finding:F.finding.pin,peer_source_math_reused:true,old_audit_application_coverage:"INSUFFICIENT; omitted eight arguments were missed"},checks,findings,complete_unchanged_public_header:sig.header,complete_repaired_audit:current,complete_historical_audit:old,explicit_application:{target:full,arguments:params,old_call:oldA.call,new_call:newA.call},one_span_inverse:A.inverse,builder_delta:{before,after,new_check:newCheck,source_generator_replayed:false},reviewer_history:I.reviewer_history,operations:{native:0,host:0,provider_original:0,ref_mutations:0,source_mutations:0,audit_mutations:0,author_builder:0,old_review_suite:0,census:0}},null,2)+"\n";
}
