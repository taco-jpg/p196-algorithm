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

function reviewFoundationImportPair(I){
 const checks=[],findings=[],modules=[];
 const json=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
 function bind(e,n){check(n+" full raw identity",eq(U.pin(e.raw),e.pin),e.pin);return e.raw;}
 const oldPath="P196.Direct196Nongrowth.Foundation",newPath="P196.Foundations.LychrelDigitSums";
 const before="import "+oldPath+"\n",after="import "+newPath+"\n";
 const f=bind(I.foundation,"Foundation"),t=JSON.parse(bind(I.transfer,"current pair transfer")),delta=JSON.parse(bind(I.delta,"author inverse ledger"));
 const prior=JSON.parse(bind(I.prior_uniform_reproduction,"unchanged prior uniform reproduction"));
 check("exact Foundation source pin",I.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("exact established module path",I.foundation_module===newPath);
 check("accepted object reference remains provenance only",I.accepted_object_reference.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&I.accepted_object_reference.reacquired===false);
 check("both target modules present",I.modules.length===2&&t.modules.length===2);
 check("old mathematical review reused without execution",I.prior_uniform_report.git_blob==="aae4d4f9c9de856c001ee021b55f713a7340f791"&&I.replay_old_review===false);
 check("prior reproduction binds the unchanged full report",JSON.stringify(prior).includes(I.prior_uniform_report.git_blob));
 check("prior reproduction binds old uniform source",JSON.stringify(prior).includes("02e41744d0f8c8eea279bac10589e18e749a249a"));
 check("Foundation APIs still present",["namespace DecimalDigits","namespace FoldedDecimal","namespace DecimalZeroGap","namespace OverflowCarryNormalization","theorem forward_trace_unique","theorem carry_congr_upto"].every(x=>f.includes(x)));
 for(const m of I.modules){
  const tag=m.tag,o={},n={};
  for(const k of ["source","metadata","builder","packet"]){o[k]=bind(m.old[k],tag+" old "+k);n[k]=bind(m.current[k],tag+" current "+k);}
  const audit=bind(m.audit,tag+" unchanged complete audit");
  const po=JSON.parse(o.packet),pn=JSON.parse(n.packet),mo=JSON.parse(o.metadata),mn=JSON.parse(n.metadata),record=t.modules.find(x=>x.tag===tag),dr=delta.deltas.find(x=>x.tag===tag);
  check(tag+" exact first old import",o.source.startsWith(before));
  check(tag+" exact first new import",n.source.startsWith(after));
  check(tag+" unique old import",o.source.split(oldPath).length===2);
  check(tag+" unique new import",n.source.split(newPath).length===2);
  check(tag+" exactly one source-line replacement",after+o.source.slice(before.length)===n.source);
  check(tag+" exact whole source inverse",before+n.source.slice(after.length)===o.source);
  check(tag+" source body every byte unchanged",o.source.slice(before.length)===n.source.slice(after.length),U.pin(n.source.slice(after.length)));
  check(tag+" net source change minus one byte",m.current.source.pin.bytes===m.old.source.pin.bytes-1);
  check(tag+" sole corrected import",eq(n.source.match(/^import .*$/gm),["import "+newPath]));
  check(tag+" all module, proof and scope text retained",o.source.slice(o.source.indexOf("\n"))===n.source.slice(n.source.indexOf("\n")));
  check(tag+" no alias remains in current source",!n.source.includes(oldPath));
  check(tag+" frozen audit bytes bound in both packets",po.audit.git_blob===m.audit.pin.git_blob&&pn.audit.git_blob===m.audit.pin.git_blob);
  check(tag+" complete target audit import unchanged",audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+mn.module);
  check(tag+" metadata module unchanged",mn.module===mo.module);
  check(tag+" complete endpoint metadata unchanged",eq(mn.endpoints,mo.endpoints));
  check(tag+" source pin updated exactly",eq(mn.source,m.current.source.pin));
  check(tag+" audit pin unchanged",eq(mn.audit,m.audit.pin));
  check(tag+" sole metadata import corrected",eq(mn.imports,[newPath]));
  const inverse=JSON.parse(n.metadata);inverse.source=mo.source;
  if(Object.prototype.hasOwnProperty.call(mo,"imports"))inverse.imports=mo.imports;else delete inverse.imports;
  check(tag+" whole metadata inverse",json(inverse)===o.metadata);
  const names=mn.endpoints.map(e=>e.name),types=[];
  for(const e of mn.endpoints){
    const a=X.signature(o.source,e.name),b=X.signature(n.source,e.name);
    check(tag+" "+e.name+" whole public header unchanged",a.header===b.header);
    check(tag+" "+e.name+" exact domain unchanged",a.binders===b.binders);
    check(tag+" "+e.name+" exact result unchanged",a.result===b.result);
    check(tag+" "+e.name+" explicit count",U.args(b.header,e.name).length===e.arguments,{arguments:e.arguments});
    check(tag+" "+e.name+" complete audit axiom target",audit.includes("#print axioms "+mn.module+"."+e.name));
    types.push({name:e.name,arguments:e.arguments,complete_public_header:b.header});
  }
  check(tag+" public theorem inventory unchanged",eq(o.source.match(/^theorem [A-Za-z0-9_']+/gm),n.source.match(/^theorem [A-Za-z0-9_']+/gm)));
  check(tag+" builder alias occurrence count",o.builder.split(oldPath).length-1===(tag==="uniform"?3:2));
  let expected=o.builder.split(oldPath).join(newPath),inverseBuilder=n.builder;
  if(tag==="precenter"){
    const a='status:"SOURCE_ONLY; PEER_AND_NATIVE_PENDING"})',b='status:"SOURCE_ONLY; PEER_AND_NATIVE_PENDING",imports:["'+newPath+'"]})';
    check(tag+" exact builder metadata insertion location",expected.split(a).length===2);
    expected=expected.replace(a,b);
    check(tag+" exact inverse insertion location",inverseBuilder.split(b).length===2);
    inverseBuilder=inverseBuilder.replace(b,a);
  }
  check(tag+" complete builder forward edit",expected===n.builder);
  inverseBuilder=inverseBuilder.split(newPath).join(oldPath);
  check(tag+" complete builder inverse",inverseBuilder===o.builder);
  check(tag+" current builder no old alias",!n.builder.includes(oldPath));
  check(tag+" builder source import literal",n.builder.includes("import "+newPath+"\\n"));
  check(tag+" no author builder execution requested",I.execute_author_builders===false);
  for(const k of ["source","metadata","builder"])check(tag+" transfer "+k+" pin",["git_blob","sha256","bytes"].every(p=>record[k][p]===m.current[k].pin[p]));
  check(tag+" current packet history source exact",eq(pn.original_source,m.old.source.pin));
  check(tag+" current packet history packet exact",eq(pn.original_packet,m.old.packet.pin));
  check(tag+" current packet source exact",eq(pn.source,m.current.source.pin));
  check(tag+" delta forward first-line recipe",eq(dr.source.forward,{offset:0,remove:before,insert:after}));
  check(tag+" delta inverse first-line recipe",eq(dr.source.inverse,{offset:0,remove:after,insert:before}));
  check(tag+" delta old/current source pins",eq(dr.source.before,m.old.source.pin)&&eq(dr.source.after,m.current.source.pin));
  check(tag+" source-only status retained",pn.status.startsWith("SOURCE_ONLY"));
  modules.push({tag,module:mn.module,old_source:m.old.source.pin,current_source:m.current.source.pin,audit:m.audit.pin,metadata:m.current.metadata.pin,builder:m.current.builder.pin,source_tail_pin:U.pin(n.source.slice(after.length)),public_types:types});
 }
 const u=JSON.parse(I.modules.find(m=>m.tag==="uniform").current.packet.raw),p=JSON.parse(I.modules.find(m=>m.tag==="precenter").current.packet.raw);
 check("uniform qualification explicit",u.substantive_review.checks===2917&&u.substantive_review.findings===20&&u.substantive_review.scope.includes("old import alias was not bound"));
 check("pre-center substantive review remains separate",p.substantive_review.status==="PRE_CENTER_SUBSTANTIVE_INDEPENDENT_REVIEW_PENDING");
 findings.push(
  "Each Lean source changes exactly its first import line, with a one-byte size decrease and an exact inverse.",
  "The imported dependency is now P196.Foundations.LychrelDigitSums, matching the supplied immutable Foundation source identity.",
  "No alias source or object for P196.Direct196Nongrowth.Foundation is inferred.",
  "Every definition, private helper, proof, option, namespace opening and public statement after the import line remains byte-identical.",
  "The uniform full12 and pre-center full14/full14 domains and conclusions are unchanged.",
  "Both entire imported audits are unchanged; they continue to reference the same public target modules and full endpoint names.",
  "Metadata changes are limited to current source pins and the explicit correct import list; complete inverses reproduce the old bytes.",
  "Builder changes are limited to import literals and the pre-center metadata import field; exact inverses preserve all other builder text.",
  "No source builder, prior mathematical review, symbolic producer, graph, census or native tool was executed by this reviewer.",
  "The prior 2917+20 uniform review remains immutable and is reused only for unchanged mathematical and API bodies. Its old alias-import claim is qualified by this report.",
  "The new pre-center mathematical proof has not been approved by this focused delta review; it requires a separate substantive report.",
  "The historical accepted Foundation object identifier is retained as a supplied provenance reference. This review did not acquire, inspect, compile or replay that object.",
  "The correction resolves the named source import identity gap; successful native elaboration and kernel checking remain separate.",
  "Original source packets and reproduction records remain retained; no failure of native execution is invented."
 );
 return {report:json({schema:"p196-independent-foundation-import-pair-review-v1",status:"PASS_FOCUSED_IMPORT_DELTA_SOURCE_ONLY_UNCOMPILED",passed:true,checks_count:checks.length,findings_count:findings.length,checks,findings,modules,prior_uniform_review:{report:I.prior_uniform_report,reproduction:I.prior_uniform_reproduction.pin,checks:2917,findings:20,replayed:false,qualification:"Unchanged mathematics and API bodies only; no accepted old alias module or object binding was established."},foundation:{source:I.foundation.pin,module:newPath,accepted_object_reference:I.accepted_object_reference},candidate_transfer:I.transfer.pin,actions:{native:0,host:0,provider_original:0,ref:0,author_builder:0,old_math_suite:0,graph:0,census:0}})};
}
