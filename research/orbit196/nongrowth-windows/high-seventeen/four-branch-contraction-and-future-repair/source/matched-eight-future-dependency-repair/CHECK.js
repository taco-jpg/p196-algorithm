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


function checkFuture88(J) {
 const checks=[]; const C=(group,label,ok,evidence)=>checks.push({group,label,pass:!!ok,evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const I=J.build_input,old=I.files.oldSource.raw,oldAudit=I.files.oldAudit.raw;
 const s=J.outputs.source.raw,a=J.outputs.audit.raw,L=JSON.parse(J.outputs.ledger.raw),V=JSON.parse(J.outputs.inverse.raw),M=JSON.parse(J.outputs.metadata.raw),E=JSON.parse(J.outputs.endpoints.raw);
 for(const [k,f] of Object.entries(I.files))C("inputs","exact complete body "+k,eq(U.pin(f.raw),f.pin),f.pin);
 C("inputs","complete saved builder",eq(U.pin(J.builder.raw),J.builder.pin),J.builder.pin);
 for(const [k,f]of Object.entries(J.outputs))C("inputs","exact candidate output "+k,eq(U.pin(f.raw),f.pin),f.pin);
 C("inputs","complete build input bytes",eq(U.pin(JSON.stringify(I,null,2)+"\n"),J.complete_build_input_pin),J.complete_build_input_pin);
 C("inputs","two exact constructions recorded",J.construction_runs===2&&J.construction_outputs_identical===true,{runs:J.construction_runs,identical:J.construction_outputs_identical});
 const definition=I.files.guardDefinition.raw;
 const head="def DoubleLowGuard (a s t : Nat) : Prop :=\n",begin=definition.indexOf(head),end=definition.indexOf("\n\n",begin+head.length);
 const rhs=definition.slice(begin+head.length,end).trim();
 C("definition","exact definition identity",I.files.guardDefinition.pin.git_blob==="a10df83304707039c299ff7737d31a057e5f1749",I.files.guardDefinition.pin);
 C("definition","exact complete RHS",rhs===I.guard_rhs&&rhs===L.definition.literal_rhs,rhs);
 const qual="_root_.Direct196Nongrowth.DoubleLowGuard";
 function readAtom(text,start){
  let p=start;while(/\s/.test(text[p]||"")&&p<text.length)p++;
  if(text[p]==="("){let depth=1,k=p+1;for(;k<text.length&&depth;k++){if(text[k]==="(")depth++;if(text[k]===")")depth--;}if(depth)throw Error("unclosed guard argument");return {text:text.slice(p+1,k-1),end:k};}
  const m=/^[A-Za-z_][A-Za-z0-9_']*/.exec(text.slice(p));if(!m)throw Error("guard argument atom");return{text:m[0],end:p+m[0].length};
 }
 function expandAll(text){
  let rest=text,output="",applications=[];
  for(;;){const at=rest.indexOf(qual);if(at<0){output+=rest;break;}output+=rest.slice(0,at);let p=at+qual.length;const args=[];
   for(let n=0;n<3;n++){const z=readAtom(rest,p);args.push(z.text);p=z.end;}
   const replacement="("+rhs.replace(/\b(a|s|t)\b/g,k=>"("+args[{a:0,s:1,t:2}[k]]+")").replace(/\n/g,"\n      ")+")";
   applications.push({application:rest.slice(at,p),arguments:args,replacement});
   output+=replacement;rest=rest.slice(p);
  }
  return {text:output,applications};
 }
 const expandedOld=expandAll(old),expandedAudit=expandAll(oldAudit);
 C("definition","three source guard applications",expandedOld.applications.length===3,expandedOld.applications);
 C("definition","two imported guard applications",expandedAudit.applications.length===2,expandedAudit.applications);
 const expectedPublic=I.public_endpoints.map(x=>x.name);
 const publicNames=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 C("surface","public declarations unchanged",eq(publicNames,expectedPublic),publicNames);
 const oldPrivate=[...old.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),newPrivate=[...s.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 C("surface","exactly one uniquely named private helper",eq(newPrivate,[...oldPrivate,I.private_helper_name]),{old:oldPrivate,candidate:newPrivate});
 C("surface","no shadow guard definition",!/\b(?:def|abbrev|opaque|axiom)\s+DoubleLowGuard\b/.test(s),true);
 C("surface","no legacy guard constant remains",!s.includes("DoubleLowGuard")&&!a.includes("DoubleLowGuard"),true);
 C("surface","no D12, Double or Scalar import",!/^import .*\.(?:Double|Scalar|SevenFourTwelveObstruction)\s*$/m.test(s),true);
 C("surface","exact two admitted imports",eq(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),I.required_imports),I.required_imports);
 C("surface","audit imports candidate module",a.split("\n")[0]==="import "+I.module,a.split("\n")[0]);
 C("surface","no added unfinished/unsafe proof forms",!/\b(?:sorry|admit|native_decide|implemented_by|unsafe)\b/.test(s)&&!/^axiom\s/m.test(s),true);
 for(const name of oldPrivate)C("old-private-preservation","literal complete declaration "+name,H.block(old,name)===H.block(s,name),{name,old:U.pin(H.block(old,name)),candidate:U.pin(H.block(s,name))});
 let total=0;
 for(const p of I.public_endpoints){
  const ob=H.signature(old,p.name),nb=H.signature(s,p.name),oa=H.signature(oldAudit,"audit_"+p.name),na=H.signature(a,"audit_"+p.name);
  const obinders=H.binders(ob.header,p.name),nbinders=H.binders(nb.header,p.name),abinders=H.binders(na.header,"audit_"+p.name);
  total+=nbinders.length;
  C("public-types","full arity "+p.name,obinders.length===p.arity&&nbinders.length===p.arity&&abinders.length===p.arity,{old:obinders.length,candidate:nbinders.length,audit:abinders.length,expected:p.arity});
  C("public-types","exact definition-expanded type "+p.name,expandAll(ob.type).text===nb.type,{expanded_original:U.pin(expandAll(ob.type).text),candidate:U.pin(nb.type)});
  C("public-types","unchanged conclusion "+p.name,ob.result===nb.result,nb.result);
  C("public-types","source/audit type equality "+p.name,nb.type===na.type,{source:U.pin(nb.type),audit:U.pin(na.type)});
  C("public-types","audit exact old-type expansion "+p.name,expandAll(oa.type).text===na.type,true);
  for(let j=0;j<obinders.length;j++){
   const before=obinders[j],after=nbinders[j],aud=abinders[j];
   C("all-88-parameters",p.name+" argument "+(j+1),before.name===after?.name&&expandAll(before.type).text===after?.type&&eq(after,aud),{old:before,candidate:after,audit:aud});
  }
  const full=I.module+"."+p.name,lines=a.split("\n").filter(line=>line.trim().startsWith("exact "+full+" "));
  const expectedArgs=nbinders.map(x=>x.name);
  C("full-applied-audits","exact argument vector "+p.name,lines.length===1&&eq(lines[0].trim().split(/\s+/).slice(2),expectedArgs),{line:lines[0]||null,args:expectedArgs});
  C("full-applied-audits","fully qualified axiom query "+p.name,a.split("#print axioms "+full).length-1===1,full);
  const expandedBlock=expandAll(H.block(old,p.name)).text.split(I.replace_callee).join(I.private_helper_name);
  C("public-proof-preservation","only prescribed header/local guard/call-name edits "+p.name,expandedBlock===H.block(s,p.name),{old:U.pin(H.block(old,p.name)),expanded:U.pin(expandedBlock),candidate:U.pin(H.block(s,p.name))});
  const eb=E.endpoints.find(x=>x.name===full);
  C("full-type-ledger","complete public type "+p.name,!!eb&&eb.arity===p.arity&&eb.candidate_complete_type===nb.type&&eb.original_complete_type===ob.type&&eb.definition_expanded_original_complete_type===nb.type,eb?{arity:eb.arity,name:eb.name}:null);
 }
 C("public-types","exact88 aggregate arguments",total===88,{total});
 const donorStart=I.files.guardDonor.raw.indexOf("theorem "+I.guard_donor_name),donorEnd=I.files.guardDonor.raw.indexOf("\n\n/--",donorStart);
 const donor=I.files.guardDonor.raw.slice(donorStart,donorEnd),helper=H.block(s,I.private_helper_name);
 C("guard-helper","exact donor source identity",I.files.guardDonor.pin.git_blob==="c1dd7d6af599ff88d30d0fdcd4f7dd1e57e5642c",I.files.guardDonor.pin);
 C("guard-helper","four original helper arguments",H.binders(H.signature(s.replace("private theorem "+I.private_helper_name,"theorem "+I.private_helper_name),I.private_helper_name).header,I.private_helper_name).length===4,true);
 const directExpected=expandAll(donor.split(I.helper_unfold_line).join("")).text.replace("theorem "+I.guard_donor_name,"private theorem "+I.private_helper_name);
 C("guard-helper","whole private helper copy correspondence",helper===directExpected,{donor:U.pin(donor),candidate:U.pin(helper),expected:U.pin(directExpected)});
 const helperApplications=expandAll(donor.slice(0,donor.indexOf(":= by"))).applications;
 C("guard-helper","exact helper substitution a,1+h,t",helperApplications.length===1&&eq(helperApplications[0].arguments,["a","1+h","t"]),helperApplications);
 C("guard-helper","exactly three removed unfold commands",donor.split(I.helper_unfold_line).length-1===3&&!helper.includes("unfold"),3);
 const donorProof=donor.slice(donor.indexOf(":= by")),helperProof=helper.slice(helper.indexOf(":= by"));
 C("guard-helper","proof remainder literal",donorProof.split(I.helper_unfold_line).join("")===helperProof,{old_proof:U.pin(donorProof),new_proof:U.pin(helperProof)});
 C("guard-helper","copied decide/rw/omega commands preserved",(helper.match(/by decide/g)||[]).length===3&&(helper.match(/rw \[hMod\] at hGuard/g)||[]).length===3&&(helper.match(/\n    omega/g)||[]).length===3,true);
 C("guard-helper","one call with four actual arguments",s.includes(I.private_helper_name+"\n      (s i) (backCarry s (L+1) (i+1)) z hGuard'")&&s.split(I.private_helper_name).length-1===2,true);
 C("guard-helper","lower inlet normalization unchanged",s.includes("    simpa only [hSLow] using hGuard"),true);
 C("guard-helper","named local proposition has exact expanded old type",expandAll(old.slice(old.indexOf("  have hGuard'"),old.indexOf("  have hExcluded :="))).text===s.slice(s.indexOf("  have hGuard'"),s.indexOf("  have hExcluded :=")),true);
 function reverse(raw,edits,label){
  let x=raw;
  for(const e of [...edits].reverse()){
   C("inverse",label+" whole after "+e.label,eq(U.pin(x),e.whole_after),e.whole_after);
   C("inverse",label+" exact replaced span "+e.label,x.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after,{at_utf16:e.at_utf16,before:U.pin(e.before),after:U.pin(e.after)});
   x=x.slice(0,e.at_utf16)+e.before+x.slice(e.at_utf16+e.after.length);
   C("inverse",label+" whole before "+e.label,eq(U.pin(x),e.whole_before),e.whole_before);
  }return x;
 }
 C("inverse","six source edit spans",L.source_edits.length===6,L.source_edits.map(x=>x.label));
 C("inverse","two audit edit spans",L.audit_edits.length===2,L.audit_edits.map(x=>x.label));
 C("inverse","five helper transport spans",L.helper_copy.edits.length===5,L.helper_copy.edits.map(x=>x.label));
 C("inverse","whole exact source inverse",reverse(s,L.source_edits,"source")===old,I.files.oldSource.pin);
 C("inverse","whole exact audit inverse",reverse(a,L.audit_edits,"audit")===oldAudit,I.files.oldAudit.pin);
 C("inverse","whole exact helper inverse",reverse(helper,L.helper_copy.edits,"helper")===donor,U.pin(donor));
 C("inverse","inverse archive preserves both originals",V.source.complete_recovered_original===old&&V.audit.complete_recovered_original===oldAudit&&V.helper.complete_recovered_original===donor,true);
 const root54=JSON.parse(I.files.root54Admission.raw),current32=JSON.parse(I.files.current32Admission.raw);
 C("admitted-context","Root54 exact source",typeof root54.source==="string"&&root54.source===I.files.root54Source.raw,I.files.root54Source.pin);
 C("admitted-context","Root54 admission scope",root54.status==="ADMITTED_EXACT_CONDITIONAL_THREE_PUBLICS_FULL54"&&root54.accepted_context.admitted_source===I.files.foundationSource.pin.git_blob,{admission:I.files.root54Admission.pin,status:root54.status});
 C("admitted-context","Current32 exact source",eq(current32.source,I.files.current32Source.pin),I.files.current32Source.pin);
 C("admitted-context","Current32 admission scope",current32.status==="ADMITTED_EXACT_CONDITIONAL_FULL32_ELEVEN_FIELDS"&&current32.accepted_context.admitted_source===I.files.foundationSource.pin.git_blob,{admission:I.files.current32Admission.pin,status:current32.status});
 for(const k of ["root54Source","current32Source"])C("admitted-context",k+" only Foundation import",eq(I.files[k].raw.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]),I.files[k].pin);
 C("admitted-context","Foundation only Std import",eq(I.files.foundationSource.raw.split("\n").filter(x=>x.startsWith("import ")),["import Std"]),I.files.foundationSource.pin);
 C("admitted-context","no accepted proof or objects rerun",I.boundary.old_suite_replay===0&&I.boundary.native===0&&I.boundary.host===0&&I.boundary.objects===null,true);
 C("metadata","candidate output identities",eq(M.identities,{source:U.pin(s),audit:U.pin(a)}),M.identities);
 C("metadata","original selection remains historical",M.old_selected_historical_versions.source.git_blob==="b5d9274afa58b7a639de799f727d862b8e760b2f"&&M.old_selected_historical_versions.audit.git_blob==="e37e6ceb0cbb7a95877f3c6af65d217c50466977"&&M.execution.source_selection===false,M.old_selected_historical_versions);
 C("metadata","source-only and null execution",M.status==="SOURCE_ONLY_UNCOMPILED_NOT_SELECTED"&&M.execution.actual_execution===null&&M.execution.claim===null&&M.execution.run===null&&M.execution.cost===null&&M.execution.objects===null,M.execution);
 C("metadata","public88 exact metadata",eq(M.public_arities,[20,21,47])&&M.public_arguments===88&&M.new_public_results===0&&M.new_arithmetic===0,{arities:M.public_arities,arguments:M.public_arguments});
 C("context-search","all10 exact bounded records",JSON.parse(I.files.contextSearch.raw).examined_records.length===10&&JSON.parse(I.files.contextSearch.raw).bounded_conclusion.qualification.includes("does not establish global absence"),I.files.contextSearch.pin);
 const findings=[
  "Original public20/21/47 names, all88 parameters, conclusions, maps, clocks, rooms and carries are preserved after exact DoubleLowGuard RHS expansion.",
  "All13 old private declarations are byte-identical; no old arithmetic proof or solver suite was rerun.",
  "D12 import is removed; the only imports are admitted SevenThreeForwardObstruction and MatchedEightCurrentPorts, each importing the accepted Foundation.",
  "Three original source guard applications and two audit guard applications are replaced by literal definition expansion with explicit argument parentheses.",
  "The new private helper is copied from the exact D12 public4; only private/name marker, expanded guard premise and three unfold-line deletions differ.",
  "The sole D12 theorem call retains all four arguments under the local helper name.",
  "No original-name shadow DoubleLowGuard, Double/Scalar import, new public endpoint, stronger guard or extra caller is introduced.",
  "All3 imported audit wrappers retain complete20/21/47 applications and fully qualified axiom queries.",
  "Recorded source/audit/helper edits invert whole-exactly to the original saved bytes.",
  "Root54 and Current32 exact admitted source receipts are bound; binary objects were not reacquired or replayed.",
  "The ten-record bounded context-search report records the unresolved old Double/Scalar object join without asserting global absence.",
  "Two complete candidate constructions are byte-identical; this report is source/type/transport checking, not Lean compilation.",
  "Original selected b5d927/e37 bytes remain historical; candidate selection requires365 queue reconciliation.",
  "Actual execution, claim, run, cost and object bindings remain null; no compiler, native, host, activation or registry operation occurs."
 ];
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196-future88-literal-dependency-repair-author-report-v1",status:failed.length?"FAIL_SOURCE_TRANSPORT_CHECK":"PASS_SOURCE_TRANSPORT_CHECK_ONLY",source:U.pin(s),audit:U.pin(a),check_count:checks.length,finding_count:findings.length,failed_count:failed.length,failed,findings,checks,arities:[20,21,47],arguments:88,original_selected:I.original_selected,new_mathematical_suites:0,old_suite_replays:0,native:0,compiler:0,host:0,source_selection:false,limitations:"Literal source/type/audit/proof transport and identity checks only. Independent transport review and native owner selection remain separate."};
}
