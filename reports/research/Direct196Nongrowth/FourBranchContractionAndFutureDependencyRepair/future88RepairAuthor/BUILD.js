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


function buildFuture88(I) {
  const check = (p,m) => { if(!p) throw Error(m); };
  for(const [k,f] of Object.entries(I.files)) check(JSON.stringify(U.pin(f.raw))===JSON.stringify(f.pin),"input identity "+k);
  const oldSource=I.files.oldSource.raw, oldAudit=I.files.oldAudit.raw;
  const def=I.files.guardDefinition.raw;
  const p=def.indexOf(I.guard_definition_header);
  check(p>=0,"definition header");
  const stop=def.indexOf("\n\n/--",p);
  const rhs=def.slice(p+I.guard_definition_header.length,stop).trim();
  check(rhs===I.guard_rhs,"literal definition RHS");
  function expand(args){
    const m={a:args[0],s:args[1],t:args[2]};
    return "("+rhs.replace(/\b(a|s|t)\b/g,k=>"("+m[k]+")").replace(/\n/g,"\n      ")+")";
  }
  function patch(raw,edits,label,before,after,expected=1){
    const n=raw.split(before).length-1;
    check(n===expected,label+" count "+n+" expected "+expected);
    const at=raw.indexOf(before);
    check(at>=0,label+" location");
    const next=raw.slice(0,at)+after+raw.slice(at+before.length);
    edits.push({label,at_utf16:at,before,after,before_text_pin:U.pin(before),after_text_pin:U.pin(after),whole_before:U.pin(raw),whole_after:U.pin(next)});
    return next;
  }
  function insert(raw,edits,label,at,text){
    const next=raw.slice(0,at)+text+raw.slice(at);
    edits.push({label,at_utf16:at,before:"",after:text,before_text_pin:U.pin(""),after_text_pin:U.pin(text),whole_before:U.pin(raw),whole_after:U.pin(next)});
    return next;
  }
  function invert(raw,edits){
    let x=raw;
    for(const e of [...edits].reverse()){
      check(x.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after,"inverse span "+e.label);
      x=x.slice(0,e.at_utf16)+e.before+x.slice(e.at_utf16+e.after.length);
      check(JSON.stringify(U.pin(x))===JSON.stringify(e.whole_before),"inverse pin "+e.label);
    }
    return x;
  }
  const donorRaw=I.files.guardDonor.raw;
  const donorStart=donorRaw.indexOf("theorem "+I.guard_donor_name);
  check(donorStart>=0,"guard donor location");
  const donorEnd=donorRaw.indexOf("\n\n/--",donorStart);
  check(donorEnd>donorStart,"guard donor boundary");
  const donor=donorRaw.slice(donorStart,donorEnd);
  let helper=donor; const helperEdits=[];
  check(!oldSource.includes(I.private_helper_name),"unique local helper");
  helper=patch(helper,helperEdits,"private marker and unique local name","theorem "+I.guard_donor_name,"private theorem "+I.private_helper_name);
  helper=patch(helper,helperEdits,"expand exact helper guard premise",I.guard_donor_application,expand(I.helper_arguments));
  for(let n=3;n>0;n--)helper=patch(helper,helperEdits,"delete now-redundant unfold "+(4-n),I.helper_unfold_line,"",n);
  check(invert(helper,helperEdits)===donor,"whole helper inverse");
  let source=oldSource,audit=oldAudit;const sourceEdits=[],auditEdits=[];
  source=patch(source,sourceEdits,"remove unrelated D12 import",I.remove_import,"");
  for(const form of I.source_forms){
    source=patch(source,sourceEdits,"expand "+form.label,form.old,expand(form.args));
    if(form.audit)audit=patch(audit,auditEdits,"expand audit "+form.label,form.old,expand(form.args));
  }
  source=patch(source,sourceEdits,"replace sole D12 call",I.replace_callee,I.private_helper_name);
  const marker="theorem "+I.public_endpoints[0].name;
  check(source.split(marker).length===2,"private helper insertion boundary");
  source=insert(source,sourceEdits,"insert literal transported private guard helper",source.indexOf(marker),helper+"\n\n");
  const recoveredSource=invert(source,sourceEdits),recoveredAudit=invert(audit,auditEdits);
  check(recoveredSource===oldSource&&recoveredAudit===oldAudit,"whole source/audit inverse");
  const endpoints=I.public_endpoints.map(e=>{
    const before=H.signature(oldSource,e.name),after=H.signature(source,e.name);
    const auditBefore=H.signature(oldAudit,"audit_"+e.name),auditAfter=H.signature(audit,"audit_"+e.name);
    const args=H.binders(after.header,e.name);
    check(args.length===e.arity,"arity "+e.name);
    let expanded=before.type,expandedAudit=auditBefore.type;
    for(const form of I.source_forms){
      expanded=expanded.split(form.old).join(expand(form.args));
      expandedAudit=expandedAudit.split(form.old).join(expand(form.args));
    }
    check(after.type===expanded,"definition-expanded public type "+e.name);
    check(auditAfter.type===expandedAudit&&auditAfter.type===after.type,"fully imported type "+e.name);
    check(before.result===after.result,"unchanged return "+e.name);
    return {name:I.module+"."+e.name,arity:e.arity,argument_names:args.map(x=>x.name),original_complete_type:before.type,candidate_complete_type:after.type,definition_expanded_original_complete_type:expanded,complete_type_transport:"literal after exact RHS expansion",result_unchanged:true,audit_name:"audit_"+e.name};
  });
  const identities={source:U.pin(source),audit:U.pin(audit)};
  const ledger={schema:"p196-future88-exact-definition-expansion-edits-v1",status:"SOURCE_ONLY_CANDIDATE",original:I.original_selected,candidate:identities,definition:{source:I.files.guardDefinition.pin,header:I.guard_definition_header,literal_rhs:rhs},source_edits:sourceEdits,audit_edits:auditEdits,helper_copy:{source:I.files.guardDonor.pin,original_name:I.guard_donor_name,private_name:I.private_helper_name,original_declaration:donor,candidate_declaration:helper,edits:helperEdits,whole_inverse_exact:true},permitted_changes:"D12 import removal; literal guard RHS expansion; private/name marker; deletion of three unfold lines; one helper insertion and one call-name substitution. Other arithmetic bytes unchanged.",old_selection_unchanged:true,source_selection:false,native:0};
  const inverse={schema:"p196-future88-whole-source-audit-inverse-v1",source:{expected:I.files.oldSource.pin,recovered:U.pin(recoveredSource),exact:recoveredSource===oldSource,complete_recovered_original:recoveredSource},audit:{expected:I.files.oldAudit.pin,recovered:U.pin(recoveredAudit),exact:recoveredAudit===oldAudit,complete_recovered_original:recoveredAudit},helper:{expected:U.pin(donor),recovered:U.pin(invert(helper,helperEdits)),exact:true,complete_recovered_original:invert(helper,helperEdits)},algorithm:"Apply edits in reverse order at their recorded UTF-16 offsets; require literal after-span equality and every whole-before identity.",new_native:0};
  const metadata={schema:"p196-future88-dependency-repair-candidate-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED_NOT_SELECTED",module:I.module,paths:{source:I.source_path,audit:I.audit_path},identities,public_endpoints:endpoints,public_arities:endpoints.map(e=>e.arity),public_arguments:88,imports:I.required_imports,accepted_context:I.accepted_context,context_search:I.files.contextSearch.pin,guard_meaning:"Exact textual definition expansion of the unchanged DoubleLowGuard RHS at each original application; no shadow declaration.",helper_visibility:"private",new_public_results:0,new_arithmetic:0,old_selected_historical_versions:I.original_selected,execution:I.boundary,queue_reconciliation:"365 must reconcile the existing queue and explicitly select any candidate before native work.",unrelated_original13_scope:"433 scope untouched"};
  return {source,audit,ledger:JSON.stringify(ledger,null,2)+"\n",inverse:JSON.stringify(inverse,null,2)+"\n",endpoints:JSON.stringify({schema:"p196-future88-full-applied-public88-types-v1",endpoints},null,2)+"\n",metadata:JSON.stringify(metadata,null,2)+"\n"};
}
