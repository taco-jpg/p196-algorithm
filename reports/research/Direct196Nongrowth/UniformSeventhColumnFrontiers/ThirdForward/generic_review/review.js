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
return function reviewThirdForwardSeventh(input){
 const i=input.items,checks=[],findings=[];
 const check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const norm=s=>s.replace(/\s+/g,"");
 const ids={source:"99c078fbd8fa40cf2faa2b5f4e694a65cfaa69a2",audit:"b9fdb4bb5bfd537ed7bd887edccb54cf5ae09763",metadata:"0f8a26adcd91407fa38f2bc4e36bd5963d83e924",builder:"0b30ce462c7930f518b160048ee8d63433c04ba5",builder_input:"b337884c43f679b817def25368d04b6133574fe2",data:"51256105c0563734d8daec8bb5e3c9d989130224",data_program:"f547981ad197fb85416022cbf099eb13dbfde4e2",packet:"61d84349e37c29be86e590889248d466499ed62a",author_report:"9b76e576468762e70783a4afd7f6d5ebbc99234c",author_repro:"bf900e40f9f26df6acdd2186b3604b2bb0ed11df",parent_source:"33125dacccdaf4874dd1522b1428fbd35e5dc9d4",parent_audit:"7b23bebb5c23a6ecddb73150f90b1e925e63c8ad",parent_review:"c0d654a2bebf9e5157f1d50c0ff56b40fcd0e3f3",prior_data:"82e8b7435855b453290ac086300f1a5c221cb0bf",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
 check("input_schema",input.schema==="p196-third-forward-seventh-independent-input-v1",input.schema);
 for(const[k,v]of Object.entries(ids))check("identity_"+k,U.pin(i[k]).git_blob===v,U.pin(i[k]));
 const p=JSON.parse(i.packet),md=JSON.parse(i.metadata),pr=JSON.parse(i.parent_review),ar=JSON.parse(i.author_report),data=JSON.parse(i.data),prior=JSON.parse(i.prior_data),bi=JSON.parse(i.builder_input);
 check("source_packet_scope",p.full_arguments===34&&p.native===0&&p.files.length===14,{full:p.full_arguments,files:p.files.length,status:p.status});
 for(const k of["source","audit","metadata","builder","builder_input","data","data_program","author_report","author_repro"]){
  const pin=U.pin(i[k]),entry=p.files.find(f=>f.git_blob===pin.git_blob);
  check("packet_member_"+k,entry&&entry.bytes===pin.bytes&&entry.sha256===pin.sha256,entry||null);
 }
 check("source_only_metadata",md.status==="SOURCE_ONLY_UNCOMPILED"&&md.provenance.native===0,md.status);
 check("parent_review_scope",pr.passed===935&&pr.findings.length===24&&pr.qualification.native===0,{passed:pr.passed,findings:pr.findings.length});
 check("parent_review_sources",pr.source_pins.generic_source.git_blob===ids.parent_source&&pr.source_pins.generic_audit.git_blob===ids.parent_audit,pr.source_pins);
 check("author_record_scope",ar.checks_passed===81&&ar.findings_count===12&&ar.native===0,{passed:ar.checks_passed,findings:ar.findings_count,replayed:false});
 const name="residual_third_forward_seventh_frontier",oldName="residual_third_column_seven";
 const g=X.signature(i.source,name),ga=X.signature(i.audit,"",true),pg=X.signature(i.parent_source,oldName);
 const d=U.declarations(i.source),pd=U.declarations(i.parent_source),proof=d[name].body;
 const args=U.args(g.header,name),oldArgs=U.args(pg.header,oldName),extra=["k","hm","hk","hMGrow","hMK7","hMLow6","hMChoice","hKBack7"];
 check("exact_full34",args.length===34&&canon(args)===canon(oldArgs.concat(extra)),args);
 check("metadata_arguments",canon(md.arguments)===canon(args)&&md.public_arguments===34,md.arguments);
 check("metadata_result_exact",md.result===g.result,U.pin(g.result));
 check("full_audit_domain",ga.binders===g.binders,U.pin(g.binders));
 check("full_literal_audit_result",ga.result===g.result,U.pin(ga.result));
 check("complete_audit_application",i.audit.includes("exact "+md.module+"."+name+" "+args.join(" ")),args);
 check("audit_axiom_target",i.audit.includes("#print axioms "+md.module+"."+name),md.module+"."+name);
 check("parent_result_first_conjunct",X.strip(X.project(g.result,[1]))===X.strip(pg.result),U.pin(pg.result));
 function groups(s){const out=[];let depth=0,start=-1;for(let n=0;n<s.length;n++){if(s[n]==="("){if(depth++===0)start=n;}else if(s[n]===")"&&--depth===0)out.push(s.slice(start,n+1));}if(depth)throw Error("Unbalanced binders");return out;}
 const parentGroups=groups(pg.binders),newGroups=groups(g.binders);
 check("parent_domain_retained",canon(newGroups.slice(0,parentGroups.length).map(norm))===canon(parentGroups.map(norm)),{groups:parentGroups.length,args:oldArgs.length});
 const exactExtras=["(k : Nat → Nat)","(hm : Admissible Q m)","(hk : Admissible (Q+1) k)","(hMGrow : carry m Q = 1)","(hMK7 : nextColumns m Q 7 = k 7)","(hMLow6 : carry m 6 = 1)","(hMChoice : m 6 = 8 ∨ m 6 = 17)","(hKBack7 : backCarry k (Q+1) 7 = 0)"];
 check("only_eight_explicit_extra_arguments",canon(newGroups.slice(parentGroups.length).map(norm))===canon(exactExtras.map(norm)),exactExtras);
 check("no_J_or_C7_premise",!/\b(?:j|c|J|C)\b/.test(newGroups.slice(parentGroups.length).join(" ")),true);
 const helpers=Object.entries(d).filter(([,v])=>v.private);
 check("literal_helper_count",helpers.length===12,helpers.map(([n])=>n));
 for(const[n,v]of helpers)check("literal_helper_"+n,pd[n]&&v.text===pd[n].text,U.pin(v.text));
 const previousPrelude=pd[oldName].body.slice(pd[oldName].body.indexOf("  have hQ"),pd[oldName].body.indexOf("  have hNotNine"));
 const currentPrelude=proof.slice(proof.indexOf("  have hQ"),proof.indexOf("  have lm6"));
 check("literal_parent_arithmetic_prelude",currentPrelude===previousPrelude,U.pin(currentPrelude));
 check("literal_parent_call",proof.includes("x w v s m P Q hx hw hv hs hroom hwidth hxg hwng hvng hsng hxw hwv hvs hsm hwp hvp hsp hm5 hxlast\n  refine ⟨hOld, ?_⟩"),true);
 check("Foundation_scope",i.source.includes("OverflowCarryNormalization CarryHistory DecimalZeroGap")&&i.audit.includes("OverflowCarryNormalization CarryHistory DecimalZeroGap"),true);
 for(const[k,s]of[["source",i.source],["audit",i.audit]]){
  check("options_"+k,s.includes("set_option autoImplicit false")&&s.includes("set_option maxHeartbeats 4000000"),true);
  check("source_policy_"+k,!/\b(?:sorry|admit|native_decide)\b|\baxiom\s+[A-Za-z_]/.test(s),true);
 }
 check("sole_direct_import",i.source.split("\n").filter(s=>s.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.ResidualThirdColumnSeven",true);
 const changed=norm(proof);
 for(const q of["x","w","v","s"])for(const n of[6,7]){
  const L=q==="x"?"P":"Q",n1=n+1;
  const low="change10*carry"+q+n1+"≤"+q+n+"+carry"+q+n+"∧"+q+n+"+carry"+q+n+"≤10*carry"+q+n1+"+9at";
  const back="change10*backCarry"+q+L+n+"≤"+q+n+"+backCarry"+q+L+n1+"∧"+q+n+"+backCarry"+q+L+n1+"≤10*backCarry"+q+L+n+"+9at";
  check("literal_low_index_"+q+n,changed.includes(low),{q,n,next:n1});
  check("literal_back_index_"+q+n,changed.includes(back),{q,n,next:n1});
 }
 for(const q of["w","v","s"])for(const n of[6,7]){
  const shape="changenextColumns"+q+"Q"+n+"+10*(carry"+q+(n+1)+"+backCarry"+q+"Q"+n+")=2*"+q+n+"+carry"+q+n+"+backCarry"+q+"Q"+(n+1)+"at";
  check("literal_ng_balance_"+q+n,changed.includes(shape),{q,n});
 }
 for(const n of[6,7]){
  check("new_M_low_index_"+n,changed.includes("change10*carrym"+(n+1)+"≤m"+n+"+carrym"+n+"∧m"+n+"+carrym"+n+"≤10*carrym"+(n+1)+"+9at"),n);
  check("new_M_back_index_"+n,changed.includes("change10*backCarrymQ"+n+"≤m"+n+"+backCarrymQ"+(n+1)+"∧m"+n+"+backCarrymQ"+(n+1)+"≤10*backCarrymQ"+n+"+9at"),n);
 }
 check("new_K_reflected_index",changed.includes("change10*backCarryk(Q+1)7≤k7+backCarryk(Q+1)8∧k7+backCarryk(Q+1)8≤10*backCarryk(Q+1)7+9at"),true);
 check("actual_K_upper_from_back0",proof.includes("rw [hKBack7] at bk7\n  have hkUpper : k 7 ≤ 9 := by omega"),true);
 check("growing_M_uses_previous_reflection",proof.includes("have em7 := growing_emission_seven m Q hQ hMGrow")&&proof.includes("have rm6 := back_column_equation m Q 6 hm.2.2.2.1"),true);
 check("exact_M_growth_balance",changed.includes("k7+10*(carrym8+backCarrymQ6)=m7+carrym7+m6+backCarrymQ7"),true);
 check("M_choice_case_split",proof.includes("rcases hMChoice with hM8 | hM17"),true);
 check("M17_not_excluded",proof.includes("refine Or.inr ⟨hM17,hx9',hw9',hv9',hs18")&&g.result.includes("m 6 = 17 ∧"),true);
 check("inherited_X14_exclusion_scoped",proof.includes("(hOld.2.2.2.2 hx14).1"),"Only X6=14 is incompatible with this M17 branch because the parent forcesM6=18.");
 const foundationHeaders={};
 for(const n of["column_equation","back_column_equation","carry_bounded","backCarry_bounded","folded_emission_overflow","output_bounded"]){
  foundationHeaders[n]=X.signature(i.foundation,n).header;check("foundation_api_"+n,foundationHeaders[n].length>40,U.pin(foundationHeaders[n]));
 }
 const rebuilt=new Function(i.builder)()(bi);
 check("builder_parent_exact",bi.parent_source===i.parent_source&&bi.parent_pin.git_blob===ids.parent_source,bi.parent_pin);
 check("whole_source_reconstruction",rebuilt.source===i.source,U.pin(rebuilt.source));
 check("whole_audit_reconstruction",rebuilt.audit===i.audit,U.pin(rebuilt.audit));
 check("endpoint_reconstruction",canon(rebuilt.endpoint)===canon({module:md.module,name:md.name,arguments:md.arguments,groups:md.groups,result:md.result,public_arguments:md.public_arguments}),md.public_arguments);
 check("provenance_reconstruction",canon(rebuilt.provenance)===canon(md.provenance),md.provenance);
 const produced=new Function(i.data_program)()(prior);
 check("complete_new_DATA_reproduction",JSON.stringify(produced,null,2)+"\n"===i.data,U.pin(i.data));
 check("new_DATA_counts",data.counts.all===36&&data.counts.M8===16&&data.counts.M17===20&&data.counts.distinct_prior===10,data.counts);
 const bits=[0,1],independent=[];
 for(let index=0;index<prior.column7.rows.length;index++){
  const r=prior.column7.rows[index],z=r.six.M6;if(z!==8&&z!==17)continue;
  for(const lowM7 of bits){if(z+1-10*lowM7<0||z+1-10*lowM7>9)continue;
   for(const backM6 of bits)for(const backM7 of bits)for(const backM8 of bits){
    const b6=z+backM7-10*backM6,b7=r.M7+backM8-10*backM7;
    if([b6,b7].some(x=>x<0||x>9))continue;
    for(const lowM8 of bits){const o7=r.M7+lowM7-10*lowM8;if(o7<0||o7>9)continue;
     const K7=o7+b6;
     for(const backK8 of bits){if(K7+backK8>9)continue;
      independent.push({index,prior:r,lowM7,backM8,backM7,backM6,K7,backK8});
     }
    }
   }
  }
 }
 check("independent_complete_linear_extensions",canon(independent.map(canon).sort())===canon(data.rows.map(canon).sort()),{rows:independent.length,method:"Distinct linear output/carry equations; no division-form producer reuse."});
 function splitMaybe(s,op){try{return X.split(s,op);}catch(e){if(String(e).includes("Missing top-level"))return null;throw e;}}
 function value(s){if(!/^[\d\s()+*]+$/.test(s))throw Error("Unsubstituted arithmetic:"+s);return new Function("return ("+s+");")();}
 function holds(s){s=X.strip(s);for(const op of["→","∨","∧"]){const a=splitMaybe(s,op);if(a){const left=holds(a[0]);return op==="→"?!left||holds(a[1]):op==="∨"?left||holds(a[1]):left&&holds(a[1]);}}
  for(const op of["≠","≤","<","="]){const a=splitMaybe(s,op);if(a){const l=value(a[0]),r=value(a[1]);return op==="≠"?l!==r:op==="≤"?l<=r:op==="<"?l<r:l===r;}}
  throw Error("Unknown proposition:"+s);
 }
 function instantiate(s,a){
  const r=a.prior;
  const low=(q,n)=>q==="m"?(n===6?1:n===7?a.lowM7:Math.floor((r.M7+a.lowM7)/10)):n===6?r.six.low6[q.toUpperCase()]:n===7?r.six.low7[q.toUpperCase()]:r.low8[q.toUpperCase()];
  const back=(q,n)=>q==="k"?(n===7?0:a.backK8):q==="m"?(n===6?a.backM6:n===7?a.backM7:a.backM8):n===6?r.six.back6[q.toUpperCase()]:n===7?r.six.back7[q.toUpperCase()]:r.back8[q.toUpperCase()];
  const coefficient=(q,n)=>q==="k"?a.K7:n===6?r.six[q.toUpperCase()+"6"]:r[q.toUpperCase()+"7"];
  return s.replace(/\bbackCarry\s+([xwvsmk])\s+(?:P|Q|\(Q\s*\+\s*1\))\s+([678])\b/g,(_,q,n)=>String(back(q,+n))).replace(/\bcarry\s+([xwvsm])\s+([678])\b/g,(_,q,n)=>String(low(q,+n))).replace(/\b([xwvsmk])\s+([67])\b/g,(_,q,n)=>String(coefficient(q,+n)));
 }
 const patterns={M8:0,M17_X10_M9:0,M17_X10_M10:0,M17_X11_M9:0};
 const rowEvidence=[];
 for(let n=0;n<data.rows.length;n++){
  const a=data.rows[n],r=a.prior,z=r.six.M6,lowM8=Math.floor((r.M7+a.lowM7)/10);
  check("row_"+n+"_prior_exact",canon(r)===canon(prior.column7.rows[a.index]),{index:a.index});
  check("row_"+n+"_M_low6",z+1-10*a.lowM7>=0&&z+1-10*a.lowM7<=9,{M6:z,low6:1,low7:a.lowM7});
  check("row_"+n+"_M_back6",z+a.backM7-10*a.backM6>=0&&z+a.backM7-10*a.backM6<=9,{back6:a.backM6,back7:a.backM7});
  check("row_"+n+"_M_back7",r.M7+a.backM8-10*a.backM7>=0&&r.M7+a.backM8-10*a.backM7<=9,{M7:r.M7,back7:a.backM7,back8:a.backM8});
  check("row_"+n+"_M_growth7",a.K7+10*(lowM8+a.backM6)===r.M7+a.lowM7+z+a.backM7,{K7:a.K7,low8:lowM8});
  check("row_"+n+"_K_back7",a.K7+a.backK8<=9,{back7:0,back8:a.backK8,K7:a.K7});
  const literal=instantiate(g.result,a);
  check("row_"+n+"_whole_declared_type",holds(literal),U.pin(literal));
  check("row_"+n+"_whole_literal_audit",holds(instantiate(ga.result,a)),true);
  if(z===8)patterns.M8++;else patterns["M17_X"+r.X7+"_M"+r.M7]++;
  rowEvidence.push({row:n,index:a.index,M6:z,X7:r.X7,W7:r.W7,V7:r.V7,S7:r.S7,M7:r.M7,K7:a.K7,Mback6:a.backM6,Mback7:a.backM7,Mback8:a.backM8,Kback8:a.backK8,whole_public_result:true});
 }
 check("all_three_M17_patterns_retained",patterns.M17_X10_M9===8&&patterns.M17_X10_M10===4&&patterns.M17_X11_M9===8,patterns);
 check("M8_phase6_frame",data.rows.filter(a=>a.prior.six.M6===8).every(a=>a.prior.X7===6+9*a.prior.six.back7.X&&a.prior.low8.X===a.prior.six.back7.X&&a.prior.low8.W===0&&a.prior.low8.V===0&&a.prior.low8.S===1&&a.prior.back8.W===1&&a.prior.back8.V===1&&a.prior.back8.S===1),16);
 findings.push(
  "The reviewed source and audit remain unchanged; this is independent source/API/local-mathematics review, not Lean native acceptance.",
  "The entire parent26 result is retained as the first conjunct, with all26 original hypotheses preserved.",
  "Exactly eight explicit M/K arguments are appended; the interface contains no J/C column7 or actual-current-six premise.",
  "The actual M6 low carry1 and M6=8-or17 are explicit conditional hypotheses, not conclusions derived here from actual196.",
  "All12 private helpers and the7838-byte inherited arithmetic prelude are byte-exact parent copies.",
  "The parent935+24 review is bound and reused without rerunning its old certificate or arithmetic suite.",
  "Every new specialized low/reflected equation normalizes6→7 and7→8 explicitly before omega.",
  "M→K is growing: column7 uses M's column7 output plus reflected column6, not same-index nongrowing transport.",
  "The actual K reflected carry at7 is explicitly0; its column equation supplies K7≤9.",
  "The complete linear-equation extension independently reproduces the36 division-form states:16 forM6=8 and20 forM6=17.",
  "The evaluator checks the entire declared public result and complete imported audit result on every retained local state.",
  "M6=8 gives X6/W6/V6/S6=12/2/6/13, W7=V7=S7=9, M7=0 andK7=8.",
  "The M6=8 result supplies the actual phase6 X frame, including lowX8=backX7 and the full W/V/S low/reflected8 ports.",
  "M6=17 is retained. It gives X6/W6/V6/S6=9/9/9/18 and three complete column7 patterns.",
  "The three M17 patterns are X7/W7/V7/S7/M7=10/0/2/4/9,10/0/2/4/10,11/1/4/9/9.",
  "M7=9 preserves K7=7+backM8; M7=10 forces K7=9 andbackK8=0.",
  "The branch-specific M-back6 values are derived from the new explicit M6 branch and actual carry equations; no universal free-port identification is made.",
  "The full34 expanded audit has exactly the source's domain and complete result, with the exact34-argument theorem application.",
  "The source builder reproduces both complete Lean files and endpoint metadata; the author81+12 record is bound but not relabeled as an independent verdict.",
  "These local states make no complete-word or actual196 realization claim, no M17 exclusion, and no change to fixed15 native scope."
 );
 return{schema:"p196-third-forward-seventh-independent-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_LOCAL_MATHEMATICS_NATIVE_PENDING",reviewer:"verification_route",passed:checks.length,findings,checks,packet:U.pin(i.packet),module:md.module,endpoint:name,arguments:args,source:U.pin(i.source),audit:U.pin(i.audit),complete_public_header:g.header,complete_literal_audit:ga.header,parent:{source:U.pin(i.parent_source),audit:U.pin(i.parent_audit),review:U.pin(i.parent_review),passed:935,findings:24,reused_without_rerun:true},copied_helpers:helpers.map(([n,v])=>({name:n,pin:U.pin(v.text)})),copied_prelude:U.pin(currentPrelude),independent_local_data:{counts:data.counts,patterns,complete_linear_extensions:independent.length,rows:rowEvidence,prior_data:U.pin(i.prior_data),new_data:U.pin(i.data)},foundation_headers:foundationHeaders,author:{report:U.pin(i.author_report),passed:81,findings:12,report_replayed:false,whole_source_and_audit_reconstructed:true},qualification:{source_only:true,native:0,host:0,provider_original:0,ref:0,admission:false,global_exclusion:false,actual196_realization:false,old935_not_rerun:true,fixed15_unchanged:true}};
};