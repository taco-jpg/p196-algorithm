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
return function reviewSharedCycle(i){
 const checks=[],findings=[],check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const o=i.outputs,base=i.source_input.base_outputs,d=U.declarations(o.generic_source),old=U.declarations(base.generic_source);
 const n0="residual_third_zero_nine_frontier",n1="residual_third_six_seven_nine_frontier";
 const g0=X.signature(o.generic_source,n0),g1=X.signature(o.generic_source,n1),old0=X.signature(base.generic_source,n0);
 const a1=X.signature(o.generic_audit.slice(o.generic_audit.lastIndexOf("\nexample")),"",true);
 check("input_schema",i.schema==="p196-shared-nine-cycle-author-input-v1",i.schema);
 check("builder_identity",U.pin(i.builder).git_blob==="fd0728b4231bf8901f7339b4797b9a74d17ceb3c",U.pin(i.builder));
 check("source_input_identity",U.pin(JSON.stringify(i.source_input,null,2)+"\n").git_blob==="7de44152b4cd084e5084a7fab34d3a2c3a83d992",U.pin(JSON.stringify(i.source_input,null,2)+"\n"));
 check("base_packet_identity",U.pin(i.source_input.base_packet).git_blob==="aed65172f0f064965fdef78400319f3313efda25",U.pin(i.source_input.base_packet));
 check("base_report_identity",U.pin(i.prior_author_report).git_blob==="e4e6fbfc3221ac860261210606c532eb60c9092c",U.pin(i.prior_author_report));
 check("forward_review_identity",U.pin(i.source_input.forward_review).git_blob==="7aa967637d2c5e52e2bed8592c91e4b0d0fe7844",U.pin(i.source_input.forward_review));
 check("forward_source_identity",U.pin(i.source_input.forward_source).git_blob==="99c078fbd8fa40cf2faa2b5f4e694a65cfaa69a2",U.pin(i.source_input.forward_source));
 const rebuilt=new Function(i.builder)()(i.source_input);
 for(const[k,v]of Object.entries(o))check("whole_reconstruction_"+k,rebuilt[k]===v,U.pin(v));
 check("original26_header_exact",g0.header===old0.header,U.pin(g0.header));
 check("original26_public_proof_exact",d[n0].body.trimEnd()===old[n0].body.trimEnd(),U.pin(d[n0].body.trimEnd()));
 check("original26_arity",U.args(g0.header,n0).length===26,26);
 check("actual24_source_exact",o.actual_source===base.actual_source,U.pin(o.actual_source));
 check("actual24_audit_exact",o.actual_audit===base.actual_audit,U.pin(o.actual_audit));
 check("old_generic_audit_complete_prefix",o.generic_audit.startsWith(base.generic_audit),U.pin(base.generic_audit));
 for(const name of["Phase","NineStep","NinePair","ExitRows","ng_emission","low_bounds","back_bounds","ng_relation","growing_emission_at","nine_step_phase","following_room"]){
  check("unchanged_definition_or_helper_"+name,d[name].text===old[name].text,U.pin(d[name].text));
 }
 for(const name of["phase_seven","phase_two","finite_frontier"]){
  check("old_private_interface_"+name,d[name].header===old[name].header,U.pin(d[name].header));
 }
 check("high_arithmetic_prelude_exact",d.phase_high.body.slice(0,d.phase_high.body.indexOf("  have hUpper"))===old.phase_seven.body.slice(0,old.phase_seven.body.indexOf("  have hUpper")),U.pin(d.phase_high.body.slice(0,d.phase_high.body.indexOf("  have hUpper"))));
 check("low_arithmetic_prelude_exact",d.phase_low.body.slice(0,d.phase_low.body.indexOf("  have hUpper"))===old.phase_two.body.slice(0,old.phase_two.body.indexOf("  have hUpper")),U.pin(d.phase_low.body.slice(0,d.phase_low.body.indexOf("  have hUpper"))));
 check("high_phase_domain",d.phase_high.header.includes("(ha : a = 6 ∨ a = 7)"),true);
 check("low_phase_domain",d.phase_low.header.includes("(ha : a = 2 ∨ a = 3)"),true);
 check("high_general_nine_base",d.phase_high.header.includes("NineStep x w v s m P Q i (9-a)"),true);
 check("low_general_nine_base",d.phase_low.header.includes("NineStep x w v s m P Q i (9-a)"),true);
 check("exit17_only_base7",d.CycleExitRows.body.includes("(a = 7 ∧")&&d.phase_high.body.includes("have ha7 : a = 7 := by omega"),true);
 check("exit14_exact_base",d.CycleExitRows.body.includes("x i = 14-a + 9 * backCarry x P i"),true);
 check("old_phase7_reuses_common",d.phase_seven.body.includes("phase_high")&&!d.phase_seven.body.includes("omega"),true);
 check("old_phase2_reuses_common",d.phase_two.body.includes("phase_low")&&!d.phase_two.body.includes("omega"),true);
 check("old_finite_reuses_common",d.finite_frontier.body.includes("finite_cycle")&&!d.finite_frontier.body.includes("induction"),true);
 check("single_finite_induction",o.generic_source.split("induction d using Nat.strongRecOn").length-1===1,1);
 check("induction_preserves_parameter",d.finite_cycle.header.includes("(ha : a = 6 ∨ a = 7)")&&d.finite_cycle.body.includes("Phase x w v s P Q j a"),true);
 check("explicit_phase_return",d.finite_cycle.body.includes("have hBaseReturn : 9-(9-a) = a := by omega\n        rw [hBaseReturn] at hSecond"),true);
 check("explicit_cursor_return",d.finite_cycle.body.includes("rw [hIndex] at hPhaseSeven hj2raw"),true);
 check("same_finite_measure",d.finite_cycle.body.includes("have hDecrease : P-(j+2) < d := by omega"),true);
 check("same_earlier_pair_reindexing",d.finite_cycle.body.includes("have hShift : j+2*k = (j+2)+2*(k-1) := by omega"),true);
 check("same_boundary_helper",d.finite_cycle.body.split("following_room w P Q").length-1===2,2);
 check("new_public_full27",U.args(g1.header,n1).length===27,U.args(g1.header,n1));
 check("new_public_previous_room",g1.binders.includes("(hBefore : i-1 < P)")&&!g1.binders.includes("(hi : i < P)"),true);
 check("new_public_actual_W0",g1.binders.includes("(hW0 : w 0 = 1)"),true);
 check("new_public_literal_frame",g1.binders.includes("(hFrame : "+d.Phase.body.trim()+")")&&!g1.binders.includes("Phase x"),true);
 check("new_interior_derived",d[n1].body.includes("following_room w P Q (i-1) hwidth hLow hBefore hBack"),true);
 check("new_bound_and_history",g1.result.startsWith("m i ≤ 4 ∧ ∃ n")&&g1.result.includes("∀ k : Nat, k < n → CyclePair"),true);
 check("new_audit_domain",a1.binders===g1.binders,U.pin(a1.binders));
 const exit="("+X.subst(d.CycleExitRows.body.trim(),{i:"(i+2*n)"})+")";
 const step=(at,a)=>"("+X.subst(d.NineStep.body.trim(),{i:at,a})+")";
 const pair="("+step("(i+2*k)","(9-a)")+" ∧\n"+step("((i+2*k)+1)","a")+")";
 const literal=g1.result.replace("CycleExitRows x w v s m P Q (i+2*n) a",exit).replace("CyclePair x w v s m P Q (i+2*k) a",pair);
 check("new_audit_complete_expansion",literal===a1.result,U.pin(literal));
 check("new_audit_no_abbreviations",!/\b(?:CycleExitRows|CyclePair|NineStep|Phase)\b/.test(a1.header),true);
 check("new_exact_audit_application",o.generic_audit.includes(n1+" "+U.args(g1.header,n1).join(" ")),true);
 for(const[k,s]of Object.entries(o).filter(([k])=>k.endsWith("_source")||k.endsWith("_audit"))){
  check("source_policy_"+k,!/\b(?:sorry|admit|native_decide)\b|\baxiom\s+[A-Za-z_]/.test(s),true);
  check("scope_open_"+k,s.includes("DecimalZeroGap")&&s.includes("OverflowCarryNormalization"),true);
 }
 const metadata=JSON.parse(o.metadata);
 check("metadata_full2_generic",metadata.generic.full===2&&metadata.generic.endpoints.map(e=>e.arguments.length).join(",")==="26,27",metadata.generic.endpoints.map(e=>e.arguments.length));
 check("metadata_actual_unchanged",metadata.actual.unchanged===true&&metadata.actual.arguments===24,metadata.actual);
 check("unchanged_imports",o.generic_source.split("\n").filter(l=>l.startsWith("import ")).join("\n")===base.generic_source.split("\n").filter(l=>l.startsWith("import ")).join("\n"),true);
 const raw=new Function(i.source_input.shared_data_program)()(i.source_input.shared_data_input),data=JSON.parse(i.source_input.shared_data_raw);
 check("whole_shared_DATA",JSON.stringify(raw,null,2)+"\n"===i.source_input.shared_data_raw,U.pin(i.source_input.shared_data_raw));
 const bits=[0,1];
  function independently(base){
  const rows=[];
  for(const p of bits)for(const b of bits)for(let x=0;x<=18;x++)for(const xb of bits)for(const xl of bits){
   const previous=base+9*p,previousOutput=previous+b-10*p,ox=x+p-10*xl,bx=x+xb-10*b;
   if([previousOutput,ox,bx].some(n=>n<0||n>9))continue;
   const w=ox+previousOutput;if(w>18)continue;
   for(const wl of bits)for(const wb of bits){
    const ow=w-10*wl,bw=w+wb-10;if([ow,bw].some(n=>n<0||n>9))continue;
    const v=ow+bw;if(v>18)continue;
    for(const vl of bits)for(const vb of bits){
     const ov=v-10*vl,bv=v+vb-10;if([ov,bv].some(n=>n<0||n>9))continue;
     const s=ov+bv;if(s>18)continue;
     for(const sl of bits)for(const sb of bits){
      const os=s+1-10*sl,bs=s+sb-10;if([os,bs].some(n=>n<0||n>9))continue;
      const m=os+bs;
      rows.push({phase:base===7?"phase7":"phase2",base,previous_X:previous,previous_back_X:p,low_X:p,back_X:b,X:x,W:w,V:v,S:s,M:m,next_low:{X:xl,W:wl,V:vl,S:sl},next_back:{X:xb,W:wb,V:vb,S:sb}});
     }
    }
   }
  }
  return rows;
 }
 const counts={2:8,3:8,6:16,7:21};
 for(const a of[2,3,6,7]){
  const linear=independently(a).map(({phase,...r})=>r),saved=data.rows.filter(r=>r.base===a);
  check("complete_linear_phase_"+a,canon(linear.map(canon).sort())===canon(saved.map(canon).sort()),{rows:linear.length});
  check("phase_count_"+a,saved.length===counts[a],saved.length);
 }
 function splitMaybe(s,op){try{return X.split(s,op);}catch(e){if(String(e).includes("Missing top-level"))return null;throw e;}}
 function arithmetic(s){if(!/^[\d\s()+*−-]+$/.test(s))throw Error("Unbound arithmetic:"+s);return new Function("return ("+s.replaceAll("−","-")+");")();}
 function holds(s){s=X.strip(s);for(const op of["→","∨","∧"]){const p=splitMaybe(s,op);if(p){const l=holds(p[0]);return op==="→"?!l||holds(p[1]):op==="∨"?l||holds(p[1]):l&&holds(p[1]);}}
  for(const op of["≠","≤","<","="]){const p=splitMaybe(s,op);if(p){const a=arithmetic(p[0]),b=arithmetic(p[1]);return op==="≠"?a!==b:op==="≤"?a<=b:op==="<"?a<b:a===b;}}throw Error("Unknown proposition:"+s);
 }
 function substRow(s,r,a){
  s=s.replace(/\s+/g,"");
  const map={"backCarryxP(i-1)":r.previous_back_X,"backCarryxP(i+1)":r.next_back.X,"backCarryxPi":r.back_X,"carryx(i+1)":r.next_low.X,"carryxi":r.low_X};
  for(const q of["w","v","s"]){map["backCarry"+q+"Q(i+1)"]=r.next_back[q.toUpperCase()];map["backCarry"+q+"Qi"]=1;map["carry"+q+"(i+1)"]=r.next_low[q.toUpperCase()];map["carry"+q+"i"]=q==="s"?1:0;}
  for(const q of["x","w","v","s","m"])map[q+"i"]=r[q.toUpperCase()];
  for(const[k,v]of Object.entries(map).sort((a,b)=>b[0].length-a[0].length))s=s.split(k).join(String(v));
  return s.replace(/\ba\b/g,String(a));
 }
 for(let index=0;index<data.rows.length;index++){
  const r=data.rows[index],nine=holds(substRow(d.NineStep.body,r,9-r.base)),exit=holds(substRow(d.CycleExitRows.body,r,r.base));
  check("row_"+index+"_complete_source_predicate",r.base<=3?nine:nine||exit,{base:r.base,W:r.W,V:r.V,S:r.S,M:r.M,nine,exit});
  check("row_"+index+"_bound",r.M<=4,r.M);
  check("row_"+index+"_phase_return",r.W!==9||r.next_low.X===r.back_X,{base:r.base,nextBase:9-r.base});
  if(r.base===6)check("row_"+index+"_phase6_only_exit14",r.W===9||r.W===14,{W:r.W,M:r.M});
 }
 check("phase6_no_exit17",data.rows.filter(r=>r.base===6).every(r=>r.W!==17&&r.M===0),true);
 check("initial_phase7_retained",data.initial.phase7===4&&data.initial.verified===true,4);
 check("initial_phase6_from_forward",data.initial.phase6===16&&data.initial.verified===true,16);
 check("no_M17_elimination_claim",!/\bm 6 ≠ 17\b/.test(g1.result)&&!/\bFalse\b/.test(g1.result),true);
 check("no_M_back6_assignment",!g1.header.includes("backCarry m"),true);
 findings.push(
  "This is an author source/API/local-DATA review only; independent source review and native execution remain separate.",
  "The exact original full26 header and public proof are retained, as is the complete old imported audit prefix.",
  "The actual24 source and imported audit remain byte-for-byte unchanged.",
  "The old Phase/NineStep/NinePair/ExitRows definitions and11 selected old definitions/helpers remain exact.",
  "The only old private proof replacements are phase_seven,phase_two andfinite_frontier; their interfaces are unchanged and they specialize the shared proofs.",
  "One finite_cycle Nat.strongRecOn serves both7/2 and6/3; no second finite induction is copied.",
  "The general high phase has a=6 or7, while its complement9−a is2 or3.",
  "The explicit equality9−(9−a)=a restores the original phase parameter after two nine steps.",
  "Phase6 has16 local states:8 nine and8 exit14; it has no exit17 and its current M value is0.",
  "Phase3 has8 local states, all forcing nine; existing phase7 andphase2 retain21 and8 states.",
  "The fully expanded CycleExitRows retains the old17 cases only under the exact a=7 guard.",
  "The new27-argument endpoint exposes the complete actual frame, W0=1, positive cursor and previous-column room; it derives current room internally.",
  "At a=6 the finite result therefore forces an eventual W14/V9/S9/M0 exit, with X=8+9*backX and complete actual carry fields.",
  "At a=7 the exact original three exit alternatives remain available.",
  "The inherited16 forward M6=8 records supply phase6 at8 with no additional carry or future-column assumption.",
  "The forward M6=17 branch is outside this new initial-phase specialization and remains unexcluded.",
  "Both complete phase enumerations agree on53 states; the complete source predicates are evaluated for each local row.",
  "No M-back6 assignment, actual witness reselection, broad graph extension, native action or fixed15 scope change occurs."
 );
 return{schema:"p196-shared-nine-cycle-author-review-v1",status:"PASS_AUTHOR_SOURCE_API_DATA_NATIVE_PENDING",passed:checks.length,findings,checks,outputs:Object.fromEntries(Object.entries(o).map(([k,v])=>[k,U.pin(v)])),base_packet:U.pin(i.source_input.base_packet),prior_author_report:U.pin(i.prior_author_report),forward_independent_review:U.pin(i.source_input.forward_review),new_endpoint:{name:n1,arguments:U.args(g1.header,n1),complete_header:g1.header,complete_literal_audit:a1.header},data:{pin:U.pin(i.source_input.shared_data_raw),counts:data.counts,initial:data.initial},qualification:{author_only:true,source_only:true,independent_review:false,native:0,host:0,provider_original:0,ref:0,admission:false,no_M17_exclusion:true,fixed15_unchanged:true}};
};