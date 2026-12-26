// Independent source/API review. Pure data functions; no host, subprocess, Lean, provider acquisition, or ref mutation.
// Reproduction: provide exact raw strings keyed by Git blob; call reproduceBaseZeroIndependentReviews(rawByBlob, manifestRaw, thisProgramRaw).
function utf8(s){
 const out=[];
 for(let i=0;i<s.length;i++){
  let c=s.charCodeAt(i);
  if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+d-0xdc00;i++;}else c=0xfffd;}
  else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;
  if(c<0x80)out.push(c);else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
  else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
  else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
 }
 return new Uint8Array(out);
}
function padded(bytes){
 const n=bytes.length,size=Math.ceil((n+9)/64)*64,out=new Uint8Array(size);
 out.set(bytes);out[n]=128;
 const hi=Math.floor(n/536870912),lo=(n*8)>>>0;
 for(let j=0;j<4;j++){out[size-8+j]=(hi>>>(24-8*j))&255;out[size-4+j]=(lo>>>(24-8*j))&255;}
 return out;
}
function hexWords(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha256(bytes){
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],b=padded(bytes),w=new Uint32Array(64);
 const ro=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){
  for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],c=w[i-2];w[i]=(w[i-16]+(ro(a,7)^ro(a,18)^(a>>>3))+w[i-7]+(ro(c,17)^ro(c,19)^(c>>>10)))>>>0;}
  let[a,c,d,e,f,g,h,j]=H;
  for(let i=0;i<64;i++){
   const t1=(j+(ro(f,6)^ro(f,11)^ro(f,25))+((f&g)^(~f&h))+K[i]+w[i])>>>0;
   const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&c)^(a&d)^(c&d)))>>>0;
   j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;
  }
  const v=[a,c,d,e,f,g,h,j];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
 }
 return hexWords(H);
}
function sha1(bytes){
 const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],b=padded(bytes),w=new Uint32Array(80);
 const rot=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let off=0;off<b.length;off+=64){
  for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];
  for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[a,c,d,e,f]=H;
  for(let i=0;i<80;i++){let x,k;if(i<20){x=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){x=c^d^e;k=0x6ed9eba1;}else if(i<60){x=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{x=c^d^e;k=0xca62c1d6;}
   const t=(rot(a,5)+x+f+k+w[i])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}
  const v=[a,c,d,e,f];for(let i=0;i<5;i++)H[i]=(H[i]+v[i])>>>0;
 }return hexWords(H);
}
function gitBlob(b){const h=utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return sha1(all);}
function pinText(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}


function baseZeroBody(packet,path){
  if(!packet.files || !Object.prototype.hasOwnProperty.call(packet.files,path)) throw Error("Missing file: "+path);
  const x=packet.files[path];return typeof x==="string"?x:x.content;
}
function baseZeroDeclarations(source){
  const re=/^(?:(private) )?(theorem|def|abbrev) ([A-Za-z0-9_]+)\b/gm;
  const starts=[...source.matchAll(re)],out={};
  for(let i=0;i<starts.length;i++){
    const m=starts[i];let end=i+1<starts.length?starts[i+1].index:source.length;
    const stop=source.slice(m.index,end).search(/^(?:end |#print )/m);
    if(stop>=0)end=m.index+stop;
    if(out[m[3]])throw Error("Duplicate declaration "+m[3]);
    out[m[3]]={private:!!m[1],kind:m[2],name:m[3],text:source.slice(m.index,end).trimEnd()+"\n"};
  }
  return out;
}
function baseZeroSignature(declaration){
  const s=declaration.text||declaration;
  const match=/^(?:private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)/.exec(s);
  if(!match)throw Error("No declaration head");
  let pos=match[0].length,first=-1,last=-1;const groups=[],names=[];
  while(pos<s.length){
    while(/\s/.test(s[pos]||""))pos++;
    if(s[pos]!== "("&&s[pos]!=="{"&&s[pos]!=="[")break;
    const open=s[pos],close={"(":")","{":"}","[":"]"}[open],start=pos;let depth=0,colon=-1;
    for(;pos<s.length;pos++){
      if(s[pos]===open)depth++;
      if(s[pos]===close){depth--;if(depth===0){pos++;break;}}
      if(depth===1&&s[pos]===":"&&colon<0)colon=pos;
    }
    if(depth!==0||colon<0)throw Error("Unclosed or untyped binder");
    if(first<0)first=start;last=pos;
    const raw=s.slice(start,pos),argNames=s.slice(start+1,colon).trim().split(/\s+/);
    groups.push({raw,names:argNames,type:s.slice(colon+1,pos-1).trim()});names.push(...argNames);
  }
  if(s[pos]!==":")throw Error("Result separator missing in "+match[2]);
  const colon=pos;
  const proofMarker=s.indexOf(" := by\n",colon),defMarker=s.indexOf(" :=\n",colon);
  if(proofMarker>=0)return {name:match[2],groups,names,arguments:s.slice(first,last),head:s.slice(0,colon+1),goal:s.slice(colon+2,proofMarker),declaration:s.slice(0,proofMarker+7),proof:s.slice(proofMarker+7).trimEnd()+"\n",fullType:s.slice(0,proofMarker)};
  if(defMarker>=0)return {name:match[2],groups,names,arguments:s.slice(first,last),head:s.slice(0,colon+1),result:s.slice(colon+1,defMarker).trim(),definition:s.slice(defMarker+4).trim(),fullType:s.slice(0,defMarker)};
  throw Error("Definition/proof delimiter missing "+match[2]);
}
function baseZeroCompact(s){return s.replace(/\s+/g," ").trim();}
function baseZeroUncomment(s){
  let out="",i=0,depth=0;
  while(i<s.length){
    if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else {if(s[i]==="\n")out+="\n";i++;}}
    else if(s.slice(i,i+2)==="/-"){depth=1;i+=2;}
    else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}
    else out+=s[i++];
  }
  if(depth)throw Error("Unclosed Lean comment");return out;
}
function baseZeroBalanced(s){
  s=baseZeroUncomment(s);const stack=[],pairs={")":"(","}":"{","]":"[","⟩":"⟨"};
  for(const c of s){if("({[⟨".includes(c))stack.push(c);else if(Object.hasOwn(pairs,c)){if(stack.pop()!==pairs[c])return false;}}
  return stack.length===0;
}
function baseZeroTopSplit(s,op){
  const out=[];let depth=0,start=0;
  for(let i=0;i<s.length;i++){
    if("({[⟨".includes(s[i]))depth++;
    else if(")}]⟩".includes(s[i]))depth--;
    else if(depth===0&&s.slice(i,i+op.length)===op){out.push(s.slice(start,i).trim());start=i+op.length;i+=op.length-1;}
  }
  out.push(s.slice(start).trim());return out;
}
function baseZeroStripOuter(s){
  s=s.trim();
  while(s[0]==="("&&s[s.length-1]===")"){
    let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d&&i<s.length-1){whole=false;break;}}
    if(!whole)break;s=s.slice(1,-1).trim();
  }return s;
}
function baseZeroAfterLets(s){
  s=baseZeroStripOuter(s);while(s.startsWith("let ")){const i=s.indexOf("\n");if(i<0)throw Error("Missing let body");s=s.slice(i+1).trim();}return s;
}
function baseZeroProjection(s,path){
  s=baseZeroAfterLets(s);
  for(const which of path){const chunks=baseZeroTopSplit(baseZeroAfterLets(s),"∧");if(chunks.length<2)throw Error("Invalid conjunction projection");
    s=which===1?chunks[0]:chunks.slice(1).join(" ∧ ");
  }return baseZeroAfterLets(s);
}
function baseZeroExpectedPin(raw,expected){
  const p=pinText(raw);return ["bytes","sha256","git_blob"].every(k=>expected[k]===undefined||expected[k]===p[k]);
}


function baseZeroReviewCore(raw,kind,expected,count){
 const checks=[],check=(id,pass,evidence=null)=>{checks.push({id,pass:!!pass,evidence});if(!pass)throw Error(kind+": "+id);};
 const eq=(id,a,b)=>check(id,a===b,{actual:typeof a==="string"&&a.length>250?pinText(a):a,expected:typeof b==="string"&&b.length>250?pinText(b):b});
 const p=JSON.parse(raw),b=baseZeroBody;
 check("immutable_packet",baseZeroExpectedPin(raw,expected),pinText(raw));
 eq("file_count",Object.keys(p.files).length,count);
 for(const [path,v]of Object.entries(p.files)){
  check("file_pin:"+path,typeof v.content==="string"&&baseZeroExpectedPin(v.content,v),pinText(v.content));
  check("safe_member:"+path,!path.startsWith("/")&&!path.split("/").includes("..")&&!path.includes("\\"));
 }
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseZero"+kind;
 const sf="ElevenFiveFourMirroredBaseZero"+kind+".lean.txt";
 const source=b(p,sf),audit=b(p,"ImportedAudit.lean.txt"),meta=JSON.parse(b(p,"ENDPOINTS.json")),built=JSON.parse(b(p,"CONSTRUCTION.json"));
 const declarations=baseZeroDeclarations(source),name=kind==="Incoming"?"physical_base_zero_incoming_rows":"physical_base_zero_nine_pair",sig=baseZeroSignature(declarations[name]),endpoint=module+"."+name;
 eq("module",p.module,module);eq("full_endpoint_count",p.full_endpoints,1);eq("endpoint_list",JSON.stringify(meta.endpoints),JSON.stringify([endpoint]));
 check("source_pins",baseZeroExpectedPin(source,p.source)&&baseZeroExpectedPin(source,meta.source),pinText(source));
 check("audit_pins",baseZeroExpectedPin(audit,p.audit)&&baseZeroExpectedPin(audit,meta.audit),pinText(audit));
 eq("construction_source",built.source,source);eq("construction_audit",built.audit,audit);
 eq("construction_declaration",built.declaration,sig.declaration);eq("construction_goal",built.goal,sig.goal);
 eq("construction_proof",built.proof.trimEnd()+"\n",sig.proof);
 eq("public_endpoint",JSON.stringify(Object.values(declarations).filter(x=>x.kind==="theorem"&&!x.private).map(x=>x.name)),JSON.stringify([name]));
 eq("public_argument_count",sig.names.length,31);
 const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 eq("literal_imports",JSON.stringify(imports),JSON.stringify(meta.imports));
 const expectedImports=kind==="Incoming"?["P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming"]:["P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn","P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseZeroIncoming"];
 eq("exact_import_contract",JSON.stringify(imports),JSON.stringify(expectedImports));
 const clean=baseZeroUncomment(source),auditClean=baseZeroUncomment(audit);
 check("source_delimiters",baseZeroBalanced(source));check("audit_delimiters",baseZeroBalanced(audit));
 check("no_proof_escape",!/\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac)\b/.test(clean));
 check("no_unavailable_by_contra",!/\bby_contra\b/.test(clean));
 check("no_new_witness_selection",!/\b(?:choose|Classical\.choose|Exists\.choose)\b/.test(clean));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]){check("source:"+opt,clean.includes(opt));check("audit:"+opt,auditClean.includes(opt));}
 check("namespace",source.includes("namespace "+module+"\n")&&source.includes("\nend "+module+"\n"));
 eq("source_axiom_request",source.trimEnd().split("\n").at(-1),"#print axioms "+endpoint);
 eq("audit_axiom_request_count",[...audit.matchAll(/^#print axioms /gm)].length,1);
 const batched=meta.audit_header+meta.type_examples.map(x=>x+"\n").join("")+meta.endpoints.map(x=>"#print axioms "+x+"\n").join("");
 const interleaved=meta.audit_header+meta.endpoints.map((x,j)=>meta.type_examples[j]+"\n#print axioms "+x+"\n").join("");
 eq("literal_batched_audit",batched,audit);eq("literal_interleaved_full1_audit",interleaved,audit);eq("type_example_count",meta.type_examples.length,1);
 return {raw,p,b,module,source,audit,meta,built,declarations,sig,endpoint,checks,check,eq,imports};
}
function baseZeroExpandGoal(goal,pointDef,casesDef){
 const map={a:"(a p)",e:"(e p)",u:"(u p)",eb:"(carry e (E-p))",el:"(carry e (p+1))",alpha:"alpha",inner:"delta",back:"beta",low:"low"};
 const expanded=casesDef.replace(/\b(a|e|u|eb|el|alpha|inner|back|low)\b/g,k=>map[k]);
 return goal.replace("MirroredInletFourRows u L p","("+pointDef+")").replace("BaseZeroIncomingCases (a p) (e p) (u p) (carry e (E-p))\n      (carry e (p+1)) alpha delta beta low","("+expanded+")");
}
function baseZeroAuditChecks(c,pointDef,casesDef){
 const full=baseZeroExpandGoal(c.sig.goal,pointDef,casesDef);
 c.eq("independent_full_goal_expansion",full,c.built.fullGoal);
 c.check("no_unexpanded_profile_predicate",!/\b(?:MirroredInletFourRows|BaseZeroIncomingCases)\b/.test(full));
 const ex=c.sig.head.replace("theorem "+c.sig.name,"example")+"\n"+full+" := by\n  simpa only [MirroredInletFourRows, P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseZeroIncoming.BaseZeroIncomingCases] using\n    ("+c.endpoint+" "+c.sig.names.join(" ")+")\n";
 c.eq("independent_exact_full_type_example",ex,c.meta.type_examples[0]);
 return ex;
}
function baseZeroReport(c,findings,extra){
 return Object.assign({schema:"p196-independent-base-zero-"+(c.sig.name.endsWith("rows")?"incoming":"return")+"-review-v1",status:"PASS_INDEPENDENT_FULL1_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"/root/verification_route",source_author:"/root/direct196_frontier",delegated_by:"/root",packet:pinText(c.raw),module:c.module,endpoints:[c.endpoint],source:pinText(c.source),audit:pinText(c.audit),metadata:pinText(c.b(c.p,"ENDPOINTS.json")),public_argument_count:c.sig.names.length,public_argument_names:c.sig.names,public_full_type:c.sig.fullType,public_proof:c.sig.proof,full_expanded_type_example:c.meta.type_examples[0],full_expanded_audit:c.audit,file_pins:Object.fromEntries(Object.entries(c.p.files).map(([k,v])=>[k,pinText(v.content)])),check_count:c.checks.length,checks:c.checks,all_checks_pass:true,finding_count:findings.length,findings,source_corrections_requested:[],execution:{pure_javascript_data_review:true,host:0,lean:0,checker:0,native:0,old_object_replay:0,provider_original_acquisitions:0,refs_changed:0,model_enumeration:0},limitations:["Source/API review only; no new Lean object or canonical native acceptance.","Actual original compile, same-object replay, full audit and axiom output remain pending."]},extra);
}


function reviewBaseZeroIncoming(input){
 const c=baseZeroReviewCore(input.incoming_packet_raw,"Incoming",{bytes:354993,sha256:"a765f61e00d5fca74f5833cdd871a126781354936beeab329aad8f3ea0acf5a1",git_blob:"066d4ac8a60c30be66369779353043adc1ea812c"},32);
 const {p,b,sig,declarations:d,check,eq,built}=c,norm=s=>s.replace(/\s+/g,""),compact=baseZeroCompact;
 eq("source_known_sha",pinText(c.source).sha256,"3537750824d989ee710740ec2bf333e5a68bcf6e5bb1a08dfb0808583d0a54c5");
 eq("audit_known_sha",pinText(c.audit).sha256,"806354894e918643708a7a071a4f2db88bc9ad33fde18dde97500ff4835e3642");
 eq("public_predicate",JSON.stringify(Object.values(d).filter(x=>x.kind==="def"&&!x.private).map(x=>x.name)),JSON.stringify(["BaseZeroIncomingCases"]));
 const expectedNames=["a","e","u","A","E","L","k","ha","he","hu","hEA","hLE","hag","heg","hae","heu","hRoom","hAPrevious","hALow","hEPrevious","hELow","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hQ9"];
 eq("all_argument_names",JSON.stringify(sig.names),JSON.stringify(expectedNames));
 const bs=b(p,"context/BASE_TWO_SOURCE.lean.txt"),bd=baseZeroDeclarations(bs),bp=baseZeroSignature(bd.physical_base_two_incoming_rows);
 check("base_two_source_pin",baseZeroExpectedPin(bs,{bytes:12135,sha256:"058f6d02f55721cf2f50e2007158b3962fd30f992a516b19d1fe757f3f9163dd",git_blob:"15624a763d4712be9125217d6473bd9a6b42c503"}));
 const brraw=b(p,"reviews/BASE_TWO_REVIEW.json"),br=JSON.parse(brraw);
 eq("base_two_review_identity",pinText(brraw).git_blob,"8be4e5d371bb65ea42f7c8bc6c2d946a5c4613f4");check("base_two_review_source",baseZeroExpectedPin(bs,br.source));
 const bb=JSON.parse(b(p,"context/BASE_TWO_BUILT.json"));eq("base_two_built_source",bb.source,bs);eq("base_two_built_declaration",bb.declaration,bp.declaration);eq("base_two_built_goal",bb.goal,bp.goal);
 eq("only_public_base_specialization",sig.head,bp.head.replace("physical_base_two_incoming_rows",sig.name).replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=0+9*carry a (A-k))"));
 for(let j=0;j<sig.groups.length;j++)eq("binder:"+sig.groups[j].names.join(","),sig.groups[j].raw,bp.groups[j].raw.replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=0+9*carry a (A-k))"));
 const ad=JSON.parse(b(p,"PUBLIC_ARGUMENT_DELTA.json"));eq("delta_old_head",ad.old_header,bp.head);eq("delta_new_head",ad.new_header,sig.head);
 const gd=JSON.parse(b(p,"PUBLIC_GOAL_DELTA.json"));eq("delta_old_goal",gd.old_goal,bp.goal);eq("delta_new_goal",gd.new_goal,sig.goal);
 eq("exact_three_goal_edits",sig.goal,bp.goal.replace("e p≤12","e p≤10").replace("a p+beta+2=e p+10*low","a p+beta+0=e p+10*low").replace("BaseTwoIncomingCases","BaseZeroIncomingCases"));
 check("incoming_one_column_room",sig.head.includes("(hRoom : k+1<A)")&&!sig.head.includes("k+2<A"));
 check("current_Q9_guard_without_U9",sig.names.at(-1)==="hQ9"&&!/\(h\w+\s*:\s*u \(k\+[12]\)=9\)/.test(sig.head));
 for(const v of ["(hEA : E=A+1)","(hLE : L=E+1)","(hag : carry a A=1)","(heg : carry e E=1)","(hae : ∀ j, j<E → nextColumns a A j=e j)","(heu : ∀ j, j<L → nextColumns e E j=u j)"])check("actual_width_row:"+v,sig.head.includes(v));
 const ts=b(p,"context/BASE_THREE_SOURCE.lean.txt"),td=baseZeroDeclarations(ts),trraw=b(p,"reviews/BASE_THREE_REVIEW.json"),tr=JSON.parse(trraw);
 check("base_three_source_pin",baseZeroExpectedPin(ts,{bytes:12212,sha256:"db3b368cca51eda86ac564311762376c76505711ca64c743d6e4d055230ceb9b",git_blob:"48ca02ace434a38392a25b41b391a074257ab7d4"}));
 eq("base_three_review_identity",pinText(trraw).git_blob,"77cb1fccf7a1e9e8d4b9ebe408f36f2690d6a187");check("base_three_review_source",baseZeroExpectedPin(ts,tr.source));
 const copies=JSON.parse(b(p,"COPIED_HELPERS.json"));eq("copied_private_count",copies.length,8);
 for(const row of copies){
  const origin=row.name==="base_three_thirteen_boundary"?td:bd,copy=b(p,"copied/"+row.name+".lean.txt");
  eq("helper_current:"+row.name,d[row.name].text,copy);eq("helper_original:"+row.name,d[row.name].text,origin[row.name].text);
  check("helper_pin:"+row.name,baseZeroExpectedPin(copy,row.pin||row));eq("helper_builder:"+row.name,built.copiedHelpers[row.name],copy);
 }
 const ap=input.authorities,pp=JSON.parse(ap.eight_one_packet),ps=b(pp,"ElevenFiveFourMirroredEightOneIncoming.lean.txt"),pr=JSON.parse(ap.eight_one_review);
 eq("eight_one_packet_identity",pinText(ap.eight_one_packet).git_blob,"87482f3f01bcc9e56ad23920962212cdd3a3ac9b");
 eq("eight_one_review_identity",pinText(ap.eight_one_review).git_blob,"42d2dab1ef2fe2aee806be277840cd3c8e25c431");
 eq("eight_one_source_context",b(p,"context/EIGHT_ONE_SOURCE.lean.txt"),ps);check("eight_one_review_source",baseZeroExpectedPin(ps,pr.source));
 const np=JSON.parse(ap.p_column_packet),ns=b(np,"ElevenFiveFourMirroredNext.lean.txt"),nr=JSON.parse(ap.p_column_review);
 eq("p_column_packet_identity",pinText(ap.p_column_packet).git_blob,"5ab057f8410b9c4df9de863b02e02f2b57dff9f2");
 eq("p_column_review_identity",pinText(ap.p_column_review).git_blob,"69a5d6a0b2071c67df070479c8c7472ba8396126");
 eq("p_column_source_context",b(p,"context/MIRRORED_NEXT_SOURCE.lean.txt"),ns);check("p_column_review_source",baseZeroExpectedPin(ns,nr.source));
 const pointSig=baseZeroSignature(baseZeroDeclarations(ps).actual_reflected_mirrored_nine_rows);
 eq("point_API_arity",pointSig.names.length,15);eq("point_API_result",pointSig.goal.trim(),"MirroredInletFourRows u L p");
 check("point_15_actual_arguments",sig.proof.includes("ElevenFiveFourMirroredEightOneIncoming.actual_reflected_mirrored_nine_rows\n    u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9"));
 const pointDef=baseZeroSignature(baseZeroDeclarations(ns).MirroredInletFourRows).definition,caseDef=baseZeroSignature(d.BaseZeroIncomingCases).definition,eDef=baseZeroSignature(d.BaseZeroECases).definition;
 eq("literal_point_expansion",b(p,"context/POINT_EXPANSION.txt").trim(),pointDef);
 const expectedE=["(u=9 ∧ e=1 ∧ back=0 ∧ low=0)","(u=9 ∧ e=10 ∧ back=1 ∧ low=1)","(u=12 ∧ e=4 ∧ back=0 ∧ low=0)","(u=13 ∧ e=5 ∧ back=0 ∧ low=0)","(u=14 ∧ e=6 ∧ back=0 ∧ low=0)"];
 const expectedA=["(u=9 ∧ e=1 ∧ eb=0 ∧ el=0 ∧ a=1+9*back ∧ low=back)","(u=9 ∧ e=10 ∧ eb=1 ∧ el=1 ∧ a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1)","(u=12 ∧ e=4 ∧ eb=0 ∧ el=0 ∧ a=4+9*back ∧ low=back)","(u=13 ∧ e=5 ∧ eb=0 ∧ el=0 ∧ a=5+9*back ∧ low=back)","(u=14 ∧ e=6 ∧ eb=0 ∧ el=0 ∧ a=6+9*back ∧ low=back)"];
 const er=baseZeroTopSplit(eDef,"∨"),ar=baseZeroTopSplit(caseDef,"∨");eq("E_case_count",er.length,5);eq("A_case_count",ar.length,5);
 for(let j=0;j<5;j++){eq("E_row_"+j,norm(er[j]),norm(expectedE[j]));eq("A_row_"+j,norm(ar[j]),norm(expectedA[j]));}
 const rows=[{u:9,e:1,eb:0,el:0,a_base:1,kind:"regular"},{u:9,e:10,eb:1,el:1,a:9,back:1,low:0,alpha:0,inner:1,kind:"opposite_A9"},{u:12,e:4,eb:0,el:0,a_base:4,kind:"regular"},{u:13,e:5,eb:0,el:0,a_base:5,kind:"regular"},{u:14,e:6,eb:0,el:0,a_base:6,kind:"regular"}];
 eq("literal_documentary_families",JSON.stringify(JSON.parse(b(p,"INCOMING_FAMILIES.json"))),JSON.stringify(rows));
 const pointRows=baseZeroTopSplit(baseZeroAfterLets(pointDef),"∨");eq("point_rows_retained",pointRows.length,4);
 for(let j=0;j<4;j++)eq("point_nine_correlated_fields_"+j,baseZeroTopSplit(baseZeroStripOuter(pointRows[j]),"∧").length,9);
 baseZeroAuditChecks(c,pointDef,caseDef);
 for(const [id,needle]of [
 ["actual_A_data","regular_incoming_data a e A E k 0 ha hEA hag hae\n    hRoom hAPrevious hALow"],
 ["actual_E_data","regular_incoming_data e u E L k 8 he hLE heg heu\n    hpE hEPrevious hELow"],
 ["derived_E_room","have hpE : p<E := by dsimp [p]; omega"],
 ["derived_U_room","have hpL : p<L := by omega"],
 ["derived_upper","have hEUpper : e p≤10 := hRange.2"],
 ["derived_positive","have hELower := base_zero_e_positive"],
 ["whole_point_returned","exact ⟨hRows,hAlpha,hDelta,hBeta,hEAlpha,hEDelta,hELower,hEUpper,\n    hABalance,hEBalance,hACases⟩"]])check(id,sig.proof.includes(needle));
 eq("case_conjunction_projection",compact(baseZeroProjection(sig.goal,Array(10).fill(2))),"BaseZeroIncomingCases (a p) (e p) (u p) (carry e (E-p)) (carry e (p+1)) alpha delta beta low");
 const es=baseZeroSignature(d.base_zero_e_cases),cs=baseZeroSignature(d.base_zero_complete_cases);
 check("small_nine_ten_partition",es.proof.includes("by_cases hSmall : e≤8")&&es.proof.includes("by_cases hNine : e=9")&&es.proof.includes("have he : e=10 := by omega"));
 check("actual_E_quotients",es.head.includes("(hLow : low=(e+alpha)/10)")&&es.head.includes("(hBack : back=(e+inner)/10)"));
 check("actual_E_balance",es.head.includes("(hBalance : e+back+8=u+10*low)"));
 for(const k of [1,4,5,6])check("regular_A_"+k,cs.proof.includes("incoming_a_base a alpha inner back low "+k+"\n      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal"));
 check("opposite_A9_translation",cs.proof.includes("have hBal : a+back+3=13+10*low := by omega")&&cs.proof.includes("base_three_thirteen_boundary a alpha inner back low"));
 check("E9_interval_certificate",17-14===3&&18-9===9&&3>0&&9<10,{balance:"17+back-u=10*low",back:[0,1],U_envelope:[9,14],residual:[3,9],no_multiple_of_10:true});
 check("small_actual_division_bound",8+1<10,{maximum_numerator:9,quotient:0});
 check("ten_actual_division_bounds",10>=10&&10+1<20,{numerator:[10,11],quotient:1});eq("ten_balance_value",10+1+8-10,9);
 check("opposite_A9_boundary_same_equation",10+3===13,{zero_balance_offset:0,addend:3,existing_helper_offset:3,existing_helper_target:13});
 const findings=[
 ["independence","This is an independent review of Direct's new source; prior Base2/Base3 authorities support exact reuse, not self-certification."],
 ["one_full_endpoint","There is one endpoint with 31 public arguments, not 31 endpoints."],
 ["same_rows","All a/e/u rows, A/E/L widths, two growth bits, and both actual row agreements are retained."],
 ["only_head_specialization","Only the endpoint name and preceding A base2 to base0 change relative to the Base2 incoming head."],
 ["room_guard","The original one-column room k+1<A and actual current Q9 remain; no U9 or successor guard is added."],
 ["point_preservation","All four actual U/T/R rows, reflected cuts, and low cuts survive in the returned complete point result."],
 ["quotient_origin","Every quotient uses the actual reflected/low carry recurrence at its original width."],
 ["A_balance","Matched A0/A9 gives a_p+beta=e_p+10*low and e_p<=10."],
 ["E_balance","Matched E8/E17 gives e_p+Eback+8=u_p+10*Elow."],
 ["E_partition","The proof uses e<=8, e=9, and e=10; it retains E1/E4/E5/E6 and the E10 wrap."],
 ["E9_exclusion","At e=9 the residual 17+back-u is strictly between 0 and 10, so it cannot be 10*low."],
 ["positive_E","E>=1 is derived from the five alternatives, not assumed."],
 ["regular_A","E1/4/5/6 use the unchanged bounded incoming_a_base lemma with matched actual low/back cuts."],
 ["opposite_A9","The E10 row explicitly retains A9/back1/low0/previous-back0/inner1."],
 ["boundary_helper","The exact prior base_three_thirteen_boundary proof applies after adding 3 to the same balance."],
 ["eight_literal_copies","All eight helper bodies match their prior sources through their final proof token."],
 ["same_index","The p=k+1 alias remains shared by actual API calls, width bounds, and all fields."],
 ["full_expansion","The independent audit expansion includes the whole point predicate and every five-family conjunct."],
 ["audit_scope","The incoming audit already fully qualifies the BaseZeroIncomingCases reference."],
 ["syntax","Static namespace, declaration, delimiter, option, and escape checks found no new blocker; no Lean run is claimed."],
 ["fixed_limits","Source options retain the original 4M heartbeat and other specified limits."],
 ["necessary_profiles","No complete-word realization, global exclusion, or unguarded iteration is claimed."],
 ["execution","Only JavaScript byte and structural checks ran; native, host, replay, provider-original acquisition, and refs remain zero."]
 ].map(([id,finding])=>({id,finding}));
 return baseZeroReport(c,findings,{actual_families:rows,private_helper_pins:copies.map(x=>({name:x.name,pin:pinText(d[x.name].text),origin:x.origin})),new_private_statements:Object.fromEntries(["base_zero_e_cases","base_zero_e_positive","base_zero_complete_cases"].map(n=>[n,baseZeroSignature(d[n]).fullType]))});
}

function reviewBaseZeroReturn(input,incomingReport){
 const c=baseZeroReviewCore(input.current_return_packet_raw,"Return",{bytes:1496003,sha256:"593a438f3e9c2f71ba14150ae12147ca9ec9e860b165f74c48e897f9c5581789",git_blob:"601b849c847eb8c8d77dc6bcbb39c99cedf44eda"},39);
 const {p,b,sig,declarations:d,check,eq,built}=c,compact=baseZeroCompact;
 const old=JSON.parse(input.original_return_packet_raw),incoming=JSON.parse(input.incoming_packet_raw),id=baseZeroDeclarations(b(incoming,"ElevenFiveFourMirroredBaseZeroIncoming.lean.txt")),isig=baseZeroSignature(id.physical_base_zero_incoming_rows);
 check("incoming_independent_review_pass",incomingReport.status==="PASS_INDEPENDENT_FULL1_SOURCE_API_MATHEMATICS_NATIVE_PENDING"&&incomingReport.all_checks_pass===true);
 eq("incoming_review_exact_packet",incomingReport.packet.git_blob,"066d4ac8a60c30be66369779353043adc1ea812c");
 eq("incoming_full_packet_embedded",b(p,"context/BaseZero.SOURCE_PACKET.json"),input.incoming_packet_raw);
 eq("original_return_immutable_identity",pinText(input.original_return_packet_raw).git_blob,"5a72391817a3b3b091372106ff4a4c141dd38141");
 eq("original_packet_full_history",b(p,"original/SOURCE_PACKET.json"),input.original_return_packet_raw);
 eq("source_original_bytes_unchanged",c.source,b(old,"ElevenFiveFourMirroredBaseZeroReturn.lean.txt"));
 eq("source_known_sha",pinText(c.source).sha256,"2630f677556e5808e4fa8bbdd744c52c38f2503257669db9bd5bff75d5183360");
 eq("audit_known_current_sha",pinText(c.audit).sha256,"87c657a0ebac3d3b4737b2e5371c6b875fda6e485b91043aed5d418e907d394e");
 const oldAudit=b(old,"ImportedAudit.lean.txt"),short="ElevenFiveFourMirroredBaseZeroIncoming.BaseZeroIncomingCases",full="P196.Direct196Nongrowth."+short;
 eq("original_short_audit_occurrence",oldAudit.split(short).length-1,1);
 check("original_short_audit_not_already_qualified",!oldAudit.includes(full));
 eq("sole_audit_text_replacement",c.audit,oldAudit.replace(short,full));
 eq("inverse_audit_text_replacement",c.audit.replace(full,short),oldAudit);
 eq("audit_delta_bytes",pinText(c.audit).bytes-pinText(oldAudit).bytes,24);
 eq("whole_example_type_preserved",c.audit.slice(0,c.audit.indexOf(" := by\n")),oldAudit.slice(0,oldAudit.indexOf(" := by\n")));
 const oldMeta=JSON.parse(b(old,"ENDPOINTS.json")),expectedMeta=JSON.parse(b(old,"ENDPOINTS.json"));
 expectedMeta.audit=pinText(c.audit);expectedMeta.type_examples[0]=expectedMeta.type_examples[0].replace(short,full);
 eq("metadata_only_exact_audit_delta",JSON.stringify(c.meta),JSON.stringify(expectedMeta));
 const expectedBuilt=JSON.parse(b(old,"CONSTRUCTION.json"));
 expectedBuilt.audit=expectedBuilt.audit.replace(short,full);expectedBuilt.example=expectedBuilt.example.replace(short,full);
 eq("construction_only_exact_audit_delta",JSON.stringify(built),JSON.stringify(expectedBuilt));
 for(const fn of ["build_source.mjs","verify_source.mjs"])eq("generator_one_qualifier_delta:"+fn,b(p,fn),b(old,fn).replace(short,full));
 const oldAuthor=JSON.parse(b(old,"AUTHOR_CHECKS.json")),curAuthor=JSON.parse(b(p,"AUTHOR_CHECKS.json"));oldAuthor.audit=pinText(c.audit);
 eq("author_report_only_audit_pin_delta",JSON.stringify(curAuthor),JSON.stringify(oldAuthor));
 const changed=["ImportedAudit.lean.txt","ENDPOINTS.json","CONSTRUCTION.json","build_source.mjs","verify_source.mjs","AUTHOR_CHECKS.json","PROVENANCE.json"];
 eq("exact_existing_changed_file_set",JSON.stringify(Object.keys(old.files).filter(k=>b(old,k)!==b(p,k)).sort()),JSON.stringify(changed.slice().sort()));
 for(const fn of Object.keys(old.files))if(!changed.includes(fn))eq("revision_unchanged:"+fn,b(p,fn),b(old,fn));
 eq("exact_added_history_files",JSON.stringify(Object.keys(p.files).filter(k=>!old.files[k]).sort()),JSON.stringify(["AUDIT_SCOPE_REPAIR.json","original/SOURCE_PACKET.json"]));
 const rev=JSON.parse(b(p,"AUDIT_SCOPE_REPAIR.json"));check("revision_no_native_failure_claim",rev.native_failure_claimed===false&&rev.native_executed===false);
 check("revision_pins",baseZeroExpectedPin(c.source,rev.source_unchanged)&&baseZeroExpectedPin(oldAudit,rev.original_audit)&&baseZeroExpectedPin(c.audit,rev.corrected_audit));
 const ap=input.authorities,gp=JSON.parse(ap.guarded_pair_packet),gs=b(gp,"ElevenFiveFourMirroredSevenFiveReturn.lean.txt"),gpr=JSON.parse(ap.guarded_pair_review);
 eq("guarded_pair_packet_identity",pinText(ap.guarded_pair_packet).git_blob,"81c78fae3855c40cbd141819b39a0d65237beb1e");
 eq("guarded_pair_review_identity",pinText(ap.guarded_pair_review).git_blob,"74d982f73aff915fd981cc79da0a6f58edbc9f98");
 eq("guarded_pair_context_whole_source",b(p,"context/GuardedPair.lean.txt"),gs);eq("guarded_pair_review_whole",b(p,"context/GuardedPairReview.json"),ap.guarded_pair_review);
 check("guarded_pair_review_source",baseZeroExpectedPin(gs,gpr.source));
 const gps=baseZeroSignature(baseZeroDeclarations(gs).physical_eight_seventeen_nine_pair);eq("guarded_pair_arity",gps.names.length,23);
 const basePacket=JSON.parse(input.guarded_base_two_packet_raw),baseSource=b(basePacket,"ElevenFiveFourMirroredBaseTwoReturn.lean.txt"),baseSig=baseZeroSignature(baseZeroDeclarations(baseSource).physical_base_two_nine_pair);
 check("guarded_base_two_packet_pin",baseZeroExpectedPin(input.guarded_base_two_packet_raw,{bytes:357204,sha256:"7d351cf5c37518b226084b4087f207c00db356dfc9367d6ca856e7f61464c925",git_blob:"2e7fc4e7e190ac7f3ed13413600b73ae89dfde11"}));
 eq("guarded_base_two_context_source",b(p,"context/GuardedBaseTwo.lean.txt"),baseSource);
 eq("guarded_base_two_review_identity",pinText(ap.guarded_base_two_review).git_blob,"e3249a1e2a8e4bcb9fcf7765bd9d9c58350fbfab");
 check("guarded_base_two_review_source",baseZeroExpectedPin(baseSource,JSON.parse(ap.guarded_base_two_review).source));
 eq("only_public_base_change",sig.head,baseSig.head.replace("physical_base_two_nine_pair",sig.name).replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=0+9*carry a (A-k))"));
 for(let j=0;j<sig.groups.length;j++)eq("binder:"+sig.groups[j].names.join(","),sig.groups[j].raw,baseSig.groups[j].raw.replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=0+9*carry a (A-k))"));
 const argDelta=JSON.parse(b(p,"PUBLIC_ARGUMENT_DELTA.json"));
 eq("argument_delta_original",argDelta.old_arguments.trim(),baseSig.arguments);eq("argument_delta_current",argDelta.new_arguments.trim(),sig.arguments);
 check("first_U9_retained",sig.head.includes("(hUNine : u (k+1)=9)")&&baseSig.head.includes("(hUNine : u (k+1)=9)"));
 check("two_column_room_retained",sig.head.includes("(hRoom : k+2<A)")&&baseSig.head.includes("(hRoom : k+2<A)"));
 check("no_second_U9_added",!/\(h\w+\s*:\s*u \(k\+2\)=9\)/.test(sig.head));
 check("current_Q9_derived_not_assumed",!sig.names.includes("hQ9")&&sig.proof.includes("have hQFirst"));
 eq("exact_argument_names",sig.names.join(" "),"a e u A E L k ha he hu hEA hLE hag heg hae heu hRoom hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine");
 const whole=baseZeroTopSplit(sig.goal,"∧");
 eq("whole_incoming_conclusion",baseZeroStripOuter(whole[0]),isig.goal.trim());
 eq("whole_guarded_pair_conclusion",baseZeroStripOuter(whole[1]),gps.goal.trim());
 eq("builder_parent_incoming_goal",built.baseZeroGoal,isig.goal);eq("builder_parent_pair_goal",built.pairGoal,gps.goal);
 const origins={guarded:gs,eightOne:b(p,"context/EightOne.lean.txt"),nineFollowing:b(p,"context/NineFollowing.lean.txt"),baseTwo:b(p,"context/BaseTwo.lean.txt")};
 const eightPacket=JSON.parse(ap.eight_one_packet),eightSource=b(eightPacket,"ElevenFiveFourMirroredEightOneIncoming.lean.txt");
 eq("eight_one_origin_exact",origins.eightOne,eightSource);eq("base_two_origin_exact",origins.baseTwo,b(incoming,"context/BASE_TWO_SOURCE.lean.txt"));
 eq("nine_following_same_prior_context",origins.nineFollowing,b(basePacket,"context/NineFollowing.lean.txt"));
 eq("nine_following_review_identity",pinText(ap.nine_following_review).git_blob,"e32c6d56319d5d8634c66bafdbc1c4a1f4ba53a1");
 check("nine_following_source_authority",baseZeroExpectedPin(origins.nineFollowing,JSON.parse(ap.nine_following_review).source));
 const copies=JSON.parse(b(p,"COPY_MANIFEST.json"));eq("twelve_copied_private_helpers",copies.length,12);
 for(const row of copies){
  const copy=b(p,"copied/"+row.name+".lean.txt"),origin=origins[row.origin_key];
  check("helper_full_origin_pin:"+row.name,baseZeroExpectedPin(origin,row.origin.source));
  eq("helper_current_body:"+row.name,d[row.name].text,copy);eq("helper_original_body:"+row.name,d[row.name].text,baseZeroDeclarations(origin)[row.name].text);
  check("helper_manifest_pin:"+row.name,baseZeroExpectedPin(copy,row));eq("helper_builder:"+row.name,built.copies[row.name],copy);
 }
 const newNames=["pair_e_from_upper","pair_e_from_succ_upper","opposite_nine_column","opposite_nine_offset"];
 eq("private_declaration_inventory",JSON.stringify(Object.values(d).filter(x=>x.private).map(x=>x.name)),JSON.stringify(copies.map(x=>x.name).concat(newNames)));
 eq("four_new_linear_lemmas_file",newNames.map(n=>d[n].text).join("\n"),b(p,"new/LINEAR_CONSEQUENCES.lean.txt"));
 const heads=[
 "private theorem pair_e_from_upper (e : Nat)\n    (hUpper : e≤11) (hCover : e=8 ∨ e=17) : e=8",
 "private theorem pair_e_from_succ_upper (e : Nat)\n    (hUpper : e+1≤10) (hCover : e=8 ∨ e=17) : e=8",
 "private theorem opposite_nine_column (a back e low : Nat)\n    (hBalance : a+0+9+back=e+10*1+10*low) :\n    a+back+0=(e+1)+10*low",
 "private theorem opposite_nine_offset (a back e low : Nat)\n    (hE : e=8) (hBalance : a+back+0=(e+1)+10*low) :\n    a+back=9+10*low"
 ];
 for(let j=0;j<newNames.length;j++){const h=baseZeroSignature(d[newNames[j]]);eq("isolated_linear_type:"+newNames[j],h.fullType,heads[j]);eq("isolated_linear_proof:"+newNames[j],h.proof,"  omega\n");}
 check("linear_cover_certificate_one",17>11&&8<=11,{cover:[8,17],upper:11});
 check("linear_cover_certificate_two",17+1>10&&8+1<=10,{cover:[8,17],successor_upper:10});
 check("opposite_column_coefficient_identity",10-9===1,{old:"a+back+9=e+10+10*low",new:"a+back=e+1+10*low"});
 check("opposite_offset_coefficient_identity",8+1===9,{e:8,result:"a+back=9+10*low"});
 const nextSource=b(JSON.parse(ap.p_column_packet),"ElevenFiveFourMirroredNext.lean.txt"),pointDef=baseZeroSignature(baseZeroDeclarations(nextSource).MirroredInletFourRows).definition,caseDef=baseZeroSignature(id.BaseZeroIncomingCases).definition;
 baseZeroAuditChecks(c,pointDef,caseDef);
 eq("old_example_type_preserved",oldMeta.type_examples[0].split(" := by\n")[0],c.meta.type_examples[0].split(" := by\n")[0]);
 for(const [idn,needle]of [
  ["same_alias_p","  let p := k+1"],["same_alias_q","  let q := p+1"],
  ["room_from_existing_room","obtain ⟨hpA,hqA,hqE⟩ := pair_room_a A E k hEA hRoom"],
  ["guarded_pair_23_actual_arguments","ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair\n      e u E L k he hu hLE heg heu hqE hEPrevious hELow\n      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine"],
  ["incoming_31_actual_arguments","ElevenFiveFourMirroredBaseZeroIncoming.physical_base_zero_incoming_rows\n      a e u A E L k ha he hu hEA hLE hag heg hae heu hpA\n      hAPrevious hALow hEPrevious hELow hU0 hT0 hR0\n      hUL hUB hTL hTB hRL hRB hQFirst"],
  ["both_whole_parents_returned","refine ⟨hIncoming,hPair,?_⟩"],
  ["actual_A_bound","have hAQ : a q≤18 := ha.2.2.1 q hqA"],
  ["actual_A_column","have hBalance := incoming_column_balance a e A E p ha hEA hag hae hqA"],
  ["actual_reflected_quotient","have hActualBack := back_equation a A q ha hqA"],
  ["actual_opposite_low","change (a q+carry a q)/10=(a q+0)/10\n      rw [hALowTen]"],
  ["no_invented_terminal_cuts","have hECuts := e_cut_values (e q) (carry e (E-q))\n    (carry e (q+1)) hEValue hELowNext"],
  ["regular_A_base_one","regular_incoming_data a e A E p 1 ha hEA hag hae\n      hqA hAPOne hALowOne"],
  ["regular_A_base_seven","incoming_a_base (a q) (carry a (A-p))\n      (carry a (A-(q+1))) (carry a (A-q)) (carry a (q+1)) 7"],
  ["actual_opposite_rewrites","rw [hALowTen,hAPTen,hAPBackOne] at hMismatch"],
  ["opposite_E_bound","regular_e_bounds (a q) 0 (carry a (A-q))\n      (carry a (q+1)) (e q+1) 0"],
  ["actual_nine_base_classifier","nine_base_cases (a q) 0 (carry a (A-(q+1)))\n      (carry a (A-q)) (carry a (q+1))"],
  ["opposite_A9_elimination","hNo (hAQBackOne.symm.trans hNineA.2.1)"]
 ])check(idn,sig.proof.includes(needle));
 eq("current_Q_projection",baseZeroProjection(gps.goal,[1,2,2,2,1]),"Q p=9");
 const fields=baseZeroTopSplit(baseZeroProjection(gps.goal,[2,2]),"∧");eq("second_profile_destructuring_arity",fields.length,10);
 eq("second_E_value_projection",compact(fields[7]),"e q=8+9*carry e (E-q)");
 eq("second_E_low_projection",compact(fields[8]),"carry e (q+1)=carry e (E-q)");
 check("second_complete_E_cases",fields[9].includes("e q=8")&&fields[9].includes("e q=17")&&fields[9].includes("carry e (E-q)=0")&&fields[9].includes("carry e (E-q)=1"));
 eq("incoming_final_case_projection",compact(baseZeroProjection(isig.goal,Array(10).fill(2))),"BaseZeroIncomingCases (a p) (e p) (u p) (carry e (E-p)) (carry e (p+1)) alpha delta beta low");
 check("no_public_arithmetic_search",!/\bomega\b/.test(sig.proof));
 for(const cut of ["carry a (A-p)","carry a (A-q)","carry a (A-(q+1))","carry a (q+1)"])check("actual_bound:"+cut,sig.proof.includes(cut+"≤1"));
 for(const row of ["hTwelve","hThirteen","hFourteen"])check("existing_first_U9_excludes:"+row,sig.proof.includes("nine_not_other (u p) hUNine")&&sig.proof.includes(row+".1"));
 const terminal=built.terminalGoal;
 const expectedTerminal=String.raw`    let p := k+1
    let q := p+1
    let alpha := carry a (A-k)
    let beta := carry a (A-p)
    let gamma := carry a (A-q)
    let delta := carry a (A-(q+1))
    let low := carry a (q+1)
    a q≤18 ∧ beta≤1 ∧ gamma≤1 ∧ delta≤1 ∧ low≤1 ∧
    a q+carry a q+a p+gamma=e q+10*beta+10*low ∧
    ((e p=1 ∧ carry e (E-p)=0 ∧ carry e q=0 ∧
      a p=1+9*beta ∧ carry a q=beta ∧
      e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
      a q=7+9*gamma ∧ low=gamma) ∨
     (e p=10 ∧ carry e (E-p)=1 ∧ carry e q=1 ∧
      a p=9 ∧ beta=1 ∧ carry a q=0 ∧ alpha=0 ∧ gamma=1 ∧
      e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
      a q=18 ∧ low=1))`;
 eq("exact_terminal_context_and_two_families",terminal,expectedTerminal);
 eq("complete_result_three_parts",sig.goal,"    ("+isig.goal+") ∧\n    ("+gps.goal+") ∧\n"+terminal);
 const findings=[
 ["independent_scope","Review of Direct's new guarded-return consumer; prior Base2 and the newly reviewed incoming source are exact supporting authorities."],
 ["source_unchanged","The successor retains all 15229 source bytes, arguments, public proof, and helpers."],
 ["static_audit_issue","The original root-level audit used an abbreviated sibling-namespace predicate reference. No Lean failure was claimed."],
 ["narrow_audit_resolution","Exactly the 24-byte parent namespace prefix was added to that one proof reference; the full example type remains byte-identical."],
 ["original_custody","Complete original 5a723 is embedded. Seven existing audit, metadata, and generator paths change, with two added history records."],
 ["full_endpoint","There is one full endpoint with 31 arguments."],
 ["same_guarded_contract","Only the A base2 to base0 specialization changes relative to guarded Base2; first U9 and k+2<A are retained."],
 ["no_hidden_guard","No successor U9 or current Q9 assumption is added. First Q9 is a projection of the actual retained pair theorem."],
 ["same_rows","All calls share original a/e/u and widths, with p=k+1 and q=p+1."],
 ["whole_incoming","The entire incoming conclusion, five families, and exceptional opposite A9 cuts survive."],
 ["whole_pair","The entire 81c conclusion survives: both nine rows, carry bounds, growth/column equations, and E8/E17 alternatives."],
 ["room_derivation","The exact two A-room facts and E-room fact follow from the existing public room and E=A+1."],
 ["projection_audit","The first Q9 projection, eleven-conjunct incoming projection, and ten-field second-profile destructuring match the literal suppliers."],
 ["literal_helpers","Twelve private declarations are identical to their reviewed original bodies."],
 ["linear_helpers","The four new helpers are isolated linear cover/balance consequences. The public proof has no omega call."],
 ["regular_branch","First E1 gives A-base1. Actual transport bounds second E by11, forcing E8 and then matched A-base7."],
 ["opposite_branch","First E10 retains A9/back1/low0/previous-back0/inner1; the next low quotient uses the actual zero low cut."],
 ["opposite_bound","The actual mismatch gives a_q+gamma=(e_q+1)+10low, excluding the retained E17 alternative."],
 ["opposite_terminal","For second E8, nine_base_cases gives A9 orA18. The inherited actual gamma1 excludes A9/back0."],
 ["terminal_profile","The exceptional terminal keeps A18/back1/low1 and all preceding opposite carry information."],
 ["other_rows","Only the existing first U9 excludes U12/U13/U14."],
 ["full_audit","Both predicates are expanded from actual definitions; both literal full1 audit renderers match."],
 ["scope_limits","No global contradiction, realization, induction, or stronger room premise is asserted."],
 ["execution","Only JavaScript byte/structural checks ran; native, host, old replay, provider-original acquisition, and refs remain zero."],
 ["readiness","No further source/API correction was found after the exact audit successor; original native verification remains pending."]
 ].map(([id,finding])=>({id,finding}));
 return baseZeroReport(c,findings,{incoming_review:{packet:incomingReport.packet,source:incomingReport.source,audit:incomingReport.audit,check_count:incomingReport.check_count,finding_count:incomingReport.finding_count,status:incomingReport.status},original_packet:pinText(input.original_return_packet_raw),resolved_audit_finding:{kind:"STATIC_NAMESPACE_REFERENCE",original_audit:pinText(oldAudit),current_audit:pinText(c.audit),old_reference:short,new_reference:full,source_unchanged:true,type_unchanged:true,actual_Lean_failure_claimed:false,reference:"https://lean-lang.org/doc/reference/latest/Terms/Identifiers/"},retained_parent_full_types:{incoming:isig.fullType,guarded_pair:gps.fullType},terminal_result:terminal,private_helper_pins:copies.map(x=>({name:x.name,pin:pinText(d[x.name].text),origin:x.origin})),new_private_statements:Object.fromEntries(newNames.map(n=>[n,baseZeroSignature(d[n]).fullType]))});
}

function assembleBaseZeroReviewInput(rawByBlob,manifest){
 const input={schema:"p196-base-zero-source-review-input-v1",authorities:{}};
 for(const row of manifest.required_raw_blobs){
  const raw=rawByBlob[row.pin.git_blob];
  if(typeof raw!=="string"||!baseZeroExpectedPin(raw,row.pin))throw Error("Missing or inexact immutable input "+row.key);
  if(row.key.startsWith("authorities."))input.authorities[row.key.slice(12)]=raw;else input[row.key]=raw;
 }
 return input;
}
function reproduceBaseZeroIndependentReviews(rawByBlob,reproductionRaw,currentProgramRaw){
 const manifest=JSON.parse(reproductionRaw);
 if(!baseZeroExpectedPin(currentProgramRaw,manifest.program))throw Error("Executed reviewer program differs from manifest");
 const input=assembleBaseZeroReviewInput(rawByBlob,manifest);
 const incoming=reviewBaseZeroIncoming(input),returned=reviewBaseZeroReturn(input,incoming);
 const program=pinText(currentProgramRaw),reproduction=pinText(reproductionRaw);
 for(const r of [incoming,returned]){
  r.program=program;r.reproduction=reproduction;
  r.review_method={source_body_read:true,mathematical_case_review:true,automated_checks:"Pure-JavaScript exact byte, source, API, helper, projection, and literal full-audit checks",kernel_verification_executed:false,author_check_counts_not_counted_as_independent:true};
 }
 const incomingRaw=JSON.stringify(incoming,null,2)+"\n";
 returned.incoming_review.report=pinText(incomingRaw);
 const returnRaw=JSON.stringify(returned,null,2)+"\n";
 return {incoming,returned,incoming_raw:incomingRaw,return_raw:returnRaw,pins:{incoming:pinText(incomingRaw),returned:pinText(returnRaw)}};
}
