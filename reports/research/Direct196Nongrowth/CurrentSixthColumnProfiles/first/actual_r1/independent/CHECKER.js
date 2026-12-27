
function reviewActualFirstOlderSixthR1(input) {
"use strict";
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

const checks=[], findings=[];
function fieldsN(s,n){const a=[];for(let i=1;i<n;i++){const z=split(s,"∧");a.push(strip(z[0]));s=z[1];}a.push(strip(s));return a;}
function check(id,ok,evidence=null){if(!ok)throw Error("Independent check failed: "+id);checks.push({id,pass:true,...(evidence===null?{}:{evidence})});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pinEq(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
function rawPin(id,raw,pin){check(id,pinEq(U.pin(raw),pin),U.pin(raw));}
function contains(id,text,part){check(id,text.includes(part),part);}
function count(s,p){return s.split(p).length-1;}
function flattenConjunction(s){const a=[];for(;;){try{const z=split(s,"∧");a.push(strip(z[0]));s=z[1];}catch(e){if(!String(e).includes("Missing top-level"))throw e;a.push(strip(s));break;}}return a;}
function rejectedHeader(text,name,example){try{signature(text,name,example);return false;}catch(e){return String(e).includes("Header delimiter");}}
rawPin("reviewer_only_history_preserved",input.reviewer_history_raw,{"bytes":77535,"sha256":"f10dde961ba814e77b8edcff86dbe32b3bcc46df91541b8529d34aee74cc280a","git_blob":"b61c688b848dfc74ab35595244b7eb9b6ff9e7ae"});
const reviewerHistory=JSON.parse(input.reviewer_history_raw);
check("two_disclosed_reviewer_only_corrections",reviewerHistory.attempts.length===2&&reviewerHistory.attempts.every(x=>x.source_edit===false&&x.native===0&&x.correction));
const P=JSON.parse(input.packet_raw);
rawPin("current_packet_genuine_full_body",input.packet_raw,{bytes:1216969,sha256:"d6b27691f7e82f5592dbdda67ae4ce585fa81ec9de3b60a60e069854e4c84b08",git_blob:"1e99f14b1e53a68b967f48de0b5f8d9d27ccb473"});
check("exact11_current_members",Object.keys(P.files).length===11);
for(const [path,f]of Object.entries(P.files))rawPin("current_member:"+path,f.content,f);
const R=JSON.parse(P.files["INPUTS.json"].content), I=R.current, O=JSON.parse(R.historical_packet_text);
rawPin("whole_original56ff_history",R.historical_packet_text,{bytes:546630,sha256:"69eee5e397089e80cc31d059aef45bbe8f693a307807140a7f1dcd90b0cc9424",git_blob:"56ffb0b52380819380cb33a227552dfc017adba8"});
for(const [path,f]of Object.entries(O.files))rawPin("historical_member:"+path,f.content,f);
const OI=JSON.parse(O.files["INPUTS.json"].content), rep=JSON.parse(P.files["REPAIR.json"].content), M=JSON.parse(P.files["ENDPOINTS.json"].content);
check("repair_data_literal",eq(rep,R.repair));
check("current_metadata_literal",eq(M,I.metadata));
check("source_member_literal",I.source===P.files["ActualElevenFirstOlderSixthColumn.lean.txt"].content);
check("audit_member_literal",I.audit===P.files["ImportedAudit.lean.txt"].content);
rawPin("current_source_authority",I.source,{bytes:16771,sha256:"73570837940840c44f34bf9d9ddda861e7eabc5aa8d6e2ca90a6576d6f95f56a",git_blob:"af01220ebd6191ddb5b6dddf10f3124e6119ef4b"});
rawPin("current_full_audit_authority",I.audit,{bytes:12205,sha256:"6bbaa116ed24fb63de7e7d570d97a3338376710ccadee78fcf227031a9c7577f","git_blob":"f1c71845150b424649c14933491679c8bcf7b7ac"});
for(const [path,v]of Object.entries(I.context)){rawPin("context_body:"+path,v.text,v);check("context_unchanged:"+path,eq(v,OI.context[path]));}
check("all12_context_members",Object.keys(I.context).length===12&&eq(Object.keys(I.context),Object.keys(OI.context)));
const ctx=path=>I.context[path].text;
const parent=ctx("P196/Direct196Nongrowth/ActualElevenOlderIncomingForks.lean"), parentAudit=ctx("OriginalParentAudit.lean");
const binding=JSON.parse(input.accepted_binding_raw);
rawPin("accepted_parent_full24_binding",input.accepted_binding_raw,{bytes:17562,sha256:"49b993e05081d7a51c5a15910a91d7ad0c9814116683144714a12128e6192da7",git_blob:"110faf42f98ce0294ebcadffd6c53833252c9767"});
rawPin("accepted_parent_source",parent,{bytes:11170,sha256:"f5a447f7b7cd7a8628e6599fef8043191b1441802826ad6fba9fb15e20786c46",git_blob:"d067bee0694afb3281454df90e9d1fd12998c798"});
check("parent_accepted_scope24",binding.argument_count===24&&binding.accepted_audit_argument_count===24&&binding.public_binders_exact===true);
const ss=signature(I.source,"actual196_first_older_sixth_refinement"), ps=signature(parent,"actual196_older_incoming_forks"), as=signature(I.audit,"",true), pa=signature(parentAudit,"",true);
check("parent_complete_source_binding",ps.header===binding.complete_source_header);
contains("accepted_parent_full_audit_body",parentAudit,binding.complete_retained_audit);
check("actual24_names",eq(U.args(I.source,"actual196_first_older_sixth_refinement"),["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]));
check("all24_source_binders_literal",ss.binders===ps.binders);
check("all24_audit_binders_literal",as.binders===pa.binders&&as.binders===ps.binders);
check("entire_parent_source_conclusion",strip(split(ss.result,"∧")[0])===ps.result);
check("entire_parent_expanded_audit_conclusion",strip(split(as.result,"∧")[0])===pa.result);
check("metadata_complete_source_type",M.endpoints[0].full_type===ss.header.trim());
check("metadata_complete_audit_type",M.endpoints[0].audit_full_type===as.header.trim());
check("one_full24_endpoint",M.full_endpoint_count===1&&eq(M.public_argument_counts,[24])&&M.endpoints.length===1);
check("metadata_exact_actual_names",eq(M.endpoints[0].arguments,U.args(I.source,"actual196_first_older_sixth_refinement")));
check("source_constructs_exactly",I.source===I.construction.prelude+I.construction.helpers+I.construction.type+I.construction.proof+I.construction.suffix);
for(const k of ["prelude","helpers","proof","suffix","original_parent_type","original_parent_domain","original_parent_conclusion","generic_H_conclusion","generic_J_conclusion"])check("unchanged_construction:"+k,I.construction[k]===OI.construction[k]);
check("source_delta_only_added_antecedent",count(OI.source,OI.extra)===1&&OI.source.replace(OI.extra,I.extra)===I.source);
check("audit_delta_only_added_antecedent",count(OI.audit,rep.old_audit_extra)===1&&OI.audit.replace(rep.old_audit_extra,rep.new_audit_extra)===I.audit);
check("source_inverse_exact",I.source.replace(I.extra,OI.extra)===OI.source);
check("audit_inverse_exact",I.audit.replace(rep.new_audit_extra,rep.old_audit_extra)===OI.audit);
check("both_exact_minus213",U.pin(OI.source).bytes-U.pin(I.source).bytes===213&&U.pin(OI.audit).bytes-U.pin(I.audit).bytes===213);
rawPin("previous_independent_static_blocker",input.blocker_report_raw,{bytes:11115,sha256:"f79e0848bb19f0dfc88bbbeb7450ccbdf2fd4401360e41b5f6ffeeeb490d7b95",git_blob:"a877273193eb591a4de8a7c431e3677cf4dda3bd"});
check("original_source_header_defect_preserved",rejectedHeader(OI.source,"actual196_first_older_sixth_refinement",false));
check("original_audit_header_defect_preserved",rejectedHeader(OI.audit,"",true));
check("no_native_failure_claim",rep.static_finding.native_failure===false&&P.independent_blocker.status==="STATIC_BLOCKER_NO_NATIVE");


const parentExistential=split(split(ps.result,"∧")[1],"∧")[1];
const existentialBody=split(parentExistential,",")[1];
const firstBranch=strip(split(split(existentialBody,"∧")[1],"∨")[0]);
check("independent_branch_extraction469",U.pin(firstBranch).bytes===469);
check("correct_branch_exact_parent_descendant",I.construction.same_first_branch_record===firstBranch&&rep.new_branch===firstBranch);
check("old_branch_includes_exact_wrong213_prefix",OI.construction.same_first_branch_record.endsWith(firstBranch)&&U.pin(OI.construction.same_first_branch_record).bytes===682);
check("no_nested_witness_or_new_domain_in_branch",!/[∃∀]/.test(firstBranch)&&!firstBranch.includes("13 ≤ L"));
const firstFields=flattenConjunction(firstBranch);
check("nine_actual_branch_fields",firstFields.length===9,firstFields);
check("source_added_part_exact",strip(split(ss.result,"∧")[1])===strip(I.extra));
const rGuard=split(I.extra,"→"),dGuard=split(rGuard[1],"→"),quant=split(dGuard[1],","),canonicalGuard=split(quant[1],"→"),firstGuard=split(canonicalGuard[1],"→");
check("r6_only_conclusion_guard",rGuard[0]==="r = 6");
check("D5_14_only_conclusion_guard",dGuard[0]==="columnSum d L 5 = 14");
check("universal_SAME_j_J",quant[0]==="∀ (j : Nat → Nat) (J : Nat)");
check("SAME_canonical_time_guard",canonicalGuard[0]==="Canonical (orbit 196 (t-6)) j J");
check("exact_original_first_record_guard",strip(firstGuard[0])===firstBranch);
check("new_extra_has_no_existential",!I.extra.includes("∃"));
check("one_same_quantifier",count(I.extra,"∀ (j : Nat → Nat) (J : Nat)")===1);
check("result_suffix_byte_unchanged",I.extra.slice(I.extra.indexOf("columnSum a V 5 = 14"))===OI.extra.slice(OI.extra.indexOf("columnSum a V 5 = 14")));
const growthSource=ctx("P196/Direct196Nongrowth/ElevenOlderIncomingBranches.lean");
const growth=parseLiteral(growthSource,"growthSources");
check("twelve_existing_growth_rows",growth.length===12);
const growthLiteral="("+JSON.stringify(growth)+" : List Word)";
check("independent_full_growth_literal",growthLiteral===I.growth_literal);
check("added_audit_exact_literal_expansion",strip(split(as.result,"∧")[1])===strip(I.extra.replaceAll("ElevenOlderIncomingBranches.growthSources",growthLiteral)));
check("full_parent_audit_metadata_exact",I.parent_expanded_conclusion==="    "+pa.result&&I.parent_expanded_audit_type===pa.header.trim());
check("three_exact_imports",eq(I.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks","P196.Direct196Nongrowth.ThreeGrowthSixthFourteen","P196.Direct196Nongrowth.FirstOlderForkSixthColumn"]));
check("single_public_declaration",Object.values(U.declarations(I.source)).filter(x=>!x.private&&x.kind==="theorem").length===1);
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])contains("source_option:"+option,I.source,"set_option "+option);
for(const [name,text]of [["source",I.source],["audit",I.audit]]){
 check("no_holes_or_added_axioms:"+name,!/\b(?:sorry|admit|axiom|unsafe)\b/.test(text));
 contains("backCarry_lexical_scope:"+name,text,"DecimalZeroGap");
 check("exactly_one_axiom_query:"+name,count(text,"#print axioms ")===1);
}
contains("full_audit_exact24_application",I.audit,"exact "+M.endpoints[0].name+"\n    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
check("no_weakened_audit_options",!/\b(?:sorry|admit|set_option\s+(?:autoImplicit\s+true|debug\.skipKernelTC))\b/.test(I.audit));
const sharedRaw=input.shared_review_raw, firstRaw=input.first_review_raw,sharedReview=JSON.parse(sharedRaw),firstReview=JSON.parse(firstRaw);
rawPin("independent_shared17_authority",sharedRaw,{bytes:19981,sha256:"9a15c85ed4f814286006b5f29ccca908a550080633eee3686ad048ed4daead81",git_blob:"5f87ba4f0c2b491fd323b0524dde3a02f0fe2f79"});
rawPin("independent_first14_12_authority",firstRaw,{bytes:19901,sha256:"1bfe56cd063266ac1e00a57d38d57fe2d2da5140d19f26798d46434e7e4cdf12",git_blob:"ff228d49e9f00bf539d182fe21184f7f0fb96ba2"});
check("shared188_checks_reused",sharedReview.checks===188&&sharedReview.verdict==="PASS_SOURCE_API_MATHEMATICS_ONLY"&&sharedReview.native===0);
check("first132_checks_reused",firstReview.passed===132&&firstReview.failed===0&&firstReview.findings_count===20);
const shared=ctx("ThreeGrowthSixthFourteen.lean"),first=ctx("FirstOlderForkSixthColumn.lean");
rawPin("shared_review_exact_source",shared,sharedReview.source);
rawPin("shared_review_exact_audit",ctx("ThreeGrowthSixthFourteenAudit.lean"),sharedReview.audit);
rawPin("first_review_exact_source",first,firstReview.source);
rawPin("first_review_exact_audit",ctx("FirstOlderForkSixthColumnAudit.lean"),firstReview.audit);
const sharedName="three_growth_fourteen_forces_six_or_fifteen",hName="nongrowing_eleven_four_eight_sixth_profile",jName="growing_source_sixth_profile";
check("shared17_full_arity",U.args(shared,sharedName).length===17);
check("H14_full_arity",U.args(first,hName).length===14);
check("J12_full_arity",U.args(first,jName).length===12);
const sharedSig=signature(shared,sharedName),hSig=signature(first,hName),jSig=signature(first,jName);
const expandedH=subst(hSig.result,{h:"(columnSum c C)",g:"(columnSum b B)",W:"C"}).replaceAll("nextColumns (columnSum b B) C 5","columnSum f U 5");
const expandedJ=subst(jSig.result,{j:"(columnSum j J)",h:"(columnSum c C)",N:"J"});
check("complete_H14_result_literal",expandedH===I.construction.generic_H_conclusion);
check("complete_J12_result_literal",expandedJ===I.construction.generic_J_conclusion);
contains("entire_H14_result_returned",firstGuard[1],"("+expandedH+")");
contains("entire_J12_result_returned",firstGuard[1],"("+expandedJ+")");
check("shared17_full_result",sharedSig.result==="a 5 = 14 ∧ e 5 = 9 ∧ (f 5 = 6 ∨ f 5 = 15)");
const resultFields=fieldsN(firstGuard[1],5);
check("all_five_result_fields",resultFields.length===5);
check("A5_E5_exact",resultFields[0]==="columnSum a V 5 = 14"&&resultFields[1]==="columnSum e W 5 = 9");
check("both_whole_actual_carry_profiles",resultFields[3]===expandedH&&resultFields[4]===expandedJ);
check("supplier_source_only_statuses",M.new_suppliers.length===2&&M.new_suppliers.every(x=>x.status==="SOURCE_ONLY_UNCOMPILED"));
check("source_audit_metadata_fresh",pinEq(M.source,U.pin(I.source))&&pinEq(M.audit,U.pin(I.audit))&&pinEq(P.source,M.source)&&pinEq(P.audit,M.audit));


const proof=I.construction.proof;
const hClock=project(ps.result,[1,1,1]),hHolder=project(ps.result,[1,1,2,1]),hClocks=project(ps.result,[1,1,2,2,2,1]),quad=project(ps.result,[1,2,2,1]);
const clockFields=flattenConjunction(hClock),holderFields=flattenConjunction(hHolder);
check("clock_projection_first7",eq(clockFields.slice(0,7),["ElevenFifthSamePredecessors.FifthHistory a e V W L r","wordPrefix (columnSum a V) 5 = [9,16,11,9,r+7]","6 ≤ U","columnSum f U 0 = 18","carry (columnSum f U) U = 1","V = U+1","L = U+3"]));
check("holder_projection_first6",eq(holderFields.slice(0,6),["6 ≤ C","6 ≤ B","U = B","B = C","carry (columnSum c C) C = 0","carry (columnSum b B) B = 0"]));
check("E_growth_from_actual_five_clocks",hClocks.replace(/\s+/g,"")==="[carry(columnSumcC)C,carry(columnSumbB)B,carry(columnSumfU)U,carry(columnSumaV)V,carry(columnSumeW)W]=[0,0,1,1,1]");
check("same_rank_quad_projection",quad.includes("ActualElevenTwoRankRefinedClock00111.retainedQuadruples"));
check("whole_L13_projection",project(ps.result,[2,1])==="13 ≤ L");
const fifth=ctx("P196/Direct196Nongrowth/ElevenFifthSamePredecessors.lean"),fifthStart=fifth.indexOf("def FifthHistory"),fifthEnd=fifth.indexOf("\n\n",fifth.indexOf(":=",fifthStart));
contains("FifthHistory_actual_widths",fifth.slice(fifthStart,fifthEnd),"5 ≤ V ∧ 6 ≤ W ∧ W = V+1 ∧ L = W+1");
contains("FifthHistory_actual_E_prefix",fifth.slice(fifthStart,fifthEnd),"[10,6,9,2,r-2]");
contains("FifthHistory_A_growth",fifth.slice(fifthStart,fifthEnd),"carry (columnSum a V) V = 1");
check("r6_A4_E4_integer_values",6+7===13&&6-2===4);
const quads=parseLiteral(ctx("P196/Direct196Nongrowth/ActualElevenTwoRankRefinedClock00111.lean"),"retainedQuadruples");
check("eleven_exact_accepted_quadruples",quads.length===11);
const selected=quads.filter(q=>q[0][4]===13&&eq(q[3],[4,11,15,10,11]));
check("unique_actual_first_r6_quad",eq(selected,[[[9,16,11,9,13],[18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]]]),selected);
for(let i=0;i<quads.length;i++)check("accepted_quad_implication:"+i,!(quads[i][0][4]===13&&eq(quads[i][3],[4,11,15,10,11]))||(quads[i][1][4]===8&&quads[i][2][3]===2&&quads[i][2][4]===4));
for(let i=0;i<growth.length;i++)check("accepted_growing_tail:"+i,[2,11].includes(growth[i][3])&&[9,18].includes(growth[i][4]));
check("H3_H4_direct_prefix_projection",firstFields[2]==="wordPrefix (columnSum c C) 5 = [4,11,15,10,11]");
check("J_room_and_growth_exact_first_record",firstFields[3]==="9 ≤ J"&&firstFields[4]==="C = J+1"&&firstFields[7]==="carry (columnSum j J) J = 1");
const ownDecls=U.declarations(I.source),originDecls=U.declarations(ctx("TransportHelperOrigin.lean"));
check("canonical_transport_literal536",ownDecls.canonical_next_columns.text===originDecls.canonical_next_columns.text&&U.pin(ownDecls.canonical_next_columns.text).bytes===536);
check("only_three_private_helpers",Object.values(ownDecls).filter(x=>x.private).length===3);
const foundation=ctx("P196/Foundations/LychrelDigitSums.lean"),prefixCtx=ctx("P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean");
contains("accepted_representation_next_present",foundation,"theorem representation_next");
contains("accepted_agreement_present",prefixCtx,"theorem canonical_columns_agree");
contains("accepted_numeric_width_upper",signature(foundation,"numeric196_width_bounds").result,"2*W ≤ K+7");
contains("numeric_width_actual_time_call",proof,"DecimalWidthGrowth.numeric196_width_bounds t");
contains("same_current_canonical_width",proof,"(orbit 196 t) d z L N hd hz).1");
contains("derived_time19",proof,"have ht19 : 19 ≤ t := by omega");
check("width13_implies_time19",2*13-7===19);
contains("parent_exact24_call",proof,"t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
contains("whole_parent_return",proof,"refine ⟨hParent, ?_⟩");
contains("same_first_witness_intro",proof,"intro hrSix hD5 j J hj hFirst");
contains("all_nine_first_fields_destructured",proof,"obtain ⟨_hF1, _hF2, hCP, hJ9, hCJ, _hLJ, hJP, hJG, _hJClock⟩ := hFirst");
contains("parent_clock_projection_body",proof,"obtain ⟨hClock, hHolder, _hLC, hClocks, _hOldQuad⟩ := hParent.1.1");
contains("same_rank_projection_body",proof,"have hQuad := hParent.1.2.2.1");
contains("only_actual_E_growth",proof,"change carry (columnSum e W) W = 1 at hEG");
const edges=[
["JC","j","c","J","C",6,"hj","hc"],["CB","c","b","C","B",5,"hc","hb"],
["BF","b","f","B","U",4,"hb","hf"],["FA","f","a","U","V",3,"hf","ha"],
["AE","a","e","V","W",2,"ha","he"],["ED","e","d","W","L",1,"he","hd"]];
for(const [name,from,to,fw,tw,offset,can,nextCan]of edges){
 const next=offset===1?"t":"t-"+(offset-1),time="t-"+offset;
 contains("explicit_time_identity:"+name,proof,"rw [show "+time+"+1 = "+next+" by omega]");
 contains("same_canonical_edge:"+name,proof,"have hCanonical"+name+" : Canonical (step (orbit 196 ("+time+"))) "+to+" "+tw+" := by\n    rw [hstep"+name+"]\n    exact "+nextCan);
 contains("same_transport_application:"+name,proof,"have h"+name+" := canonical_next_columns (orbit 196 ("+time+"))\n    "+from+" "+to+" "+fw+" "+tw+" "+can+" hCanonical"+name);
}
check("exactly_six_canonical_transport_uses",count(proof,":= canonical_next_columns ")===6);
const snippets={
H_admissible:"have hHAdm : Admissible C (columnSum c C) :=\n    NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc",
G_same_width:"have hGAdmC : Admissible C (columnSum b B) := by\n    rw [← hBC]",
A_same_width:"have hAAdm : Admissible (U+1) (columnSum a V) := by\n    rw [← hVU]",
E_same_width:"have hEAdm : Admissible (U+2) (columnSum e W) := by\n    rw [← hWU]",
A_terminal_carry:"have hAGrowth : carry (columnSum a V) (U+1) = 1 := by\n    rw [← hVU]\n    exact hAG",
E_terminal_carry:"have hEGrowth : carry (columnSum e W) (U+2) = 1 := by\n    rw [← hWU]\n    exact hEG",
current_D5:"have hCurrentFive : nextColumns (columnSum e W) (U+2) 5 = 14 := by\n    rw [← hWU]\n    exact (hED 5 (by omega)).trans hD5",
G_same_nongrowth:"have hGNGC : carry (columnSum b B) C = 0 := by\n    rw [← hBC]\n    exact hGNG",
actual_F4:"have hNextF4 : nextColumns (columnSum b B) C 4 = 8 := by\n    rw [← hBC]\n    exact (hBF 4 (by omega)).trans hF4",
actual_F5:"have hBF5C : nextColumns (columnSum b B) C 5 = columnSum f U 5 := by\n    rw [← hBC]\n    exact hBF 5 (by omega)",
whole_H_result_transport:"simp only [hBF5C] at hHCore",
J_room:"have hJCPoint : ∀ i, i < J+1 →\n      nextColumns (columnSum j J) J i = columnSum c C i := by\n    intro i hi\n    exact hJC i (by omega)"};
for(const [name,s]of Object.entries(snippets))contains("actual_width_and_point:"+name,proof,s);


const calls={
shared17:"ThreeGrowthSixthFourteen.three_growth_fourteen_forces_six_or_fifteen\n      (columnSum f U) (columnSum a V) (columnSum e W) U\n      hFAdm hAAdm hEAdm hU6 hFG hAGrowth hEGrowth\n      hFAPoint hAEPoint hCurrentFive (Or.inl hF4) hA4 hE4",
H14:"FirstOlderForkSixthColumn.nongrowing_eleven_four_eight_sixth_profile\n      (columnSum c C) (columnSum b B) C hHAdm hGAdmC hC6\n      hHNG hGNGC hCBPoint hH3 hH4 hG3 hG4 hNextF4",
J12:"FirstOlderForkSixthColumn.growing_source_sixth_profile\n      (columnSum j J) (columnSum c C) J\n      (NormalizationBridge.canonical_admissible (orbit 196 (t-6)) j J hj)\n      (by omega) hJG hJCPoint hJTail.1 hJTail.2 hH4 hLower hUpper"};
for(const [name,call]of Object.entries(calls)){contains("complete_supplier_call:"+name,proof,call);check("exactly_one_supplier_call:"+name,count(proof,call)===1);}
const hFields=fieldsN(hSig.result,15),jFields=fieldsN(jSig.result,6);
check("H14_exact15_conjuncts",hFields.length===15&&hFields[13]==="nextColumns g W 5 = 6 →\n      h 5 = 11 ∧ g 5 = 3 ∧ backCarry h W 6 = 0 ∧\n      backCarry g W 6 = 0"&&hFields[14]==="nextColumns g W 5 = 15 →\n      h 5 = 13 ∧ g 5 = 7 ∧ backCarry h W 6 = 0 ∧\n      backCarry g W 6 = 1");
check("J12_exact6_conjuncts",jFields.length===6&&jFields[4]==="h 5 = 11 → j 5 = 2 ∨ j 5 = 11"&&jFields[5]==="h 5 = 13 → j 5 = 4 ∨ j 5 = 13");
contains("H14_all_fields_projection",proof,"obtain ⟨hLower, hUpper, _hGUpper, _hHCarry4, _hHCarry5, _hHCarry6,\n    _hHBack5, _hGCarry4, _hGCarry5, _hGCarry6, _hGBack5,\n    _hHBalance, _hGBalance, hIfSix, hIfFifteen⟩ := hHCoreFields");
contains("J12_all_fields_projection",proof,"obtain ⟨_hJMatched, _hJNineLow, _hJEighteenLow, _hJRows,\n    hHToEleven, hHToThirteen⟩ := hJCoreFields");
const joined=[
"columnSum f U 5 = 6 ∧ columnSum c C 5 = 11 ∧ columnSum b B 5 = 3 ∧\n          (columnSum j J 5 = 2 ∨ columnSum j J 5 = 11)",
"columnSum f U 5 = 15 ∧ columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧\n          (columnSum j J 5 = 4 ∨ columnSum j J 5 = 13)"];
const actualJoined=split(resultFields[2],"∨").map(strip);
check("two_full_correlated_result_rows",eq(actualJoined,joined),actualJoined);
contains("joined_F6_actual_implications",proof,"obtain ⟨hH5, hG5, _hHB6, _hGB6⟩ := hIfSix hSix\n      exact Or.inl ⟨hSix, hH5, hG5, hHToEleven hH5⟩");
contains("joined_F15_actual_implications",proof,"obtain ⟨hH5, hG5, _hHB6, _hGB6⟩ := hIfFifteen hFifteen\n      exact Or.inr ⟨hFifteen, hH5, hG5, hHToThirteen hH5⟩");
contains("entire_conjunction_return",proof,"exact ⟨hShared.1, hShared.2.1, hJoined, hHCore, hJCore⟩");
contains("J_mid_nine_row_retained",expandedJ,"(columnSum j J) 5 = 9 ∧ (columnSum c C) 5 = 9");
contains("J_low_and_back_relation_retained",expandedJ,"carry (columnSum j J) 5 = backCarry (columnSum j J) J 4");
contains("H_two_balances_retained",expandedH,"(columnSum b B) 5 + 19 = 2 * (columnSum c C) 5 + backCarry (columnSum c C) C 6");
contains("G_actual_F_balance_retained",expandedH,"columnSum f U 5 = 2 * (columnSum b B) 5 + backCarry (columnSum b B) C 6");
check("no_new_hypothesis_in_source_domain",!ss.binders.includes("columnSum d L 5")&&!ss.binders.includes("r = 6")&&!ss.binders.includes("(j :")&&!ss.binders.includes("(J :"));
const HASH=new Function(P.files["BYTE_HASH.js"].content+"\nreturn {utf8,sha256,gitBlob};")();
const author=new Function("INPUT","HASH",P.files["AUTHOR_DATA.js"].content)(R,HASH);
const authorRaw=JSON.stringify(author,null,2)+"\n";
check("entire_current_author_reproduction",authorRaw===P.files["AUTHOR_DATA_REPORT.json"].content);
check("author51plus89_honest_data_counts",author.repair_checks===51&&author.baseline_current_checks===89&&author.total_checks===140);
check("baseline_author_code_exact",R.baseline_author_program===O.files["AUTHOR_DATA.js"].content);
for(const k of ["native","host","provider_originals","refs"])check("zero_execution_scope:"+k,P[k]===0&&I[k]===0&&M[k]===0);
check("current_source_only_label",P.status==="SOURCE_ONLY_UNCOMPILED"&&M.status==="SOURCE_ONLY_UNCOMPILED");
findings.push(
"The reviewed artifact is corrected R1 packet1e99f14b, not the malformed56ff predecessor. The original independent blocker is retained without a native-failure claim.",
"The correction removes exactly213 bytes from each appended antecedent. Independent balanced parsing extracts the469-byte first branch below the original canonical existential and confirms that the added antecedent contains no nested existential.",
"The entire24 original binders, their exact text, and the whole accepted OlderForks result remain literal. Other r values and both older branch alternatives remain in the preserved parent.",
"Both r=6 and current D5=14 occur only on the conclusion side. The theorem adds no input prefix, sixth coefficient, history, carry or selected-index assumption.",
"The added implication universally strengthens each SAME supplied canonical j/J together with the exact original first-branch record. It does not choose or replace the parent's witness.",
"The actual FifthHistory and retained clocks provide F/A/E growing widths and actual carries; the same parent provides the H/G nongrowing widths. The proof does not identify unrelated cut carries.",
"The accepted11-row TwoRank table, filtered by actual A4=13 and the actual first H-prefix, supplies exactly F4=8,G3=2,G4=4. Independent literal-table evaluation confirms this unique row.",
"The accepted12 growthSources rows supply J3 in{2,11} and J4 in{9,18}. Their full first-branch membership and actual J growth carry are retained.",
"Parent L>=13 and the accepted canonical width bound give t>=19. The six exact canonical time edges use explicit subtraction-successor rewrites and preserve every supplied digit function and width.",
"The canonical_next_columns private helper is a literal copy of its previously reviewed source. Its representation equality and canonical agreement compose in the correct direction.",
"Each width rewrite uses the actual parent equalities B=C, V=U+1, W=U+2 and C=J+1. All current-column uses have room derived from the existing width bounds.",
"The shared17 source/API authority is reused unchanged. Its actual F->A->E points and current D5 produce A5=14,E5=9 and F5=6 or15.",
"The complete14-argument nongrowing H/G profile is reused unchanged. Its full carry bounds, both linear balances and both correlated sixth-column implications are returned.",
"The complete12-argument growing J profile is reused unchanged. The matched low/back relation and all low, middle-nine and high cases remain in the full returned result.",
"The two displayed final rows retain both J alternatives: F5=6 gives H5=11,G5=3,J5 in{2,11}; F5=15 gives H5=13,G5=7,J5 in{4,13}. No disjunct is silently dropped.",
"The full audit independently retains the complete accepted parent audit and expands the new first-branch growthSources literal. Its entire24-argument application and queried endpoint match the source.",
"The R1 changes neither helper nor proof bodies, imports, lexical scope, resource options or any generic result field. Both source and audit have exact inverses to the preserved56ff artifacts.",
"The two generic source authorities remain explicitly source-only and uncompiled in this consumer. This report does not convert source review into native acceptance.",
"The accepted-parent binding explicitly resolves an older FULL16 label: the actual d067 source and its retained audit both have24 arguments. The current interface uses those exact24 arguments.",
"The complete author DATA report reproduces byte for byte:51 repair checks plus89 current baseline checks. Those author checks are supplemental to this independent review.",
"The earlier static delimiter failure is preserved as history. The current source and complete audit headers parse with balanced delimiters and complete statement boundaries.",
"This is an independent source/API/composition review with executable DATA checks. No Lean/kernel/native execution, original acquisition, host execution, controller change or ref action was performed."
);
return {
schema:"p196-independent-actual-first-older-sixth-r1-review-v1",
status:"PASS_SOURCE_API_MATHEMATICS_ONLY",
reviewer:"verification_route",
packet:U.pin(input.packet_raw),historical_packet:U.pin(R.historical_packet_text),
source:U.pin(I.source),audit:U.pin(I.audit),
module:M.module,full_endpoint_count:1,public_argument_counts:[24],
full_endpoint_table:[{name:M.endpoints[0].name,arguments:M.endpoints[0].arguments,complete_public_header:ss.header.trim(),complete_literal_audit:as.header.trim()}],
retained_parent:{source:U.pin(parent),audit:U.pin(parentAudit),binding:U.pin(input.accepted_binding_raw),complete_public_header:ps.header.trim(),complete_expanded_audit:pa.header.trim(),legacy_label_qualification:binding.qualification},
source_authorities:[{report:U.pin(sharedRaw),source:U.pin(shared),audit:U.pin(ctx("ThreeGrowthSixthFourteenAudit.lean")),arguments:[17],native:0},{report:U.pin(firstRaw),source:U.pin(first),audit:U.pin(ctx("FirstOlderForkSixthColumnAudit.lean")),arguments:[14,12],native:0}],
independent_blocker_history:U.pin(input.blocker_report_raw),
exact_repair:{source_bytes_removed:213,audit_bytes_removed:213,first_branch_bytes:U.pin(firstBranch).bytes,first_branch:firstBranch,proof_and_helpers_literal:true},
canonical_edges:edges.map(([name,from,to,fw,tw,offset,can,nextCan])=>({name,from,to,source_width:fw,target_width:tw,time_offset:offset,source_canonical:can,target_canonical:nextCan})),
actual_rank_table_selection:selected,
whole_supplier_headers:[sharedSig.header.trim(),hSig.header.trim(),jSig.header.trim()],
whole_actual_supplier_results:{H14:expandedH,J12:expandedJ},
checks:checks.length,passed:checks.length,failed:0,results:checks,findings_count:findings.length,findings,
author_data_reproduction:{checks:140,report:U.pin(authorRaw),whole_bytes_exact:true},
reviewer_harness_history:{packet:U.pin(input.reviewer_history_raw),failed_attempts:2,corrections:reviewerHistory.attempts.map(x=>({error:x.error,correction:x.correction})),source_changes:0},
qualification:"Source-only; a future independently reviewed original compile, official replay and full-type/axiom audit remain required for native admission.",
scope:{source_changes:0,host:0,native:0,provider_originals:0,controllers:0,refs:0}
};
}
