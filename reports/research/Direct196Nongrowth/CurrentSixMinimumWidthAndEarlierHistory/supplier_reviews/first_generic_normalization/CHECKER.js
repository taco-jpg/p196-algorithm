
function reviewFirstGenericNormalizationR1(input){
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

const checks=[],findings=[],specializations=[];
function check(id,ok,evidence=null){if(!ok)throw Error("Independent normalization delta check failed: "+id);checks.push({id,pass:true,...(evidence===null?{}:{evidence})});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function peq(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
function pin(id,s,p){check(id,peq(U.pin(s),p),U.pin(s));}
function occurrence(s,p){return s.split(p).length-1;}
const P=JSON.parse(input.packet_raw);
pin("genuine9f26_current_packet",input.packet_raw,{bytes:581394,sha256:"2fe385243d33f081551016e1fc4079845cbe48e345f9ed59f06ded5bba9b49ee",git_blob:"9f26b3e4637e0de20c39170389c3eb7130577308"});
check("eleven_current_members",Object.keys(P.files).length===11);
for(const [path,f]of Object.entries(P.files))pin("current_member:"+path,f.content,f);
const I=JSON.parse(P.files["INPUTS.json"].content),C=I.current,R=JSON.parse(P.files["REPAIR.json"].content),M=JSON.parse(P.files["ENDPOINTS.json"].content),O=JSON.parse(I.historical_packet_text);
check("raw_repair_metadata_literal",eq(R,I.repair));
check("raw_endpoint_metadata_literal",eq(M,C.metadata));
pin("genuine_original90d7_packet",I.historical_packet_text,{bytes:388384,sha256:"b8b307bcdb0296a176d73ddf8cc0bb420a3bc2199a4966c98603866608ccd1a2",git_blob:"90d7ad651332248aa663b02780d47d99f9903a5d"});
check("ten_original_members",Object.keys(O.files).length===10);
for(const [path,f]of Object.entries(O.files))pin("original_member:"+path,f.content,f);
const oldSource=O.files["FirstOlderForkSixthColumn.lean.txt"].content,oldAudit=O.files["ImportedAudit.lean.txt"].content,OI=JSON.parse(O.files["INPUTS.json"].content);
pin("exact_original_source0a99",oldSource,{bytes:9513,sha256:"3d7eb745d3990db7b8f9adc7ea70a7bd84e026ca65d8a5a1c63c9c92e1358b23",git_blob:"0a99b9a92a272d49c28f85a40defef5a748a6c49"});
pin("exact_new_source758f",C.source,{bytes:10632,sha256:"fd1852dce6da9049ca6be036517bebd28749498d4fbbe4279d2c70ea73402432",git_blob:"758f45b5deac3e62c26d135f90f8a38494fea25f"});
pin("unchanged_complete_auditc7db",C.audit,{bytes:2432,sha256:"ff415d1562496b08d220ceab0fadc73777d15b23d8ad8981192afe4fc15ebee4",git_blob:"c7dbbb159db6dc3981f9d14e0412328bde15bcc9"});
check("raw_source_and_audit_match",C.source===P.files["FirstOlderForkSixthColumn.lean.txt"].content&&C.audit===P.files["ImportedAudit.lean.txt"].content);
check("whole_audit_byte_identical",C.audit===oldAudit);
pin("genuine_previous132plus20",I.prior_independent_review_text,{bytes:19901,sha256:"1bfe56cd063266ac1e00a57d38d57fe2d2da5140d19f26798d46434e7e4cdf12",git_blob:"ff228d49e9f00bf539d182fe21184f7f0fb96ba2"});
const previous=JSON.parse(I.prior_independent_review_text);
check("prior_math_API_authority_scope",previous.passed===132&&previous.failed===0&&previous.findings_count===20&&previous.scope.native===0);
pin("previous_authority_exact_source",oldSource,previous.source);
pin("previous_authority_exact_audit",oldAudit,previous.audit);
pin("actual_full24_composition_authority",input.actual_review_raw,{bytes:95581,sha256:"7358ebbb95fde19757b0058c76e3817130b49cc1c84904d543a5dfc17774d4d2",git_blob:"448a775d23f4a55b7fa044173e0f5ddea8c02389"});
const actual=JSON.parse(input.actual_review_raw);
check("actual253plus22_reused",actual.status==="PASS_SOURCE_API_MATHEMATICS_ONLY"&&actual.checks===253&&actual.findings_count===22);
check("actual_review_original_generic_binding",actual.source_authorities.some(x=>x.source.git_blob==="0a99b9a92a272d49c28f85a40defef5a748a6c49"&&x.audit.git_blob==="c7dbbb159db6dc3981f9d14e0412328bde15bcc9"&&eq(x.arguments,[14,12])&&x.report.git_blob==="ff228d49e9f00bf539d182fe21184f7f0fb96ba2"));
const F=OI.context["P196/Foundations/LychrelDigitSums.lean"].text;
pin("exact_accepted_Foundation_context",F,{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
const low=signature(F,"column_equation"),back=signature(F,"back_column_equation");
check("exact_low_primitive_result",low.result==="output q i + 10 * carry q (i + 1) = q i + carry q i");
check("exact_back_primitive_result",back.result==="backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)");
check("back_primitive_symmetry_room_contract",back.binders.includes("(hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L)"));
const expectedSites=[
["eh3","h",null,3],["eh4","h",null,4],["ebh4","h","W",4],
["eg3","g",null,3],["eg4","g",null,4],["ebg4","g","W",4],
["eh5","h",null,5],["ebh5","h","W",5],["eg5","g",null,5],["ebg5","g","W",5],
["e3","j",null,3],["eb3","j","N",3],["e4","j",null,4],["eb4","j","N",4],["e5","j",null,5],["eb5","j","N",5]];
check("exact16_declared_sites",R.sites.length===16);
let forward=oldSource,inverse=C.source;
for(let n=0;n<expectedSites.length;n++){
 const [name,q,L,i]=expectedSites[n],s=R.sites[n],kind=L===null?"column_equation":"back_column_equation";
 check("exact_site_identity:"+name,s.name===name&&s.kind===kind&&s.index===i);
 const original=L===null?"  have "+name+" := column_equation "+q+" "+i:"  have "+name+" := back_column_equation "+q+" "+L+" "+i+" "+({h:"hh",g:"hg",j:"hj"}[q])+".2.2.2.1 (by omega)";
 check("exact_existing_Foundation_application:"+name,s.original===original);
 check("unique_original_binding:"+name,occurrence(oldSource,original)===1&&oldSource.split("\n")[s.line-1]===original);
 const actualType=subst((L===null?low:back).result,{q,L:L??"L",i:String(i)});
 const normalized=actualType.replace(/\((3|4|5) \+ 1\)/g,(_,v)=>String(Number(v)+1));
 const inserted="  change "+normalized+" at "+name;
 check("exact_definitional_target:"+name,s.inserted===inserted,{primitive:kind,specialized:actualType,normalized});
 check("immediate_single_change:"+name,s.replacement===original+"\n"+inserted&&occurrence(C.source,s.replacement)===1);
 check("same_indices_functions_widths:"+name,!normalized.includes("+ 1)")&&[3,4,5].includes(i)&&i<6);
 check("constant_Nat_successor_only:"+name,normalized===actualType.replace("("+i+" + 1)",String(i+1)));
 forward=forward.replace(original,s.replacement);inverse=inverse.replace(s.replacement,original);
 specializations.push({name,kind,function:q,width:L,index:i,successor:i+1,original_statement:actualType,normalized_statement:normalized,definitionally_equal_by_Nat_reduction:true});
}
check("nine_low_seven_reflected",specializations.filter(x=>x.kind==="column_equation").length===9&&specializations.filter(x=>x.kind==="back_column_equation").length===7);
check("whole_exact_forward",forward===C.source);
check("whole_exact_inverse",inverse===oldSource);
check("exact1119_added_bytes",U.pin(C.source).bytes-U.pin(oldSource).bytes===1119&&R.source_delta_bytes===1119);
check("exact16_new_change_commands",(C.source.match(/^  change /gm)||[]).length-(oldSource.match(/^  change /gm)||[]).length===16);


const ds=U.declarations(C.source),os=U.declarations(oldSource),names=["nongrowing_eleven_four_eight_sixth_profile","growing_source_sixth_profile"],args=[14,12];
check("all_declaration_names_unchanged",eq(Object.keys(ds),Object.keys(os)));
check("one_private_helper_unchanged",ds.nongrowing_pair.text===os.nongrowing_pair.text&&Object.values(ds).filter(d=>d.private).length===1);
for(let k=0;k<2;k++){
 const name=names[k],s=signature(C.source,name),o=signature(oldSource,name);
 check("entire_public_header_unchanged:"+name,s.header===o.header);
 check("entire_public_domain_unchanged:"+name,s.binders===o.binders);
 check("complete_public_result_unchanged:"+name,s.result===o.result);
 check("exact_public_arity:"+name,U.args(C.source,name).length===args[k]);
 check("metadata_full_statement:"+name,M.endpoints[k].full_type===s.header.trim()&&eq(M.endpoints[k].arguments,U.args(C.source,name)));
 let body=ds[name].body;
 const assigned=R.sites.filter(site=>body.includes(site.replacement));
 check("proof_site_count:"+name,assigned.length===(k===0?10:6));
 for(const site of assigned)body=body.replace(site.replacement,site.original);
 check("whole_proof_inverse:"+name,body===os[name].body);
 check("consumer_full_type_compatibility:"+name,actual.whole_supplier_headers[k+1]===s.header.trim());
}
const examples=[...C.audit.matchAll(/^example\b/gm)].map(m=>m.index);
check("two_complete_literal_audit_examples",examples.length===2);
const endpointTable=[];
for(let k=0;k<2;k++){
 const raw=C.audit.slice(examples[k],examples[k+1]??C.audit.length),a=signature(raw,"",true),s=signature(C.source,names[k]);
 check("full_audit_binders:"+k,a.binders===s.binders);
 check("full_audit_result:"+k,a.result===s.result);
 check("full_audit_endpoint_call:"+k,raw.includes("P196.Direct196Nongrowth.FirstOlderForkSixthColumn."+names[k]));
 endpointTable.push({name:M.endpoints[k].name,arguments:M.endpoints[k].arguments,complete_public_header:s.header.trim(),complete_literal_audit:a.header.trim()});
}
check("two_retained_axiom_queries",(C.audit.match(/#print axioms /g)||[]).length===2);
check("all_metadata_endpoint_records_unchanged",eq(M.endpoints,JSON.parse(O.files["ENDPOINTS.json"].content).endpoints));
check("full2_14_12_scope",P.full_endpoint_count===2&&eq(P.public_argument_counts,[14,12])&&eq(M.endpoints.map(e=>e.argument_count),[14,12]));
check("construction_headers_unchanged",eq(C.construction.headers,OI.construction.headers));
check("construction_prelude_unchanged",C.construction.prelude===OI.construction.prelude);
check("construction_suffix_unchanged",C.construction.suffix===OI.construction.suffix);
check("complete_source_constructor",C.source===C.construction.prelude+C.construction.headers.map((h,k)=>h+C.construction.proofs[k]).join("\n")+C.construction.suffix);
check("only_Foundation_import",eq(C.source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]));
check("imports_options_opens_literal",eq(C.source.split("\n").filter(x=>/^(?:import|open|set_option) /.test(x)),oldSource.split("\n").filter(x=>/^(?:import|open|set_option) /.test(x))));
check("original_width_premises_retained",signature(C.source,names[0]).binders.includes("(hW : 6 ≤ W)")&&signature(C.source,names[1]).binders.includes("(hN : 6 ≤ N)"));
check("all_reflected_indices_have_original_room",specializations.filter(s=>s.kind==="back_column_equation").every(s=>s.index<6&&["W","N"].includes(s.width)));
check("no_new_resource_or_trust_bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(C.source));
check("metadata_pins_current",peq(M.source,U.pin(C.source))&&peq(M.audit,U.pin(C.audit))&&peq(P.source,M.source)&&peq(P.audit,M.audit));
const HASH=new Function(P.files["BYTE_HASH.js"].content+"\nreturn{utf8,sha256,gitBlob};")();
const author=new Function("INPUT","HASH",P.files["AUTHOR_DATA.js"].content)(I,HASH),authorRaw=JSON.stringify(author,null,2)+"\n";
check("whole99_author_report_reproduced",authorRaw===P.files["AUTHOR_DATA_REPORT.json"].content&&author.check_count===99);
check("author_history_preserved",JSON.parse(P.files["CHECKER_HISTORY.json"].content).source_changed===false&&JSON.parse(P.files["CHECKER_HISTORY.json"].content).audit_changed===false);
check("preventive_not_native_failure",P.actual_native_failure_claimed===false&&R.native_failure===false&&R.native_runs===0);
check("no_scalar_or_model_search",P.new_scalar_search===false&&author.new_scalar_search===0&&author.new_model_search===0);
for(const k of ["host","native","provider_originals","refs"])check("no_action:"+k,P[k]===0&&I[k]===0&&author[k]===0);


findings.push(
"The current758f source has exactly16 new definitional change statements:9 low-column and7 reflected-column equations, split10 in the full14 proof and6 in the full12 proof.",
"Each target is generated independently from the exact retained Foundation theorem statement by substituting the actual function, actual width and literal index. No equation orientation, coefficient, carry function or width changes.",
"The only arithmetic reduction is Nat numeral successor3+1=4,4+1=5,5+1=6. No variable subtraction or independently chosen carry is introduced.",
"The seven reflected equations retain the original symmetry arguments and original i<width proof sites. Both unchanged public domains give width>=6, so every specialized index3,4,5 is interior.",
"Every inserted change occurs immediately after its original Foundation application, before the subsequent arithmetic tactic. It exposes an existing proposition rather than adding a new premise or lemma.",
"The complete1119-byte forward/inverse transformation is exact. Removing those16 lines recovers both entire original public proof bodies.",
"Both full14/full12 headers, all caller binders, full return types and the entire2432-byte imported audit remain byte-identical.",
"The private nongrowing_pair helper, Foundation-only import, lexical opens, strict options and resource settings remain literal.",
"The prior132+20 independent source/API/mathematics report is bound to exact0a99 source and c7db audit. This review reuses that mathematical work and inspects only the normalization delta.",
"The separately published actual253+22 full24 composition review uses the same unchanged14/12 public statements. The new proof body therefore requires an additional source authority binding, with no actual-wrapper source edit.",
"The motivating numeral-atom risk was reported from a different module. This generic source has no claimed native failure, and this preventive change is not evidence of successful compilation.",
"The complete99-check author delta report reproduces exactly. This independent report remains cloud DATA/source verification only; native compiler, official replay, complete type/axiom audit and Root admission remain separate."
);
return {
schema:"p196-independent-first-generic-normalization-r1-review-v1",status:"PASS_PREVENTIVE_SOURCE_API_DELTA_ONLY",reviewer:"verification_route",
packet:U.pin(input.packet_raw),source:U.pin(C.source),audit:U.pin(C.audit),historical_packet:U.pin(I.historical_packet_text),original_source:U.pin(oldSource),
prior_independent_source_review:U.pin(I.prior_independent_review_text),actual_consumer_source_review:U.pin(input.actual_review_raw),
module:P.module,full_endpoint_count:2,public_argument_counts:[14,12],full_endpoint_table:endpointTable,
Foundation:{source:U.pin(F),column_equation_header:low.header.trim(),back_column_equation_header:back.header.trim()},
complete_definitional_specializations:specializations,exact_delta:{inserted_lines:16,low_equations:9,reflected_equations:7,source_bytes_added:1119,full_inverse:true,public_types_unchanged:true,whole_audit_unchanged:true,private_helper_unchanged:true},
checks:checks.length,passed:checks.length,failed:0,results:checks,findings_count:findings.length,findings,
author_reproduction:{checks:99,whole_report_exact:true,report:U.pin(authorRaw),history:U.pin(P.files["CHECKER_HISTORY.json"].content)},
scope:{source_edits:0,new_scalar_search:0,new_model_search:0,host:0,native:0,provider_originals:0,controllers:0,refs:0},
qualification:"Preventive proof normalization only. No native compiler failure or native success is claimed for this source."
};
}
