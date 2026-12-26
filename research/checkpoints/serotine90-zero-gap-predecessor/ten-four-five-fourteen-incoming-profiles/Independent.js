
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function imports(s){return [...s.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
function splitHeader(header){
 const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);if(!lead)throw Error("not theorem");
 const names=[];let i=lead[0].length;
 while(i<header.length){
  while(/\s/.test(header[i]||""))i++;
  if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim(),binder_prefix:header.slice(0,i)};
  if(header[i]!=="(")throw Error("unexpected binder at "+i+" "+header.slice(i,i+40));
  let start=++i,depth=1;
  for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
  if(depth)throw Error("unbalanced binder");
  const body=header.slice(start,i-1),colon=body.indexOf(":");if(colon<1)throw Error("binder type");
  names.push(...body.slice(0,colon).trim().split(/\s+/));
 }
 throw Error("no result");
}
function epModule(e,a){return e.module||((e.name||"").includes(".")?e.name.slice(0,e.name.lastIndexOf(".")):a.module);}
function endpointsFor(a,module){
 return (a.endpoints||a.public_endpoints||[]).filter(e=>epModule(e,a)===module).map(e=>{
  const header=e.full_public_type||e.header;
  const p=splitHeader(header),count=e.explicit_argument_count??e.arity??(typeof e.explicit_arguments==="number"?e.explicit_arguments:undefined);
  const suppliedArgs=e.argument_order||e.args||(Array.isArray(e.explicit_arguments)?e.explicit_arguments:undefined);
  if(count!==undefined&&count!==p.args.length)throw Error("API count "+p.name);
  if(suppliedArgs&&JSON.stringify(suppliedArgs)!==JSON.stringify(p.args))throw Error("API args "+p.name);
  return {name:p.name,qualified:module+"."+p.name,header,args:p.args,arity:p.args.length,result:p.result};
 });
}
function statement(s,name){
 const mark="theorem "+name;const start=s.indexOf(mark),end=s.indexOf(" := by",start);if(start<0||end<0)throw Error(name);
 return s.slice(start,end);
}
function containsLiteral(v,s){if(typeof v==="string")return v===s; if(Array.isArray(v))return v.some(x=>containsLiteral(x,s));if(v&&typeof v==="object")return Object.values(v).some(x=>containsLiteral(x,s));return false;}
function topDecl(s,n){
 const m=new RegExp("^(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive) "+n+"\\b","m").exec(s);
 if(!m)throw Error("missing declaration "+n);
 const r=s.slice(m.index),e=/\n(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive|#print|#check|end)\b/.exec(r);
 return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();
}

function verify(input) {
  const checks=[];
  const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const src=input.files.source, api=JSON.parse(input.files.api), types=JSON.parse(input.files.types);
  const audit=input.files.audit, endpoint=api.endpoints[0], header=endpoint.full_public_type;
  check("Source exact Git and UTF-8 identity",gitBlob(src)===api.source_git_blob&&utf8(src).length===api.source_utf8_bytes);
  check("Single Foundation import",eq(imports(src),["P196.Foundations.LychrelDigitSums"]));
  check("Accepted Foundation source identity",gitBlob(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("One full unspecialized public endpoint",(src.match(/^theorem /gm)||[]).length===1&&statement(src,endpoint.short_name)===header);
  const parsed=splitHeader(header);
  check("Exact eight named inputs",eq(parsed.args,["q","L","hq","hW","h0","h1","h2","h3"])&&endpoint.explicit_argument_count===8);
  check("Target-width-only caller",header.includes("(hW : 4 ≤ nextWidth q L)")&&!header.includes("(hL")&&!/Exists|∃|orbit|196/.test(header));
  check("All four output alternatives retained",header.includes("(h2 : nextColumns q L 2 = 5 ∨ nextColumns q L 2 = 14)")&&header.includes("(h3 : nextColumns q L 3 = 5 ∨ nextColumns q L 3 = 14)"));
  check("Complete result definition",parsed.result==="TenFourFiveFourteenIncomingProfile q L"&&api.full_support_definitions.TenFourFiveFourteenIncomingProfile.endsWith("4 ≤ L ∧ (NongrowingProfile q L ∨ GrowingProfile q L)"));
  check("Full type record exactly matches API",eq(types.full_public_types,[header])&&eq(types.explicit_argument_counts,[8])&&types.source_git_blob===api.source_git_blob);
  for(const [name,definition]of Object.entries(api.full_support_definitions)){
    check("Nonempty exact definition "+name,typeof definition==="string"&&definition.length>40&&definition===topDecl(src,name)&&definition===types.full_support_definitions[name]);
  }
  check("Exactly three public support definitions",Object.keys(api.full_support_definitions).length===3&&(src.match(/^def /gm)||[]).length===3);
  check("Imported audit complete exact boundary",audit.includes(header.replace(/^theorem \w+/,"example")+" := by"));
  check("Imported audit exact eight arguments",audit.includes("exact "+endpoint.name+" q L hq hW h0 h1 h2 h3")&&audit.includes("#check @"+endpoint.name));
  check("One source axiom audit",(src.match(/^#print axioms /gm)||[]).length===1&&src.includes("#print axioms "+endpoint.short_name));
  check("Audit sole direct target import",eq(imports(audit),[api.module]));
  check("Donor helper source identity",gitBlob(input.donor)==="50864499c100ec0ca70d3ef40dcf54af139a8561");
  for(const entry of api.helper_provenance.copied_declarations)
    check("Exact ordinary copied helper "+entry.name,entry.full_declaration===topDecl(src,entry.name)&&entry.full_declaration===topDecl(input.donor,entry.name));
  check("No imported private resolver",!/\belab\b|\bmacro\b|mkPrivateName|mkConst/.test(src));
  for(const entry of api.foundation_api_signatures)
    check("Exact Foundation interface "+entry.name,statement(input.foundation,entry.name)===entry.signature);
  const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("No proof escape or runtime command",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#eval|#reduce/.test(clean));
  check("Resource options match exact donor",eq(src.match(/^set_option .*$/gm),input.donor.match(/^set_option .*$/gm)));
  check("Five complete private proofs",(src.match(/^private theorem /gm)||[]).length===5&&["growing_step","nongrowing_profile","growing_profile"].every(n=>topDecl(src,n).includes(" := by")));
  const gp=topDecl(src,"growing_profile");
  check("Source width3 handled before column3 emission",gp.indexOf("have hL4 : 4 ≤ L")>0&&gp.indexOf("have hL4 : 4 ≤ L")<gp.indexOf("growing_step q L 3")&&gp.includes("have hEq : L = 3")&&gp.includes("carry q 3 = 1")&&gp.includes("carry q 1 = 1"));
  check("All active low bounds explicitly normalized",[2,3,4].every(i=>gp.includes("change carry q "+i+" ≤ 1"))&&[2,3,4].every(i=>gp.includes("change carry q (L-"+i+") ≤ 1")));
  check("Each growing delayed reflected index explicitly normalized",[1,2,3].every(i=>gp.includes("show L-"+i+"+1 = "+(i===1?"L":"L-"+(i-1))+" by omega")));
  check("Growing scalar branch substitutions remain local and explicit",gp.includes("rw [hl3] at e4")&&gp.includes("rw [hq2, hl3, hh2] at f3")&&gp.includes("rw [hh3eq] at t3 f3"));
  check("All nine literal profiles preserved",eq(api.case_table,input.expected_case_table)&&api.case_table.length===9&&api.case_table.filter(x=>x.clock===0).length===4);
  for(let r=0;r<api.case_table.length;r++){
    const x=api.case_table[r],q=x.source,lo=x.low,hi=x.reflected,T=x.target;
    let ok=q.every(n=>Number.isInteger(n)&&n>=0&&n<=18)&&lo.every(n=>n===0||n===1)&&hi.every(n=>n===null||n===0||n===1)&&lo[0]===0&&hi[0]===x.clock;
    for(let i=0;i<4;i++){
      ok=ok&&lo[i+1]===Math.floor((q[i]+lo[i])/10);
      if(hi[i+1]===null)ok=ok&&q[i]>=10*hi[i]&&q[i]+1<10*(hi[i]+1);
      else ok=ok&&hi[i]===Math.floor((q[i]+hi[i+1])/10);
      const out=x.clock===0?2*q[i]+lo[i]+hi[i+1]-10*(lo[i+1]+hi[i]):
        i===0?q[0]+1-10*lo[1]:q[i]+q[i-1]+lo[i]+hi[i]-10*(lo[i+1]+hi[i-1]);
      ok=ok&&out===T[i];
    }
    check("Fixed displayed profile "+r+" satisfies four actual cell identities",ok,{clock:x.clock,target:T,source:q});
  }
  check("Mixed output choices force NG in displayed necessary result",api.case_table.filter(x=>x.target[2]!==x.target[3]).every(x=>x.clock===0));
  const control=(0,eval)(input.control_code)();
  check("Single specified numeric control reproduces exactly",eq(control,JSON.parse(input.control_data)));
  check("Full specified canonical row, carry and join verified",Object.values(control.checks).length===9&&Object.values(control.checks).every(Boolean)&&control.seed==="10039224"&&control.step==="52332225");
  check("False preliminary NG exclusion explicitly corrected",api.preliminary_correction.includes("was false")&&src.includes("source5/2/2/12")&&control.carry[4]===1&&control.carry[control.source_width-4]===1);
  check("No unknown-state search or actual196 claim",api.scope.new_unknown_state_census_queries===0&&control.unknown_state_searches===0&&control.actual196_occurrence_claim===false&&api.scope.actual196_occurrence_claim===false);
  check("All complete four-file forward/inverses",input.inverse.stages.length===4&&input.inverse.stages.every(s=>{
    let current="";for(const e of s.edits){if(current.slice(e.position,e.position+e.before.length)!==e.before)return false;current=current.slice(0,e.position)+e.after+current.slice(e.position+e.before.length);}
    if(current!==input.files[s.role]||gitBlob(current)!==s.after_git_blob||utf8(current).length!==s.after_utf8_bytes)return false;
    for(const e of s.reverse_edits){if(current.slice(e.position,e.position+e.before.length)!==e.before)return false;current=current.slice(0,e.position)+e.after+current.slice(e.position+e.before.length);}
    return current===""&&gitBlob(current)===s.before_git_blob;
  }));
  return {schema:"p196-ten-four-five-fourteen-author-verification-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,fixed_profile_rows_checked:9,specified_numeric_controls_checked:1,unknown_state_searches:0,compiler_invocations:0,accepted_proof_replays:0,provider_acquisitions:0,ref_mutations:0,limitation:"Structural source checks and exact displayed-value arithmetic are not Lean elaboration or a new finite census."};
}

function independentReview(input) {
  const checks=[];
  const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const s=input.files.source, a=JSON.parse(input.files.api), t=JSON.parse(input.files.types), au=input.files.audit;
  const reproduced=verify(input);
  check("Author49 reproduced from complete exact source input",reproduced.check_count===49&&reproduced.checks.every(x=>x.pass));
  for(const [role,pin] of Object.entries({source:"5c1017909f53cca75fc5a54ac958eccc1e32e8fc",api:"ad9a1fe09c12ca56765c1cee6cc82fb326864dd4",types:"af6d962de4ee35c28d7c62f0e3af550ec090f268",audit:"2a249f227758dd2c429f3d6a31939a72eb13ede1"}))check("Independent complete "+role+" identity",gitBlob(input.files[role])===pin);
  check("Single accepted Foundation, no new dependency assumption",gitBlob(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&eq(imports(s),["P196.Foundations.LychrelDigitSums"]));
  const header=statement(s,"ten_four_five_fourteen_incoming_profile");
  check("Exact full unspecialized eight-input statement",header===a.endpoints[0].full_public_type&&header===t.full_public_types[0]&&eq(splitHeader(header).args,["q","L","hq","hW","h0","h1","h2","h3"]));
  check("Target-width premise is not replaced by stronger source-width premise",header.includes("(hW : 4 ≤ nextWidth q L)")&&!/\(hL/.test(header));
  check("Full result keeps derived width and both actual clock branches",a.full_support_definitions.TenFourFiveFourteenIncomingProfile.includes("4 ≤ L ∧ (NongrowingProfile q L ∨ GrowingProfile q L)"));
  check("All three support definitions identical across source/API/type",Object.entries(a.full_support_definitions).every(([k,v])=>v===topDecl(s,k)&&v===t.full_support_definitions[k]));
  check("Imported example applies the full theorem without specialization",au.includes(header.replace(/^theorem \w+/,"example")+" := by")&&au.includes("exact "+a.endpoints[0].name+" q L hq hW h0 h1 h2 h3"));
  const rows=input.expected_case_table;
  check("Exactly four nongrowing and five growing displayed rows",rows.length===9&&rows.filter(r=>r.clock===0).length===4&&rows.filter(r=>r.clock===1).length===5);
  const expectedTargets=[[10,4,5,5],[10,4,5,14],[10,4,14,5],[10,4,14,14]];
  check("Every nongrowing target pair retained",eq(rows.filter(r=>r.clock===0).map(r=>r.target),expectedTargets));
  check("Growing branch excludes only mixed pairs",rows.filter(r=>r.clock===1).every(r=>r.target[2]===r.target[3])&&rows.filter(r=>r.clock===1&&r.target[2]===5).length===3&&rows.filter(r=>r.clock===1&&r.target[2]===14).length===2);
  for(let k=0;k<rows.length;k++){
    const r=rows[k],q=r.source,l=r.low,h=r.reflected;
    let ok=l[0]===0&&h[0]===r.clock&&q.every(x=>x>=0&&x<=18);
    for(let j=0;j<4;j++)ok=ok&&l[j+1]===Math.floor((q[j]+l[j])/10);
    for(let j=0;j<4;j++)if(h[j+1]!==null)ok=ok&&h[j]===Math.floor((q[j]+h[j+1])/10);
    if(r.clock===0){for(let j=0;j<4;j++)ok=ok&&(r.target[j]+10*(l[j+1]+h[j])===2*q[j]+l[j]+h[j+1]);}
    else {ok=ok&&(r.target[0]+10*l[1]===q[0]+1);for(let j=1;j<4;j++)ok=ok&&(r.target[j]+10*(l[j+1]+h[j-1])===q[j]+q[j-1]+l[j]+h[j]);}
    check("Displayed profile "+(k+1)+" satisfies exact forward/reflected/emission equations",ok);
  }
  check("Final growing reflected cut remains bounded and free",rows.filter(r=>r.clock===1).every(r=>r.reflected[4]===null)&&a.full_support_definitions.GrowingProfile.includes("carry q (L-4) ≤ 1")&&!/carry q \(L-4\) =/.test(a.full_support_definitions.GrowingProfile));
  const control=JSON.parse(input.control_data),digits=n=>Array.from(n.toString()).reverse().map(Number);
  const n=10039224n,rev=BigInt(n.toString().split("").reverse().join("")),sum=n+rev,d=digits(n),e=digits(sum),q=d.map((v,i)=>v+d[d.length-1-i]),c=[0];
  for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));
  check("Independent specified numeric sum and complete digit representations",rev===42293001n&&sum===52332225n&&eq(d,control.source_digits_low_first)&&eq(e,control.target_digits_low_first));
  check("Independent full source row/carries/output join",eq(q,control.source_row)&&eq(c,control.carry)&&c[q.length]===0&&q.every((x,i)=>(x+c[i])%10===e[i]));
  check("Corrected NG10455 branch matches the exact specified witness",eq(e.map((v,i)=>v+e[e.length-1-i]),control.target_row)&&eq(control.target_row.slice(0,4),[10,4,5,5])&&eq(rows[0].source,q.slice(0,4))&&rows[0].source[3]===12);
  check("Source width3 is discharged before column3 transition",s.indexOf("have hL4 : 4 ≤ L")<s.indexOf("growing_step q L 3")&&s.includes("have hEnd : carry q 3 = 1")&&s.includes("have hLow : carry q 1 = 1"));
  check("Carry branch completeness uses admissibility carry bound",s.includes("carry_bounded q L hq.2.2.1 L (Nat.le_refl L)")&&s.includes("have hG : carry q L = 1 := by omega"));
  const uncommented=s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
  check("No sorry/admit/custom axiom/native escape",!/^\s*(?:axiom|opaque)\b/m.test(uncommented)&&! /\b(?:sorry|admit|native_decide|run_tac|unsafe)\b/.test(uncommented));
  check("No new canonical choice or actual196 occurrence claim in theorem",! /canonical_exists|Classical\.choose|orbit/.test(header)&&! /canonical_exists|Classical\.choose/.test(uncommented));
  check("Four whole-file creation inverses retain complete before and after bodies",input.inverse.stages.length===4&&input.inverse.stages.every(z=>z.edits.length===1&&z.edits[0].before===""&&z.edits[0].after===input.files[z.role]&&z.reverse_edits[0].before===input.files[z.role]&&z.reverse_edits[0].after===""));
  return {schema:"p196-ten-four-five-fourteen-root-independent-review-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,author49_reproduced:true,source_changed:false,fixed_displayed_rows:9,specified_numeric_controls:1,new_state_searches:0,native_processes:0,provider_actions:0,full_arguments:[8],limitation:"These exact source and displayed-value checks supplement the independent mathematical review; Lean elaboration remains required."};
}
