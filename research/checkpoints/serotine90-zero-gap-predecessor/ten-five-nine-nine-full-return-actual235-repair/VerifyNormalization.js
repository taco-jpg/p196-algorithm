"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}



function flat(s){return s.replace(/\s+/g," ").trim();}
function theoremHeader(source,name){const start=source.indexOf("theorem "+name);if(start<0)throw Error("Missing theorem "+name);const end=source.indexOf(" := by",start);if(end<0)throw Error("Missing proof "+name);return source.slice(start,end);}
function parenthesisBinders(header){const start=header.indexOf("\n"),out=[];let i=start;while(i<header.length){while(i<header.length&&/\s/.test(header[i]))i++;if(header[i]===":")break;if(header[i]!=="(")throw Error("Unexpected binder at "+i);let depth=0,j=i;for(;j<header.length;j++){if(header[j]==="(")depth++;if(header[j]===")"&&--depth===0)break;}if(j===header.length)throw Error("Unclosed binder");const body=header.slice(i+1,j),colon=body.indexOf(":");if(colon<0)throw Error("Untyped binder");for(const n of body.slice(0,colon).trim().split(/\s+/))out.push({name:n,type:flat(body.slice(colon+1))});i=j+1;}return {binders:out,result:header.slice(i+1).trim()};}
function declBlock(source,start){const i=source.indexOf(start);if(i<0)throw Error("Missing "+start);const tail=source.slice(i+start.length),m=/\n(?:\/--|\/-!|private theorem|theorem|def|#print|end )/.exec(tail);return source.slice(i,m?i+start.length+m.index:source.length).trim();}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}


function verifyFullReturn235Repair(input){
 const checks=[],ck=(name,b)=>{if(!b)throw Error(name);checks.push({name,status:"PASS"});},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),f=input.files;
 for(const [name,r]of Object.entries(f))ck("Exact immutable "+name+" identity",git(r.text)===r.git_blob&&utf8(r.text).length===r.utf8_bytes);
 const old=f.original.text,src=f.selected.text,iv=JSON.parse(f.inverse.text),api0=JSON.parse(f.original_api.text),api=JSON.parse(f.api.text),ty0=JSON.parse(f.original_types.text),ty=JSON.parse(f.types.text);
 ck("Selected source and unchanged consumers",iv.original_source===f.original.git_blob&&iv.selected_source===f.selected.git_blob&&iv.unchanged.numeric_source===f.numeric.git_blob&&iv.unchanged.generic_imported_audit===f.generic_audit.git_blob&&iv.unchanged.numeric_imported_audit===f.numeric_audit.git_blob);
 const pub="theorem four_incoming_ten_five_nine_nine_return";
 ck("Whole public proof and suffix are byte-exact",src.slice(src.indexOf(pub))===old.slice(old.indexOf(pub)));
 ck("Imports/options/definitions/generic helper proofs are byte-exact",src.slice(0,src.indexOf("private theorem growing_nine_third"))===old.slice(0,old.indexOf("private theorem growing_nine_third")));
 const defs=[...old.matchAll(/^def (\w+)/gm)].map(m=>m[1]);
 ck("All seven correlated public definitions are exact",defs.length===7&&defs.every(n=>declBlock(old,"def "+n)===declBlock(src,"def "+n)));
 const names=[...old.matchAll(/^(?:private )?theorem (\w+)/gm)].map(m=>m[1]);
 ck("All fourteen theorem headers are exact",names.length===14&&names.every(n=>theoremHeader(old,n)===theoremHeader(src,n)));
 ck("Full23/10/10 public interfaces remain literal",eq(api.public_endpoints.map(x=>x.header),api0.public_endpoints.map(x=>x.header))&&eq(api.public_endpoints.map(x=>x.explicit_arguments),[23,10,10])&&eq(ty.endpoints.map(x=>x.header),ty0.endpoints.map(x=>x.header)));
 ck("All support metadata stays literal",eq(api.full_support_definitions,api0.full_support_definitions)&&eq(api.imported_support_definitions,api0.imported_support_definitions)&&eq(ty.full_support_definitions,ty0.full_support_definitions)&&eq(ty.imported_support_definitions,ty0.imported_support_definitions));
 ck("Both complete imported audits remain exact",api.full_imported_audit_sources.generic===f.generic_audit.text&&api.full_imported_audit_sources.numeric===f.numeric_audit.text);
 ck("All full imported headers/applications are retained",api.public_endpoints.every(e=>{const au=e.explicit_arguments===23?f.generic_audit.text:f.numeric_audit.text;return au.includes(e.header.replace(/^theorem\s+\S+/,"example")+" := by")&&flat(au).includes("exact "+e.fully_qualified_name+" ");}));
 const found=[...old.matchAll(/  obtain ⟨([^\n]+)⟩ :=\n    (late_column_facts|late_nongrowing_cell) (v|c) (V|C) (2|3) (hv|hc) \(by omega\)( hcNG)?\n/g)];
 ck("All twelve literal2/3 helper sites are covered",found.length===12&&input.call_sites.length===12);


 for(const [i,p]of input.call_sites.entries()){
  const m=found[i],ns=m[1].split(",").map(x=>x.trim()),r=m[3],w=m[4],n=Number(m[5]),next=n+1;
  const expected=["  change carry "+r+" "+next+" ≤ 1 at "+ns[2],"  change carry "+r+" ("+w+"-"+next+") ≤ 1 at "+ns[3],"  change carry "+r+" "+next+" = ("+r+" "+n+" + carry "+r+" "+n+") / 10 at "+ns[4],"  change ("+r+" "+n+" + carry "+r+" ("+w+"-"+next+")) / 10 = carry "+r+" ("+w+"-"+n+") at "+ns[5]];
  if(ns.length===7)expected.push("  change ("+r+" "+n+" + carry "+r+" "+n+") % 10 + ("+r+" "+n+" + carry "+r+" ("+w+"-"+next+")) % 10 =\n    nextColumns "+r+" "+w+" "+n+" at "+ns[6]);
  ck("Definitional normalization: "+p.private_theorem+" index"+n,p.original_insert_at_utf16===m.index+m[0].length&&p.insert===expected.join("\n")+"\n"&&eq(p.names,ns)&&p.row===r&&p.width===w&&p.index===n&&(n===2||n===3));
 }
 ck("Existing helpers already supply all bounded recurrences",old.includes("q i ≤ 18 ∧ carry q i ≤ 1 ∧ carry q (i+1) ≤ 1 ∧")&&old.includes("carry q (L-(i+1)) ≤ 1 ∧")&&old.includes("carry q (i+1) = (q i + carry q i) / 10 ∧")&&old.includes("(q i + carry q (L-(i+1))) / 10 = carry q (L-i)"));
 const inserted=input.call_sites.map(p=>p.insert).join("");
 ck("Exactly54 change statements add no new fact",inserted.split("\n").filter(x=>x.trim().startsWith("change ")).length===54&&!/\b(have|axiom|sorry|admit|native_decide|elab|decide|omega)\b/.test(inserted));
 let stCount=0,posCount=0;
 function stage(st){
  if(git(st.full_before)!==st.before_git_blob||git(st.full_after)!==st.after_git_blob||utf8(st.full_before).length!==st.before_utf8_bytes||utf8(st.full_after).length!==st.after_utf8_bytes)throw Error("Stage identity");
  const rs=st.replacements.slice().sort((a,b)=>a.start_utf16-b.start_utf16),back=[];let shift=0,end=-1;
  for(const r of rs){if(r.start_utf16<end||st.full_before.slice(r.start_utf16,r.start_utf16+r.before.length)!==r.before)throw Error("Stage span");end=r.start_utf16+r.before.length;back.push({...r,start_utf16:r.start_utf16+shift});shift+=r.after.length-r.before.length;}
  let a=st.full_before;for(const r of [...rs].reverse())a=a.slice(0,r.start_utf16)+r.after+a.slice(r.start_utf16+r.before.length);if(a!==st.full_after)throw Error("Forward");
  for(const r of [...back].reverse()){if(a.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)throw Error("Inverse span");a=a.slice(0,r.start_utf16)+r.before+a.slice(r.start_utf16+r.after.length);}if(a!==st.full_before)throw Error("Inverse");
  stCount++;posCount+=rs.length;
 }
 for(const file of iv.files){
  ck("Whole boundary identity "+file.role,file.stages[0].before_git_blob===file.original_git_blob&&file.stages.at(-1).after_git_blob===file.selected_git_blob);
  for(let i=0;i<file.stages.length;i++){stage(file.stages[i]);if(i&&file.stages[i-1].full_after!==file.stages[i].full_before)throw Error("Stage chain");}
 }
 ck("All15 stages and16 positions close in both directions",stCount===15&&posCount===16&&iv.files[0].stages.length===12);
 let restored=src;for(const p of input.call_sites){const pos=restored.indexOf(p.insert);if(pos<0)throw Error("Missing inserted block");restored=restored.slice(0,pos)+restored.slice(pos+p.insert.length);}
 ck("Only removing the twelve blocks restores all original bytes",restored===old);
 const oPin=f.original.git_blob,nPin=f.selected.git_blob;
 ck("Type metadata changes only one source pin",f.types.text===f.original_types.text.split(oPin).join(nPin));
 ck("API changes only two source pins and its full-type pointer",f.api.text===f.original_api.text.split(oPin).join(nPin).replace(api0.full_literal_types,f.types.git_blob));
 ck("Historical Clock metadata remains distinct from current5207",api.imported_support_definitions.find(x=>x.name==="TwoElevenIncomingClockProfile").source_git_blob==="f4de3950ad419966cf4a3fd31883364412727d14"&&input.effective_current_clock==="5207a3b59edc247497c92b80195729de356335ed");


 const report=JSON.parse(f.raw_report.text),tail=report.phases.build.diagnostic_tail,locations=[...tail.matchAll(/ZeroGapTenFiveNineNineFourIncomingReturn\.lean:(\d+):(\d+): omega/g)].map(m=>({line:Number(m[1]),column:Number(m[2])}));
 ck("Exact saved diagnostic retains the nine visible locations",eq(locations,[{line:357,column:19},{line:372,column:57},{line:377,column:26},{line:383,column:26},{line:399,column:57},{line:407,column:28},{line:409,column:28},{line:422,column:57},{line:425,column:24}])&&tail===input.diagnostic_tail);
 ck("The observed distinct carry atoms are exact",tail.includes("carry c (C - (2 + 1))")&&tail.includes("carry c (C - 3)")&&tail.includes("carry c (C - (3 + 1))")&&tail.includes("carry c (C - 4)")&&tail.includes("carry c 4"));
 ck("Omitted earlier locations are not invented",input.earlier_diagnostics===null&&!tail.startsWith("error:")&&input.earlier_normalization_status==="PREVENTIVE_SHARED_LOCAL_PATTERN");
 ck("The failed source output is never promoted to acceptance",report.errors.includes("lake build failed")&&tail.includes("sorryAx")&&input.native_result===null);
 ck("No execution, census, controller or ref action",input.native_invocations===0&&input.provider_acquisitions===0&&input.new_censuses===0&&input.controller_edits===0&&input.ref_mutations===0);
 return {schema:"p196-full-return-actual235-normalization-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",source_git_blob:f.selected.git_blob,check_count:checks.length,checks,source_insertions:12,ordinary_change_statements:54,metadata_stages:3,total_stages:stCount,total_positions:posCount,full_public_arguments:[23,10,10],public_generic_proof_unchanged:true,public_profile_definitions_unchanged:7,private_headers_unchanged:13,numeric_source_unchanged:true,imported_audits_unchanged:2,visible_actual_failure_locations:locations,earlier_locations:null,native_invocations:0,provider_acquisitions:0,new_censuses:0,controller_edits:0,ref_mutations:0};
}
