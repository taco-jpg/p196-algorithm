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


function verifyOriginal215LocalRepair(x) {
 const checks=[],ck=(name,ok,evidence)=>{checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),d=JSON.parse(x.inverse),a=JSON.parse(x.new_api),oa=JSON.parse(x.old_api);
 const h=s=>[...s.matchAll(/^(?:private )?theorem [\s\S]*?(?= := by)/gm)].map(m=>m[0]);
 const decl=s=>{const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_]\w*)\b/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index)>0?s.indexOf("\nend ",m.index):s.length)]));};
 ck("01_original_source_exact",git(d.before)==="ba788edc1f94f8abe57de6ec3d8a7662e0111fbb",{bytes:utf8(d.before).length});
 ck("02_selected_source_exact",git(d.after)==="8f156d132be561a302c7b55f4e4432a89765aaf2"&&d.after===x.source,{bytes:utf8(d.after).length});
 ck("03_inverse_identity",git(x.inverse)==="95b731e39120376cbbe5955166e5b08b9fb5fdd0",null);
 ck("04_single_unique_context",d.stages.length===1&&d.before.indexOf(d.stages[0].old)===d.stages[0].position&&d.before.lastIndexOf(d.stages[0].old)===d.stages[0].position,d.stages.map(s=>({position:s.position,before:s.before_git_blob,after:s.after_git_blob})));
 const t=d.stages[0];
 ck("05_whole_forward_exact",d.before.slice(0,t.position)+t.new+d.before.slice(t.position+t.old.length)===d.after,null);
 ck("06_whole_inverse_exact",d.after.slice(0,t.position)+t.old+d.after.slice(t.position+t.new.length)===d.before,null);
 const added='  change 9 = (q 3 + carry q 3) % 10 +\n    (q 2 + carry q (L-3)) % 10 at he3\n';
 ck("07_only76bytes_two_ordinary_change_lines",t.new===t.old+added&&utf8(d.after).length-utf8(d.before).length===76,{added,bytes:76});
 ck("08_all9_theorem_headers_exact",h(d.before).length===9&&eq(h(d.before),h(d.after)),h(d.after).map(s=>s.split("\n")[0]));
 const ob=decl(d.before),nb=decl(d.after),changed=Object.keys(nb).filter(k=>nb[k]!==ob[k]);
 ck("09_one_private_body_changed_only",eq(changed,["nearest_growing_profile"])&&Object.keys(nb).length===14,{changed,unchanged:13});
 ck("10_all5_predicate_definitions_exact",["NongrowingProfile","GrowingProfile","SecondTail","SecondProfile","TwoIncomingCases"].every(k=>ob[k]===nb[k]),null);
 ck("11_public_generic_proof_body_exact",ob.two_incoming_ten_five_nine_nine_cases===nb.two_incoming_ten_five_nine_nine_cases,null);
 const controls=s=>s.split("\n").filter(l=>/^(?:import |set_option |#print axioms )/.test(l));
 ck("12_imports_options_prints_exact",eq(controls(d.before),controls(d.after)),controls(d.after));

 ck("13_original_api_exact",git(x.old_api)==="e06dbcf7f67e01a25f1f60549b8cc8eb9ccc04e7",null);
 ck("14_selected_api_exact",git(x.new_api)==="c0f1f845954c9e9f060dc769d1f41df8fe609028",null);
 ck("15_api_only2_source_pin_replacements",x.old_api.split(d.original_source).length-1===2&&x.old_api.replaceAll(d.original_source,d.selected_source)===x.new_api&&x.new_api.replaceAll(d.selected_source,d.original_source)===x.old_api,null);
 ck("16_full13_10_10_statements_audits_exact",eq(a.explicit_argument_counts,[13,10,10])&&eq(a.full_literal_types,oa.full_literal_types)&&eq(a.selected_audits,oa.selected_audits),{arities:a.explicit_argument_counts,audits:a.selected_audits});
 const q=x.original_log_observation,line=q.diagnostic_raw_line,event=JSON.parse(line.slice(line.indexOf("{"))),diag=JSON.parse(x.diagnostic);
 ck("17_saved_original_diagnostic_line_exact",q.git_blob==="b2c0f229114cff041b70c251adad3c9fe2dc5974"&&q.bytes===2555131&&q.diagnostic_line_number===482&&eq(event,diag),{whole_log:q.git_blob,line:q.diagnostic_line_number,full_log_readback:"performed before this record was created; source-only saved Git data"});
 const tail=diag.build_phase.diagnostic_tail;
 ck("18_actual2_failed_sites_and8000tail",tail.length===8000&&tail.includes("IncomingCases.lean:199:42: omega")&&tail.includes("IncomingCases.lean:206:42: omega"),{sites:["199:42","206:42"],native_status:"failed before FIRST/audit acceptance"});
 ck("19_actual_countermodel_aliases_addressed",tail.includes("q (2 + 1) + 0")&&tail.includes("q (2 + 1) + 1")&&tail.includes("carry q (L - (2 + 1))")&&tail.includes("carry q (L - 3)")&&tail.includes("d := ↑(q 3)"),{normalization:"2+1 reduces to3; function and reflected-index atoms then coincide"});
 ck("20_actual_old_error_lines_are_exact_hq3_goals",[199,206].every(n=>d.before.split("\n")[n-1].includes("have hq3 : q 3 = 6 ∨ q 3 = 15 := by omega")),null);
 ck("21_growing_emission_helper_unchanged",ob.growing_successor_emission===nb.growing_successor_emission&&nb.growing_successor_emission.includes("nextColumns q L (i+1) =")&&nb.growing_successor_emission.includes("(q i + carry q (L-(i+1))) % 10"),null);
 ck("22_existing_bounds_and_both_case_rewrites_retained",nb.nearest_growing_profile.includes("carry_bounded q L hq.2.2.1 4")&&nb.nearest_growing_profile.includes("actual_column_bounds q L 3")&&nb.nearest_growing_profile.includes("rw [ix3] at hh4 ht3")&&(nb.nearest_growing_profile.match(/rw \[hq2, hl3\] at he3/g)||[]).length===2&&(nb.nearest_growing_profile.match(/rw \[hl3\] at hl4eq/g)||[]).length===2,{new_mathematical_premises:0});
 ck("23_no_bypass_or_resource_change",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(d.after)&&d.resources_changed===false&&d.new_premises===0,{failed_original_sorryAx:"failure evidence only"});
 const author=Function(x.author_verifier+";return verify215Repair;")()(JSON.parse(x.author_input),{utf8Encode:s=>s,rawIdentity:s=>({computed_git_blob:git(s)})});
 ck("24_author14_reproduced_exactly",author.checks_passed===14&&eq(author,JSON.parse(x.author_checks)),{passed:14,execution:"pure JS byte/static checks only"});
 return {schema:"p196-original215-local-index-normalization-independent-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length,checks,
  scope:{selected_source:d.selected_source,old_source:d.original_source,public_arities:[13,10,10],added_bytes:76,new_premises:0,accepted_results_reexecuted:0,native:false,provider:false,refs:false}};
}
