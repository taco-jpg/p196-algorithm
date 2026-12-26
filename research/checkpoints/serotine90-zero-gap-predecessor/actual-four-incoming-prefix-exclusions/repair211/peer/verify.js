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


function verifyOriginal211ThreeRepairs(input) {
 const checks=[],details=[];
 function ck(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id+": "+JSON.stringify(detail));}
 function decls(s){const r=/^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|def|abbrev)\s+([\w']+)/gm,a=[];let m;while((m=r.exec(s)))a.push({name:m[1],start:m.index});return Object.fromEntries(a.map((x,i)=>[x.name,s.slice(x.start,a[i+1]?.start??s.length)]));}
 function header(s){const p=s.indexOf(":= by");if(p<0)throw Error("not theorem");return s.slice(0,p).trimEnd();}
 function args(type){const name=/^(?:private\s+)?theorem\s+\S+/.exec(type);if(!name)throw Error("bad theorem");const s=type.slice(name[0].length),out=[];let level=0,start=-1;for(let i=0;i<s.length;i++){const c=s[i];if(c==="("){if(level===0)start=i+1;level++;}else if(c===")"){level--;if(level===0){const b=s.slice(start,i),k=b.indexOf(":");if(k<0)throw Error("binder");out.push(...b.slice(0,k).trim().split(/\s+/));}}else if(c===":"&&level===0)break;}return out;}
 function apply(s,st,reverse=false){const spans=st.spans.slice().sort((a,b)=>a.offset-b.offset);let shift=0;const ps=spans.map(p=>{const x={offset:reverse?p.offset+shift:p.offset,before:reverse?p.after:p.before,after:reverse?p.before:p.after};shift+=p.after.length-p.before.length;return x;});for(const p of ps.reverse()){if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("span "+st.name);s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);}return s;}
 const expected=[
  {name:"ten509",before:"6dd193e3c6fcbc52bd9d5f07cd28c8ff8f36ff3a",after:"4034d9328b3421ed175b57814f3361f26efd0952",stages:19,bounds:19,changed:["first_nongrowing_profile","second_nongrowing_profile","third_nongrowing_profile","growing_two_eleven_four_impossible","growing_one_five_twelve_return"],numeric:"e0f8a44d2559c5ec7a098029d51fbc0a0924bf3c"},
  {name:"ten1499",before:"f5f4ac6c47c91065497dd425752357314e399c41",after:"bcc81fa61898d2abebc3db8c36bcf8a1d2b815aa",stages:30,bounds:22,changed:["first_nongrowing_profile","second_nongrowing_profile","third_nongrowing_profile","growing_two_thirteen_impossible","growing_one_six_fifteen_large_fourth_impossible","second_growing_profile"],numeric:"c8a134c5df7edfaabdff0fee1f19da5234481f80"},
  {name:"ten140",before:"fb75784059d72c897640f4bf3896675f1a927936",after:"961fda98cd0a2e8e8d181be8887e27933b07bcb1",stages:19,bounds:21,changed:["first_nongrowing_profile","second_nongrowing_profile","third_nongrowing_profile","growing_five_seven_zero_impossible","growing_two_thirteen_impossible","growing_one_six_return"],numeric:"c3fb7d5f805b259448fdc167639882bbd6c9c751"}
 ];
 ck("foundation_exact_source",git(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2",{source:git(input.foundation)});
 ck("carry_bounded_and_admissible_projection",input.foundation.includes("theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1")&&input.foundation.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧"),{premises:"hq.2.2.1; i ≤ L"});
 ck("three_file_inventory",input.delta.files.length===3&&input.api.modules.length===3,{files:3});
 let changedCount=0,unchangedCount=0,publicCount=0,totalBounds=0,stageCount=0;
 for(let fi=0;fi<expected.length;fi++){
  const e=expected[fi],f=input.delta.files[fi],a=input.api.modules[fi],nm=input.numeric[e.name],old=decls(f.before),next=decls(f.after),p=e.name+":";
  ck(p+"actual_source_identities",f.name===e.name&&git(f.before)===e.before&&git(f.after)===e.after&&f.baseline_git_blob===e.before&&f.selected_git_blob===e.after,{before:e.before,after:e.after,bytes:utf8(f.after).length});
  let s=f.before;const stages=[];for(const st of f.stages){if(git(s)!==st.before_git_blob)throw Error("stage before");s=apply(s,st);if(git(s)!==st.after_git_blob)throw Error("stage after");stages.push({name:st.name,before:st.before_git_blob,after:st.after_git_blob,spans:st.spans.length});}
  ck(p+"whole_forward_inverse",s===f.after&&f.stages.length===e.stages&&(()=>{let r=s;for(const st of f.stages.slice().reverse()){r=apply(r,st,true);if(git(r)!==st.before_git_blob)throw Error("reverse hash");}return r===f.before;})(),{stages:f.stages.length,positions:f.stages.reduce((n,x)=>n+x.spans.length,0)});stageCount+=f.stages.length;
  ck(p+"declaration_inventory_exact",JSON.stringify(Object.keys(old))===JSON.stringify(Object.keys(next)),{declarations:Object.keys(old).length});
  const changed=Object.keys(old).filter(k=>old[k]!==next[k]),un=Object.keys(old).filter(k=>old[k]===next[k]);
  ck(p+"only_existing_private_bodies_changed",JSON.stringify(changed)===JSON.stringify(e.changed)&&changed.every(k=>old[k].startsWith("private theorem ")),{changed,unchanged:un});changedCount+=changed.length;unchangedCount+=un.length;
  ck(p+"all_private_full_headers_exact",Object.keys(old).filter(k=>old[k].startsWith("private theorem ")).every(k=>header(old[k])===header(next[k])),{new_premises:0});
  const publics=Object.keys(old).filter(k=>!old[k].startsWith("private "));
  ck(p+"all_public_declarations_and_proof_exact",publics.every(k=>old[k]===next[k])&&f.after.endsWith(a.public_endpoint_suffix)&&f.before.endsWith(a.public_endpoint_suffix),{publics});publicCount+=publics.length;
  const b=f.before.search(/^(?:private\s+)?(?:def|theorem|abbrev)\b/m),c=f.after.search(/^(?:private\s+)?(?:def|theorem|abbrev)\b/m);
  ck(p+"imports_options_and_prefix_exact",f.before.slice(0,b)===f.after.slice(0,c),{imports:f.after.match(/^import .+$/gm),options:f.after.match(/^set_option .+$/gm)});
  const low=[];for(const k of changed){const d=next[k],width=Number(/\(hL : (\d+) ≤ L\)/.exec(header(d))?.[1]);const pat=/have hLow([1-4])Bound : carry q ([1-4]) ≤ 1 :=\n    carry_bounded q L hq\.2\.2\.1 ([1-4]) \(by omega\)/g;const facts=[...d.matchAll(pat)].map(m=>({theorem:k,cut:Number(m[1]),typeCut:Number(m[2]),callCut:Number(m[3]),width}));if(!facts.every(x=>x.cut===x.typeCut&&x.cut===x.callCut&&x.cut<=width))throw Error("bound range");low.push(...facts);}
  ck(p+"all_low_bounds_are_same_row_derived_and_in_range",low.length===e.bounds&&(f.after.match(/have hLow[1-4]Bound/g)||[]).length===low.length,{facts:low});totalBounds+=low.length;
  const endpoint=a.endpoint.split(".").pop(),type=header(next[endpoint]),names=args(type);
  ck(p+"exact_full_twenty_three_argument_type",type===a.full_type&&type===header(old[endpoint])&&names.length===23&&a.explicit_arguments===23,{endpoint:a.endpoint,args:names});
  ck(p+"correlated_support_definitions_exact",Object.entries(a.full_support_definitions).every(([k,v])=>old[k].startsWith(v)&&next[k].startsWith(v)&&old[k].slice(v.length).replace(/\/\-[\s\S]*?\-\//g,"").trim()===""),{definitions:Object.keys(a.full_support_definitions)});
  const audit=a.imported_audit_body,binderType=type.slice(type.indexOf("\n"));
  ck(p+"full_imported_audit_exact",git(audit)===a.imported_audit.git_blob&&input.generic_audits[e.name]===audit&&audit.includes("example"+binderType+" := by")&&audit.includes("exact "+a.endpoint+" "+names.join(" "))&&audit.includes("#print axioms "+a.endpoint),{audit:a.imported_audit.git_blob});
  ck(p+"numeric_actual_consumers_unchanged",git(nm.source)===e.numeric&&(nm.audit.match(/^example\b/gm)||[]).length===2&&nm.audit.includes(nm.source.match(/^namespace\s+(\S+)/m)[1]),{source:git(nm.source),audit:git(nm.audit)});
  ck(p+"no_new_proof_escape_or_meta_command",!/\b(?:sorry|admit|native_decide)\b/.test(f.after)&&!/^\s*(?:axiom|constant|unsafe|elab|macro)\b/m.test(f.after),{native:false});
  details.push({name:e.name,module:f.module,stages,changed,unchanged:un,publics,source:e.after,source_bytes:utf8(f.after).length,bounds:low,full_type:type,audit_identity:git(audit)});
 }
 ck("aggregate_68_stages_17_contexts_62_bounds",stageCount===68&&changedCount===17&&totalBounds===62&&unchangedCount===42&&publicCount===19,{stages:stageCount,changed_contexts:changedCount,bounds:totalBounds,unchanged_declarations:unchangedCount,public_declarations:publicCount});
 const d=input.diagnostics,ev=input.actual_saved_event;
 ck("actual_saved_diagnostic_event_matches",JSON.stringify(d.exact_saved_stdout_record)===JSON.stringify(ev)&&ev.status==="ORIGINAL_BUILD_DIAGNOSTIC_TAIL"&&ev.run_id==="51901881711"&&ev.source_commit==="65eaba2e39b3b30f590d1f5d0dcf8eadc802b5ae",{run:ev.run_id,status:ev.build_phase.status,returncode:ev.build_phase.returncode});
 ck("exact8000_tail_and_unknown_10509_location",ev.build_phase.diagnostic_tail.length===8000&&d.visible_diagnostic_tail_characters===8000&&d.report_body_acquired===false&&d.ten509_measured_error_location===null,{earlier10509location:null,report_body_acquired:false});
 const err=[...ev.build_phase.diagnostic_tail.matchAll(/ZeroGap(TenFourteenNineNine|TenFourteenZero)IncomingReturn\.lean:(\d+):(\d+): omega could not prove the goal:/g)].map(m=>[m[1],Number(m[2]),Number(m[3])]);
 ck("ten_visible_occurrences_eight_distinct_sites",JSON.stringify(err)===JSON.stringify([["TenFourteenNineNine",330,29],["TenFourteenNineNine",336,4],["TenFourteenNineNine",406,38],["TenFourteenNineNine",414,68],["TenFourteenNineNine",414,68],["TenFourteenNineNine",429,68],["TenFourteenNineNine",429,68],["TenFourteenZero",317,38],["TenFourteenZero",469,8],["TenFourteenZero",470,8]]),{sites:err});
 ck("three_modules_are_original_failed_history",d.failure_modules.length===3&&d.failure_modules.every(n=>ev.build_phase.diagnostic_tail.includes("- "+n))&&ev.build_phase.returncode===1,{no_acceptance:true});
 const f=input.delta.files[1],b1499=decls(f.after),o1499=f.before.split("\n"),o140=input.delta.files[2].before.split("\n");
 ck("actual414_429_are_hq_disjunction_sites",/rcases hp1/.test(o1499[413])&&/rcases hp2/.test(o1499[428])&&o1499[412].includes("have hq2")&&o1499[427].includes("have hq3"),{later_inline_changes:"precaution; not separately observed failures"});
 ck("observed330_336_known_carries_normalized",b1499.growing_one_six_fifteen_large_fourth_impossible.includes("simp only [hfive, hl2] at ge2 hl3eq")&&b1499.growing_one_six_fifteen_large_fourth_impossible.includes("simp only [hfourteen, hl2] at ge2 hl3eq")&&b1499.growing_one_six_fifteen_large_fourth_impossible.includes("simp only [hq2, hl3] at ge3 hl4eq"),{sites:[330,336]});
 ck("observed406_414_429_high_bits_split",b1499.second_growing_profile.includes("simp only [hcut] at ge1 ht1")&&b1499.second_growing_profile.includes("simp only [hfirst, hlow, hcut] at ge2 hl3eq ht2")&&b1499.second_growing_profile.includes("simp only [hfirst, hlow, hcut] at ge3 hl4eq ht3"),{cuts:["L-1","L-2","L-3"]});
 const oldCandidate=input.superseded101499,oldLines=oldCandidate.split("\n"),newLines=f.after.split("\n"),changedLines=[];for(let i=0;i<Math.max(oldLines.length,newLines.length);i++)if(oldLines[i]!==newLines[i])changedLines.push({line:i+1,before:oldLines[i],after:newLines[i]});
 ck("four_inline_proofs_normalize_their_own_scope",git(oldCandidate)==="39025445895155dea9b442f1adc1bcc5f43f5c6e"&&changedLines.length===4&&["[htwo, hlow] at hl3eq","[heleven, hlow] at hl3eq","[hseven, hlow] at hl4eq","[hsixteen, hlow] at hl4eq"].every(x=>b1499.second_growing_profile.includes("simp only "+x)),{superseded:git(oldCandidate),changes:changedLines});
 const b140=decls(input.delta.files[2].after);
 ck("observed10140_317_469_470_explicitly_split",o140[316].includes("hq1 : q 1 = 2 ∨ q 1 = 11")&&o140[468].includes("omega")&&o140[469].includes("omega")&&b140.growing_five_seven_zero_impossible.includes("simp only [hcut] at ge1 ht1")&&b140.growing_one_six_return.includes("simp only [hq1, hl2, hcut] at ge2 hl3eq ht2"),{sites:[317,469,470]});
 ck("width_and_same_join_helpers_exact",input.delta.files.every(f=>{const a=decls(f.before),b=decls(f.after);return Object.keys(a).filter(k=>/all_clock|width_three|mirror|actual_column|actual_nongrowing|growing_successor/.test(k)).every(k=>a[k]===b[k]);}),{extra_width_premises:0});
 return {schema:"p196-original211-three-source-repair-independent-mechanical-v1",status:"SOURCE_REVIEW_PASS_NATIVE_PENDING",passed:checks.length,failed:0,checks,details,original_log_binding:input.original_log_binding,observed_diagnostic_sites:err,scope:{source_repairs:3,private_contexts:17,derived_carry_bounds:62,whole_file_stages:68,direct_full_audits:3,direct_full_arguments:69,public_and_numeric_types_changed:0,proof_or_native_execution:false,new_enumeration:false,provider_acquisition:false}};
}
