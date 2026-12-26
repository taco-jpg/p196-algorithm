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


function verifyTwoElevenClockSource(input){
 const checks=[],details={};
 function ck(name,ok,evidence){checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);}
 function decls(s){const m=[...s.matchAll(/^(private )?(theorem|def) (\w+)/gm)];return Object.fromEntries(m.map((x,i)=>[x[3],{private:!!x[1],kind:x[2],raw:s.slice(x.index,m[i+1]?.index??s.length)}]));}
 function head(d){return d.raw.slice(0,d.raw.indexOf(":= by")).trimEnd();}
 function clean(s){return s.replace(/\/-[\s\S]*?-\//g,"").trim();}
 function binderNames(type){const z=/^theorem \S+/.exec(type);let s=type.slice(z[0].length),n=0,start=-1,out=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(n===0)start=i+1;n++;}else if(s[i]===")"){n--;if(n===0)out.push(...s.slice(start,i).split(":")[0].trim().split(/\s+/));}else if(s[i]===":"&&n===0)break;}return out;}
 const o=input.original,s=input.selected,d=decls(s),old=decls(o),parent=decls(input.helper_parent),api=input.api;
 ck("selected_original_source_identities",git(o)==="24c6ad4bf66b1ed2fc15c7118f5565a06141844c"&&git(s)==="f4de3950ad419966cf4a3fd31883364412727d14",{original:git(o),selected:git(s),selected_bytes:utf8(s).length});
 const st=input.repair.stages[0];
 ck("whole_two_occurrence_tactic_forward_inverse",input.repair.stages.length===1&&st.occurrences===2&&o.split(st.before).length-1===2&&o.split(st.before).join(st.after)===s&&s.split(st.after).join(st.before)===o,{before:st.before,after:st.after});
 ck("only_std_openings_changed",st.before==="    by_contra hnot\n"&&st.after==="    apply Classical.byContradiction\n    intro hnot\n"&&!/\bby_contra\b/.test(s)&&(s.match(/apply Classical\.byContradiction/g)||[]).length===2,{native_error_in_this_fresh_source:false});
 ck("complete_api_three_pin_replacements",input.original_api_text.split(git(o)).length-1===3&&input.original_api_text.split(git(o)).join(git(s))===input.api_text,{api:git(input.api_text)});
 ck("three_complete_creation_files_remain_historical",input.creation.files.length===3&&input.creation.files.every(f=>f.before===""&&git(f.after)===f.identity.computed_git_blob)&&input.creation.files[0].after===o&&input.creation.files[1].after===input.audit&&input.creation.files[2].after===input.types,{files:input.creation.files.map(f=>({path:f.path,identity:f.identity}))});
 ck("foundation_source_and_only_direct_import",git(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]),{imported_project_count:1});
 ck("fresh_module_api_closure_binding",api.ordered_sources.length===1&&api.ordered_sources[0].source_blob===git(s)&&api.imported_project_closure.length===1&&api.imported_project_closure[0].source_blob===git(input.foundation),{source:api.ordered_sources[0]});
 ck("complete_declaration_inventory",Object.keys(d).length===10&&Object.keys(d).filter(k=>d[k].kind==="def").length===1&&Object.keys(d).filter(k=>d[k].private).length===7&&JSON.stringify(Object.keys(d))===JSON.stringify(Object.keys(old)),{declarations:Object.keys(d)});
 ck("all_headers_and_other_bodies_exact",Object.keys(d).every(k=>d[k].kind==="def"?d[k].raw===old[k].raw:head(d[k])===head(old[k]))&&Object.keys(d).filter(k=>k!=="two_incoming_two_eleven_clock").every(k=>d[k].raw===old[k].raw),{only_modified_body:"two_incoming_two_eleven_clock"});
 ck("exact_source_options_and_no_resource_increase",JSON.stringify(o.match(/^set_option .+$/gm))===JSON.stringify(s.match(/^set_option .+$/gm)),{options:s.match(/^set_option .+$/gm)});
 ck("no_proof_escape_or_meta_command",!/\b(?:sorry|admit|native_decide)\b/.test(s)&&!/^\s*(?:axiom|unsafe|elab|macro|opaque)\b/m.test(s),{source_only:true});
 ck("helper_provenance_source_exact",git(input.helper_parent)==="3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463",{no_helper_parent_import:true});
 for(const name of ["actual_column_bounds","actual_nongrowing_cell","growing_successor_emission","nongrowing_outer_one_impossible"])ck("copied_helper:"+name,clean(d[name].raw)===clean(parent[name].raw),{provenance:"source exact after trailing documentation removal",native_acceptance_inferred:false});
 const exports=["all_clock_eleven_eighteen_impossible","two_incoming_two_eleven_clock"],arities=[6,11];
 ck("exact_public_export_inventory",JSON.stringify(Object.keys(d).filter(k=>!d[k].private&&d[k].kind==="theorem"))===JSON.stringify(exports)&&api.public_endpoints.length===2,{exports});
 for(let i=0;i<exports.length;i++){
  const n=exports[i],a=api.public_endpoints[i],h=head(d[n]),names=binderNames(h);
  ck(n+":complete_type_and_arguments",a.header===h&&a.arity===arities[i]&&JSON.stringify(a.explicit_arguments)===JSON.stringify(names)&&names.length===arities[i],{full_type:h,args:names});
  ck(n+":literal_type_record",input.types.includes(h+"\n"),{type_blob:git(input.types)});
  ck(n+":full_imported_example",input.audit.includes(h.replace(/^theorem \w+/,"example")+" := by")&&input.audit.includes("exact "+a.qualified_endpoint+" "+names.join(" ")),{audit_blob:git(input.audit)});
  ck(n+":source_and_imported_axiom_queries",s.includes("#print axioms "+n)&&input.audit.includes("#print axioms "+a.qualified_endpoint),{no_executed_axiom_claim:true});
 }
 ck("two_audits_seventeen_arguments_exact",api.total_explicit_arguments===17&&JSON.stringify(api.source_print_counts)==="[2]"&&JSON.stringify(api.selected_full_audit_counts)==="[2]"&&(input.audit.match(/^example\b/gm)||[]).length===2&&(s.match(/^#print axioms /gm)||[]).length===2,{full_audit_blob:api.full_imported_audit_sources[0].git_blob,actual_audit_blob:git(input.audit)});
 ck("profile_fourteen_correlated_facts_exact",d.TwoElevenIncomingClockProfile.raw.trim()===api.support_definitions.TwoElevenIncomingClockProfile&&s.includes("exact ⟨hV, hQ5, hVQeq, hvG, hqNG, q0, q1, ql1, ql2, qr1, qr2, v0, vl1, vc⟩"),{profile:api.support_definitions.TwoElevenIncomingClockProfile});
 const excl=d.all_clock_eleven_eighteen_impossible.raw,main=d.two_incoming_two_eleven_clock.raw;
 ck("all_clock_split_derived_from_actual_bound",excl.includes("carry_bounded q L hq.2.2.1 L (Nat.le_refl L)")&&excl.includes("have hclock : carry q L = 0 ∨ carry q L = 1 := by omega"),{no_clock_premise_in_full6:true});
 ck("nongrowing_eleven_eighteen_two_actual_cells",excl.includes("have hL : 2 ≤ L")&&excl.includes("actual_nongrowing_cell q L 0")&&excl.includes("actual_nongrowing_cell q L 1")&&excl.includes("rw [hl1, Nat.add_zero, h1] at he1")&&excl.includes("rcases hrCases with hr0 | hr1"),{reflected_cut:"L-2",source_width_one_not_used_in_NG:true});
 ck("growing_eleven_outer_boundary_has_actual_recursion",excl.includes("next_column_overflow_outer q L hq.1 hG")&&excl.includes("have hl1eq : carry q 1 = q 0 / 10 := by simp only [carry, Nat.add_zero]"),{growth_width_one_covered:true});
 ck("nongrowing_outer_one_uses_admissible_positive_head",d.nongrowing_outer_one_impossible.raw.includes("have hpos := hq.2.1")&&d.nongrowing_outer_one_impossible.raw.includes("actual_nongrowing_cell q L 0 hq hq.1 hNG"),{no_extra_width_premise:true});
 ck("nearest_growing_two_eleven_actual_delayed_head",d.growing_two_eleven_head.raw.includes("(hL : 2 ≤ L)")&&d.growing_two_eleven_head.raw.includes("rw [h1, hq0, hl1] at he1")&&d.growing_two_eleven_head.raw.includes("rw [hh1] at ht1 he1")&&d.growing_two_eleven_head.raw.includes("q 0 = 11 ∧ q 1 = 18"),{source_head:[11,18]});
 ck("nearest_growing_exclusion_uses_same_supplied_join",main.includes("(hvq 0 (by omega)).trans q0")&&main.includes("(hvq 1 (by omega)).trans q1")&&main.includes("have hVW : 2 ≤ nextWidth v V := by rw [hVQ]; omega")&&main.includes("exact all_clock_eleven_eighteen_impossible v V hv hVW hv0 hv1"),{no_new_ancestor:true});
 ck("nongrowing_two_eleven_low_and_high_cuts_are_actual",d.nongrowing_two_eleven_head.raw.includes("carry q (L-1) = 0 ∧ carry q (L-2) = 1")&&d.nongrowing_two_eleven_head.raw.includes("change (q 1 + carry q 1) / 10 = 0")&&d.nongrowing_two_eleven_head.raw.includes("exact ⟨hq0, hq1, hl1, hl2, hh1, hh2⟩"),{low:[0,0],high:[0,1]});
 ck("Q_four_excluded_by_exact_cut_identity",main.includes("have hQ : 4 ≤ Q := by simpa only [nextWidth, hqNG, if_true] using hW")&&main.includes("by_cases heq : Q = 4")&&main.includes("have hi : Q-2 = 2 := by omega\n      rw [hi] at qr2\n      omega"),{assumed_target_width:4,derived_Q_minimum:5,no_added_center_premise:true});
 ck("older_clock_derived_and_actual_width_preserved",main.includes("carry_bounded v V hv.2.2.1 V (Nat.le_refl V)")&&main.includes("exact nongrowing_outer_one_impossible v V hv hvNG hv0")&&main.includes("simpa only [nextWidth, hvG, Nat.one_ne_zero, if_false] using hVQ")&&main.includes("have hV : 4 ≤ V := by omega"),{derived_V_minimum:4,derived_Q_equals:"V+1"});
 ck("growing_one_five_preserves_two_actual_high_cases",d.growing_one_five_head.raw.includes("rcases hrCases with hr0 | hr1eq")&&d.growing_one_five_head.raw.includes("rw [hr0] at ht1 he1")&&d.growing_one_five_head.raw.includes("rw [hr1eq] at ht1 he1")&&d.growing_one_five_head.raw.includes("exact Or.inl ⟨hq1, hl2, hr0⟩")&&d.growing_one_five_head.raw.includes("exact Or.inr ⟨hq1, hl2, hr1eq⟩"),{alternatives:[[4,0,0],[13,1,1]]});
 ck("all_seven_concrete_low_cut_calculations_are_ordinary",s.split("\n").filter(l=>l.trim()==="decide").length===7&&s.includes("rw [hq1, hl1]\n      decide"),{closed_rewritten_equalities:7,native_decide:false});
 ck("source_status_remains_pending",api.native_executed===false&&api.native_acceptance===false&&input.author_index.native===false&&input.repair.native===false,{no_Lean_or_provider_execution:true});
 return {schema:"p196-two-eleven-clock-independent-source-checks-v1",status:"SOURCE_REVIEW_PASS_NATIVE_PENDING",passed:checks.length,failed:0,checks,full_types:api.public_endpoints.map(x=>({endpoint:x.qualified_endpoint,args:x.explicit_arguments,type:x.header})),source:git(s),source_bytes:utf8(s).length,scope:{full_arguments:[6,11],full_audits:2,accepted_project_imports:1,new_scalar_queries:0,native:0,provider:0,refs:0}};
}
