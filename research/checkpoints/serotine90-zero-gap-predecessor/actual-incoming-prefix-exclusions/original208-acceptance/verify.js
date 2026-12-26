function utf8Bytes(text) {
  const out=[]; for (const c of text) { const p=c.codePointAt(0);
    if(p<128)out.push(p); else if(p<2048)out.push(192|(p>>>6),128|(p&63));
    else if(p<65536)out.push(224|(p>>>12),128|((p>>>6)&63),128|(p&63));
    else out.push(240|(p>>>18),128|((p>>>12)&63),128|((p>>>6)&63),128|(p&63));
  } return out;
}
function sha256Text(text) {
 const b=utf8Bytes(text),n=b.length,lo=(n*8)>>>0,hi=Math.floor(n/536870912);
 b.push(128);while(b.length%64!==56)b.push(0);
 for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);
 for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],ro=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){
  const w=[];for(let t=0;t<16;t++)w[t]=((b[off+4*t]<<24)|(b[off+4*t+1]<<16)|(b[off+4*t+2]<<8)|b[off+4*t+3])>>>0;
  for(let t=16;t<64;t++){const a=w[t-15],z=w[t-2];w[t]=(w[t-16]+(ro(a,7)^ro(a,18)^(a>>>3))+w[t-7]+(ro(z,17)^ro(z,19)^(z>>>10)))>>>0;}
  let[a,c,d,e,f,g,h,j]=H;
  for(let t=0;t<64;t++){const t1=(j+(ro(f,6)^ro(f,11)^ro(f,25))+((f&g)^(~f&h))+K[t]+w[t])>>>0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
  [a,c,d,e,f,g,h,j].forEach((x,i)=>H[i]=(H[i]+x)>>>0);
 }
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}

function sha1Bytes(input) {
 const n=input.length, size=Math.ceil((n+9)/64)*64;
 const data=new Uint8Array(size);data.set(input);data[n]=128;
 const bits=BigInt(n)*8n;for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(8*i))&255n);
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rol=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,w=new Uint32Array(80);
 for(let off=0;off<size;off+=64){
  for(let i=0;i<16;i++){let p=off+4*i;w[i]=((data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3])>>>0;}
  for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let a=h0,b=h1,c=h2,d=h3,e=h4;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}
   const temp=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=temp;
  }
  h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
 }
 return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlobText(text,utf8Bytes) {
 const body=utf8Bytes(text),head=utf8Bytes("blob "+body.length+"\0");
 const both=new Uint8Array(head.length+body.length);both.set(head);both.set(body,head.length);
 return sha1Bytes(both);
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


/* Read-only original208 log/source verifier. No Python, Lean, archive, or network execution. */
function verifyOriginal208(input) {
 const checks=[];
 const stable=x=>Array.isArray(x)?JSON.stringify(x.map(y=>JSON.parse(stable(y)))):x&&typeof x==="object"?JSON.stringify(Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))]))):JSON.stringify(x);
 const eq=(a,b)=>stable(a)===stable(b);
 const count=(s,t)=>s.split(t).length-1;
 const ok=(id,condition,details)=>{if(!condition)throw Error(id+": "+JSON.stringify(details));checks.push({id,status:"PASS",details});};
 const rec=s=>({bytes:utf8Bytes(s).length,computed_git_blob:gitBlobText(s,utf8Bytes),sha256:sha256Text(s)});
 const body=(s,n)=>{const start=s.indexOf("def "+n+"(");if(start<0)throw Error("Missing function "+n);const m=/^(?:def|class)\s/m.exec(s.slice(start+1));return s.slice(start,m?start+1+m.index:s.length);};
 const p=JSON.parse(input.text.provider),m=JSON.parse(input.text.manifest),z=JSON.parse(input.text.nullManifest);
 const helper=input.text.helper,runner=input.text.runner,workflow=input.text.workflow,core=input.text.originalCore,targets=input.text.targetConstants;
 const spec=literalAssignment(helper,"SPEC"),recovery=literalAssignment(helper,"RECOVERY205");
 const target={};for(const n of ["APPLICATION_MODULES","APPLICATION_BLOBS","APPLICATION_AUDITS","APPLICATION_PUBLIC_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_RESULT_TYPES","APPLICATION_IMPORTED_AUDIT_INPUTS","APPLICATION_ENDPOINTS","APPLICATION_IMPORTS"])target[n]=literalAssignment(targets,n);
 const identities={};for(const [name,pin] of Object.entries(input.pins)){const r=rec(input.text[name]);if(r.computed_git_blob!==pin.git_blob||r.bytes!==pin.utf8_bytes||r.sha256!==pin.sha256)throw Error("Input identity: "+name);identities[name]=r;}
 ok("01_exact_text_inputs",Object.keys(identities).length===25,{count:25,identities});
 ok("02_original208_authority",p.source_commit==="5b99425ec1064006ba4aa759ca8544fc74bec0e5"&&p.base_commit==="c01b53f781e51e0a4bbe6446c59b8735d429688c"&&p.run_id===51898600920&&p.job_id===160456502120&&p.run_attempt===1&&p.original_log.sha===identities.log.computed_git_blob&&p.original_log.bytes===identities.log.bytes,{source:p.source_commit,base:p.base_commit,run:p.run_id,job:p.job_id,attempt:1});
 const restored=JSON.parse(JSON.stringify(m));restored.base_commit=null;
 ok("03_bound_manifest_only_base",z.base_commit===null&&m.base_commit===p.base_commit&&eq(restored,z),{bound:identities.manifest,null:identities.nullManifest});
 ok("04_reviewed_executable_bindings",m.continuation_source_git_blob===p.source_helper&&p.source_helper===identities.helper.computed_git_blob&&m.imported_runner_git_blob===p.imported_runner&&p.imported_runner===identities.runner.computed_git_blob&&p.workflow===identities.workflow.computed_git_blob&&m.original_core_git_blob===identities.originalCore.computed_git_blob,{helper:p.source_helper,runner:p.imported_runner,workflow:p.workflow,original_core:m.original_core_git_blob});
 const lines=input.text.log.split(/\r?\n/),events=[];
 for(let i=0;i<lines.length;i++){const match=/^\uFEFF?(\d{4}-\d\d-\d\dT\S+Z) (.*)$/.exec(lines[i]);if(match&&match[2].startsWith("{"))events.push({line:i+1,time:match[1],raw_json:match[2],value:JSON.parse(match[2])});}
 ok("05_whole_log_json_events",events.length===12&&events.every((e,i)=>i===0||e.time>=events[i-1].time),{count:events.length,lines:events.map(e=>e.line)});
 const status=s=>{const a=events.filter(e=>e.value.status===s);if(a.length!==1)throw Error("Unique event "+s);return a[0];};
 const pre=status("ORIGINAL202_CONTINUATION_PREFLIGHT_PASSED"),host=status("ISOLATED_GITHUB_HOSTED_STORAGE_CONFIRMED"),diagnostic=status("ORIGINAL202_AUTHENTICATED_AUDIT2_ERROR"),prepare=status("EXACT_ORIGINAL202_PRODUCTS_READY_FOR_REMAINING_IMPORTED_EXAMPLES"),done=status("ALL_TWENTY_FULL_IMPORTED_EXAMPLES_COMPLETED_ACROSS_ORIGINAL202_AND_CONTINUATION"),compact=status("EXACT_ORIGINAL202_SOURCE_REPLAYS_AND_TWENTY_FULL_IMPORTED_EXAMPLES_ACCEPTED"),collection=status("ORIGINAL202_CONTINUATION_RECEIPT_IDENTITIES");
 const outcomes=events.filter(e=>Object.hasOwn(e.value,"ordinal"));
 ok("06_unique_ordered_execution",eq(outcomes.map(e=>e.value.ordinal),[2,3,4,5,6])&&pre.line<host.line&&host.line<diagnostic.line&&diagnostic.line<prepare.line&&prepare.line<outcomes[0].line&&outcomes.at(-1).line<done.line&&done.line<compact.line&&compact.line<collection.line,{event_order:events.map(e=>e.value.status??"Audit"+e.value.ordinal)});
 ok("07_preflight_scope",eq(pre.value,{argument_total:188,current_imported_examples:15,current_kernel_replays:0,current_source_compilations:0,original_first_replays:7,original_source_modules:7,preserved_imported_examples:5,products:315,status:"ORIGINAL202_CONTINUATION_PREFLIGHT_PASSED"}),pre.value);
 ok("08_original_host_and_carrier",host.value.source_commit===p.source_commit&&host.value.runner_environment==="github-hosted"&&host.value.shared_execution_host_materialization===false&&host.value.recovery_artifact_id===17891790786&&host.value.nested_original_artifact_id===17889833128,{host:host.value,original_source:spec.source_commit});
 const diagnosticIdentity=rec(diagnostic.value.diagnostic);
 ok("09_exact_recovered_original_diagnostic",diagnostic.value.original_run_id===spec.run_id&&diagnosticIdentity.bytes===935&&eq(diagnosticIdentity,diagnostic.value.identity)&&diagnosticIdentity.sha256===spec.original_error.sha256&&diagnosticIdentity.bytes===spec.original_error.bytes&&diagnosticIdentity.computed_git_blob==="f675de6f14f9c69c68b5de2301d3f1b35fec71e7",{identity:diagnosticIdentity,raw_text_recovered_from_log:true});
 ok("10_prepared_original315",prepare.value.products===315&&prepare.value.installed_files===316&&prepare.value.source_module_compilations===0&&prepare.value.kernel_replay_invocations===0&&prepare.value.preserved_imported_examples===5&&prepare.value.remaining_imported_examples===15,prepare.value);
 ok("11_manifest_matches_original_source_constants",eq(m.source_modules,target.APPLICATION_MODULES)&&eq(m.source_git_blobs,target.APPLICATION_BLOBS)&&eq(m.audited_endpoints,target.APPLICATION_AUDITS)&&eq(m.explicit_argument_counts,target.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)&&eq(m.complete_public_types,target.APPLICATION_PUBLIC_TYPES)&&eq(m.complete_result_types,target.APPLICATION_RESULT_TYPES),{modules:7,endpoints:20,types:"exact original target_constants.py literals"});
 function binders(type){let s=type.replace(/^theorem\s+[A-Za-z0-9_]+/,""),pos=0,out=[];while(pos<s.length){while(/\s/.test(s[pos]??""))pos++;if(s[pos]===":")return out;if(s[pos]!=="(")throw Error("Unexpected binder at "+s.slice(pos,pos+40));let start=++pos,depth=1;while(pos<s.length&&depth){if(s[pos]==="(")depth++;if(s[pos]===")")depth--;if(depth)pos++;}if(depth)throw Error("Unclosed binder");const inside=s.slice(start,pos);let colon=inside.indexOf(":");if(colon<1)throw Error("Missing binder type");out.push(...inside.slice(0,colon).trim().split(/\s+/));pos++;}throw Error("Missing result colon");}
 function leanCode(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else {if(s[i]==="\n")out+="\n";i++;}continue;}if(s.slice(i,i+2)==="/-"){depth=1;i+=2;continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}if(s[i]==='"'){out+=" ";i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}continue;}out+=s[i++];}if(depth)throw Error("Unclosed Lean comment");return out;}
 const headerRows=[],auditRows=[];
 for(let i=0;i<7;i++){
   const row=m.imported_audit_inputs[i],raw=input.text["audit"+i],source=input.text["canonical"+i],codes=leanCode(source),cleanaudit=leanCode(raw);
   if(row.module!==m.source_modules[i]||row.git_blob!==identities["audit"+i].computed_git_blob||identities["canonical"+i].computed_git_blob!==m.source_git_blobs[row.module])throw Error("Audit/module source identity "+i);
   const imports=[...codes.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
   if(!eq(imports,target.APPLICATION_IMPORTS[row.module]))throw Error("Canonical source imports "+i);
   if(!raw.startsWith("import "+row.module+"\n"))throw Error("Wrong audit import "+i);
   if((raw.match(/^example\b/gm)||[]).length!==row.endpoints.length)throw Error("Example count "+i);
   if((raw.match(/^#print axioms /gm)||[]).length!==row.endpoints.length)throw Error("Axiom print count "+i);
   if(/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|elab|macro|run_cmd)\b/m.test(codes+"\n"+cleanaudit))throw Error("Unchecked gap/declaration "+i);
   for(const endpoint of row.endpoints){
     const publicType=m.complete_public_types[endpoint],header=publicType.replace(/^theorem\s+[A-Za-z0-9_]+/,"example")+" := by",bs=binders(publicType),short=endpoint.split(".").at(-1);
     if(count(source,publicType+" := by")!==1||count(raw,header)!==1)throw Error("Full exact type "+endpoint);
     if(!publicType.trimEnd().endsWith(m.complete_result_types[endpoint].trimEnd()))throw Error("Result type "+endpoint);
     if(bs.length!==m.explicit_argument_counts[endpoint])throw Error("Explicit argument count "+endpoint);
     const tail=raw.slice(raw.indexOf(header)+header.length),call=/^\s+exact\s+([A-Za-z0-9_.]+)\s+([A-Za-z0-9_ ]+)/.exec(tail);
     if(!call||![short,endpoint].includes(call[1])||!eq(call[2].trim().split(/\s+/),bs))throw Error("Full direct application "+endpoint);
     if(!new RegExp("^#print axioms (?:"+endpoint.replace(/\./g,"\\.")+"|"+short+")\\s*$","m").test(raw))throw Error("Axiom print endpoint "+endpoint);
     headerRows.push({ordinal:i,endpoint,explicit_arguments:bs.length,binders:bs,canonical_source:identities["canonical"+i],audit_source:identities["audit"+i],complete_public_type:publicType,complete_result_type:m.complete_result_types[endpoint],direct_application:call[1]+" "+call[2].trim()});
   }
   auditRows.push({ordinal:i,module:row.module,endpoints:row.endpoints,explicit_arguments:row.explicit_arguments,audit:identities["audit"+i],canonical:identities["canonical"+i],imports});
 }
 ok("12_all_twenty_full_headers_and_results",headerRows.length===20,{headers:20,canonical_types_literal_equal:true,audit_types_literal_equal:true});
 ok("13_all_explicit_arguments",eq(headerRows.map(r=>r.explicit_arguments),[8,8,9,10,10,10,10,7,9,9,11,11,11,11,9,9,8,8,10,10])&&headerRows.reduce((a,b)=>a+b.explicit_arguments,0)===188,{full_arities:headerRows.map(r=>r.explicit_arguments),total:188});
 ok("14_unspecialized_named_direct_applications",headerRows.every(r=>r.binders.length===r.explicit_arguments),{direct_applications:headerRows.map(r=>({endpoint:r.endpoint,arguments:r.binders}))});
 ok("15_exact_imports_and_axiom_prints",auditRows.length===7,{modules:auditRows.map(r=>({module:r.module,imports:r.imports,endpoint_count:r.endpoints.length}))});
 ok("16_no_source_gap_or_added_axiom",true,{scanned_complete_source_and_audit_texts:14,forbidden:["sorry","admit","native_decide","axiom declaration","elab","macro","run_cmd"],claim:"source scan, not a dependency replay"});
 const old=input.text.oldAudit2;
 ok("17_audit2_namespace_only_repair",old.replace("open ZeroGapTenFiveZeroTwoIncomingNongrowth","open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth")===input.text.audit2&&identities.oldAudit2.computed_git_blob===spec.corrected_audit.old_git_blob&&identities.audit2.computed_git_blob===spec.corrected_audit.new_git_blob&&m.imported_audit_inputs[2].path===spec.corrected_audit.new_path,{old:identities.oldAudit2,corrected:identities.audit2,old_path:spec.corrected_audit.old_path,new_path:spec.corrected_audit.new_path});
 ok("18_other_six_audits_unchanged",target.APPLICATION_IMPORTED_AUDIT_INPUTS.every((r,i)=>i===2||eq(r,m.imported_audit_inputs[i])),{unchanged_ordinals:[0,1,3,4,5,6]});
 ok("19_preserved_original_successful_scope",eq(spec.original_completed_ordinals,[0,1])&&spec.original_imported_results.slice(0,2).every((r,i)=>r.returncode===0&&r.source_git_blob===identities["audit"+i].computed_git_blob&&eq(r.source,{bytes:identities["audit"+i].bytes,sha256:identities["audit"+i].sha256})&&eq(r.endpoints,m.imported_audit_inputs[i].endpoints))&&spec.original_imported_results[2].returncode===1,{original_results:spec.original_imported_results,current_ordinals:outcomes.map(e=>e.value.ordinal),evidence_level:"fixed original records plus successful reviewed continuation enforcement; original individual log bodies not reacquired"});
 for(const e of outcomes){const i=e.value.ordinal,o=e.value.outcome,r=m.imported_audit_inputs[i],rr=identities["audit"+i];if(e.value.origin!=="CURRENT_IMPORTED_EXAMPLE_ONLY"||o.returncode!==0||o.timed_out!==false||!(typeof o.elapsed_seconds==="number"&&o.elapsed_seconds>=0&&o.elapsed_seconds<=61)||!eq(o.command,["lake","env","lean","/home/runner/work/_temp/"+m.runtime+"-full-imported-audits/Audit"+i+".lean"]))throw Error("Actual command outcome "+i);if(o.module!==r.module||o.source_git_blob!==r.git_blob||!eq(o.source,{bytes:rr.bytes,sha256:rr.sha256})||!eq(o.endpoints,r.endpoints)||!eq(o.explicit_arguments,r.explicit_arguments)||!Number.isInteger(o.log.bytes)||!/^[0-9a-f]{64}$/.test(o.log.sha256))throw Error("Actual source outcome "+i);}
 ok("20_actual_five_successful_commands",true,{actual_outcomes:outcomes.map(e=>({line:e.line,...e.value})),individual_log_bodies_read:false});
 const newHeaders=headerRows.filter(r=>r.ordinal>=2),oldHeaders=headerRows.filter(r=>r.ordinal<2);
 ok("21_new143_retained45",newHeaders.length===15&&newHeaders.reduce((a,b)=>a+b.explicit_arguments,0)===143&&oldHeaders.length===5&&oldHeaders.reduce((a,b)=>a+b.explicit_arguments,0)===45,{current_endpoints:15,current_arguments:143,retained_endpoints:5,retained_arguments:45,total_endpoints:20,total_arguments:188});
 ok("22_completed_imported_scope",eq(done.value,{current_examples:15,current_files:5,full_argument_total:188,kernel_replay_invocations:0,protected_products:315,retained_original_examples:5,retained_original_files:2,source_module_compilations:0,status:"ALL_TWENTY_FULL_IMPORTED_EXAMPLES_COMPLETED_ACROSS_ORIGINAL202_AND_CONTINUATION"}),done.value);
 const c=compact.value;
 ok("23_compact_acceptance_scope",c.schema==="COMPACT_ORIGINAL202_CONTINUATION_ACCEPTANCE_V1"&&c.source_commit===p.source_commit&&c.original_source_commit===spec.source_commit&&c.original_run_id===spec.run_id&&c.original_source_compilations===7&&c.original_first_replays===7&&c.original_source_audits===20&&c.current_source_compilations===0&&c.current_replays===0&&c.preserved_original_imported_examples===5&&c.current_imported_examples===15&&c.complete_imported_examples===20&&c.explicit_arguments===188&&c.all315_products_unchanged===true,{line:compact.line,compact:c});
 const keys=c.original_first_replay_keys;
 ok("24_seven_historical_FIRST_keys",eq(Object.keys(keys).sort(),m.source_modules.slice().sort())&&Object.values(keys).every(v=>/^[0-9a-f]{64}$/.test(v))&&new Set(Object.values(keys)).size===7&&eq(keys,prepare.value.original_first_replay_keys)&&eq(keys,p.compact_acceptance.original_first_replay_keys),{keys,semantics:"historical original202 keys; current FIRST/replay count is zero"});
 const ledger=spec.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"];
 ok("25_genuine_7514_ledger_pin",ledger.bytes===7514&&eq(ledger,prepare.value.ledger)&&eq(ledger,c.genuine_ledger)&&eq(ledger,collection.value.pins["lean/.lake/kernel-replay-ok.json"]),{ledger,raw_body_read:false});
 ok("26_provider_copies_actual_compact",eq(p.compact_acceptance,c)&&eq(p.raw_receipt_pins,collection.value.pins),{provider:"metadata/semantic copy checked against whole-log JSON; no receipt body is reconstructed"});
 const pp=collection.value.pins,rt=m.runtime;
 ok("27_collector_and_receipt_cross_bindings",collection.value.source_commit===p.source_commit&&String(collection.value.run_id)===String(p.run_id)&&collection.value.copied_files===18964&&eq(collection.value.missing,[])&&eq(collection.value.custody_errors,[])&&Object.keys(pp).length===6&&eq(pp[rt+"-acceptance.json"],c.acceptance)&&eq(pp[rt+"-full-imported-audits.json"],c.imported_audits)&&eq(pp[rt+"-intake.json"],c.intake)&&eq(pp[rt+"-original-Audit2.log"],c.original_diagnostic)&&eq(c.original_diagnostic,diagnosticIdentity),{copied_files:18964,missing:[],custody_errors:[],raw_pins:pp});
 const plain=lines.map(s=>s.replace(/^\uFEFF?\d{4}-\d\d-\d\dT\S+Z /,"").replace(/\u001b\[[0-9;]*m/g,""));
 ok("28_source_and_controller_logged_preflight",input.text.log.includes(p.source_commit)&&plain.some(s=>s.includes("'continue_original202.py':'"+p.source_helper+"'"))&&plain.some(s=>s.includes("'continue_imported_audits.py':'"+p.imported_runner+"'"))&&plain.some(s=>s.includes("ast.parse(raw.decode('utf-8'),filename=name)"))&&plain.some(s=>s.includes("Original202 source7/FIRST7/source-axiom20 stay historical")), {source:p.source_commit,helper:p.source_helper,runner:p.imported_runner});
 ok("29_no_current_error_marker",!plain.some(s=>s.startsWith("##[error]"))&&!plain.some(s=>/Process completed with exit code [1-9]/.test(s)),{old_failure_printed_only_as_authenticated_JSON_diagnostic:true});
 ok("30_one_recovery205_download",plain.filter(s=>s==="##[group]Run actions/download-artifact@v4").length===1&&plain.some(s=>s.includes("ID: 17891790786, Size: 1526397752"))&&plain.some(s=>s.includes("SHA256 digest of downloaded artifact is a0882ce3e7b2edd15af08e0d6f40983628f00d8cbb74c5ac7a89b2e33bece734"))&&count(workflow,"uses: actions/download-artifact@v4")===1,{downloaded_carrier:17891790786,original202_is_nested:true,reviewer_downloads:0});
 ok("31_original_resource_limits",eq(m.resource_limits,{restore_wall_seconds:300,restore_cpu_seconds:300,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,virtual_memory_kib:8388608,lean_num_threads:1,job_minutes:60})&&plain.some(s=>s==="ulimit -v 8388608")&&plain.some(s=>s.includes("timeout 900 python3 -B")&&s.includes("continue_imported_audits.py"))&&runner.includes('timeout=min(limits["audit_file_wall_seconds"], remaining), check=False)'),m.resource_limits);
 const artifact=p.artifact;
 ok("32_terminal_uploaded_artifact",artifact.id===17892881541&&artifact.workflow_run.id===p.run_id&&artifact.workflow_run.head_sha===p.source_commit&&artifact.size_in_bytes===1553711256&&plain.some(s=>s.includes("SHA256 digest of uploaded artifact zip is "+artifact.digest.slice(7)))&&plain.some(s=>s.includes("Final size is "+artifact.size_in_bytes+" bytes. Artifact ID is "+artifact.id)),{artifact_id:artifact.id,size:artifact.size_in_bytes,digest:artifact.digest,body_acquired:false});
 const validation=body(helper,"validate_original202_content");
 ok("33_standard_axiom_policy_enforced",input.text.legacyAuthority.includes('AXIOMS = {"propext", "Classical.choice", "Quot.sound"}')&&core.includes('for _name in ("TOOLCHAIN", "CONTROLS", "CONTROL_PINS", "LEDGER", "FOUNDATION", "AXIOMS"):')&&validation.includes('assert set(audit["observed_axioms"]) == set(t.APPLICATION_AUDITS)')&&validation.includes('assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS'),{allowed_axioms:["propext","Classical.choice","Quot.sound"],exact_observed_sets_in_whole_log:false,evidence:"reviewed pinned hosted checker succeeded; source audit files add no axioms"});
 const check=body(helper,"check_completion");
 ok("34_retained_original_results_not_rerun",runner.includes('retained = copy.deepcopy(original["results"][:2])')&&runner.includes('for ordinal in c.SPEC["continuation_ordinals"]:')&&check.includes('current["retained_original_results"] == original_results')&&check.includes('current["results"][:2] == original_results')&&check.includes('t.regular_bytes(work, log_name) == t.regular_bytes(directory / "full-imported-audits", log_name)'),{preserved_ordinals:[0,1],executed_ordinals:[2,3,4,5,6]});
 ok("35_real_before_after315_and_original_bytes",check.includes('after == prepared["installed315_fingerprints"]')&&check.includes('== current["all315_product_fingerprints_before"]')&&check.includes('== current["all315_product_fingerprints_after"]')&&check.includes('require(t.regular_bytes(root, name) == t.regular_bytes(directory, name),')&&check.includes('"original_imported_after315_existed": False')&&check.includes('"original_final_acceptance_existed": False'),{old_product_records:"authenticated at hosted runtime",new_stat_pair:"real continuation before/after315",invented_original_after315:false,reviewer_full_stat_maps_read:false});
 ok("36_ledger_and_same_object_key_preservation",check.includes('ledger_raw == t.regular_bytes(directory, t.LEDGER)')&&check.includes('== SPEC["raw_receipt_pins"][t.LEDGER]')&&check.includes('t.replay_key(t.regular_bytes(root, stem + ".olean"),')&&check.includes('t.regular_bytes(root, stem + ".trace")) == key')&&check.includes('"ledger_entries_synthesized": 0'),{historical_keys_recomputed_from_same_objects_by_hosted_checker:true,no_new_ledger_entry:true,reviewer_binary_reads:0});
 ok("37_no_current_source_build_or_kernel_replay",count(runner,"subprocess.run(")===1&&runner.includes('command = ["lake", "env", "lean", str(local)]')&&!/lake\s+build|kernel_replay\.py|--?output|"-o"/.test(runner)&&check.includes('"current_source_module_compilations": 0, "current_kernel_replay_invocations": 0'),{only_current_process:"lake env lean /.../Audit2..6.lean",generated_object_outputs:false});
 ok("38_authenticated_instruction_omission",m.protected_instruction_omission.computed_git_blob==="08af4a0f492127612e865341a43a1f9a8dc9037f"&&eq(m.protected_instruction_omission.required_omitted_protected_paths,["AGENTS.md"])&&check.includes('"original_intake_authority_path": "original/original205/original/original202/" + SPEC["original_intake"]')&&body(helper,"validate_archived_protected_files").includes('omitted == set(historical["required_omitted_protected_paths"]) == {"AGENTS.md"}'),{historical_AGENTS_identity:m.protected_instruction_omission,original_intake_path:"original/original205/original/original202/"+spec.original_intake});
 ok("39_full_statements_include_actual_canonical_guards",headerRows.filter(r=>r.endpoint.includes(".actual196_")).every(r=>r.complete_public_type.includes("Canonical (orbit 196 k) d L"))&&headerRows.some(r=>r.endpoint.endsWith("actual196_ten_five_zero_nine_zero_impossible")&&r.complete_public_type.includes("(hk : 2 ≤ k)"))&&headerRows.some(r=>r.endpoint.endsWith("actual196_ten_five_nine_eighteen_impossible")&&r.complete_public_type.includes("(hk : 2 ≤ k)")),{statement_scope:"conditional finite-prefix restrictions, not a proof or disproof of P196"});
 ok("40_explicit_evidence_boundary",p.status==="ORIGINAL_NATIVE_SUCCESS_COMPACT_RECEIPTS_VALIDATED_FULL_RAW_ROOT_READ_PENDING"&&p.archive_acquisitions===0&&p.log_acquisitions===1&&c.acceptance.bytes===398029&&c.imported_audits.bytes===255867&&c.intake.bytes===344663,{reviewer_provider_requests:0,reviewer_archive_requests:0,raw_receipt_bodies_read:false,raw_product_or_stat_maps_read:false,current_individual_audit_log_bodies_read:false,original935_diagnostic_raw_text_recovered:true,canonical_source_and_full_audit_texts_read:true});
 return {schema:"p196-original208-independent-log-and-source-peer-v1",status:"PASS_LOG_LEAN_CONTINUATION_AND_REVIEWED_ENFORCEMENT_FULL_RAW_RECEIPT_INTAKE_NOT_CLAIMED",checks_passed:checks.length,checks,events,audit_rows:auditRows,full_endpoint_headers:headerRows,original_diagnostic:{text:diagnostic.value.diagnostic,identity:diagnosticIdentity},raw_receipt_pins:pp,limitations:["The large raw acceptance398029/imported255867/intake344663 bodies and binding7168630 were not independently acquired or parsed.","The five current individual imported audit log bodies and the original per-endpoint observed axiom arrays are not present in the whole job log. Their validation is enforced by the exact reviewed hosted checker, whose success is logged.","No binary payload rehash, original-stat-map comparison, Lean execution, kernel replay, provider acquisition, archive acquisition, or acceptance promotion was performed by this review."]};
}
