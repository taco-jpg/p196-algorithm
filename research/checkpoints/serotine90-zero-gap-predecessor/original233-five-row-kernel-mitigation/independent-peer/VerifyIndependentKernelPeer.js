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

function verifyFiveRowKernelPeer(input,parts) {
 const checks=[];const ck=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),docs=input.fixture.documents;
 ck("complete source fixture identity",git(input.fixture_text)===input.pins.fixture&&same(JSON.parse(input.fixture_text),input.fixture));
 for(const [name,row]of Object.entries(docs))ck("pinned fixture document "+name,git(row.raw)===row.git_blob&&utf8(row.raw).length===row.bytes);
 ck("selected author packet identity",git(input.index_text)===input.pins.index);
 const index=JSON.parse(input.index_text),manifest=JSON.parse(docs.inverse_manifest.raw),api=JSON.parse(docs.api.raw);
 ck("exact inverse manifest and eight materialized parts",manifest.parts.length===8&&parts.length===8&&manifest.full_git_blob===index.full_inverse.git_blob);
 let byteOffset=0,charOffset=0;
 for(let i=0;i<parts.length;i++){const p=manifest.parts[i],raw=parts[i];ck("exact contiguous inverse part "+i,p.ordinal===i&&p.raw_offset===byteOffset&&p.character_offset===charOffset&&utf8(raw).length===p.bytes&&git(raw)===p.git_blob);byteOffset+=p.bytes;charOffset+=raw.length;}
 const body=parts.join("");
 ck("full raw inverse reassembly identity",byteOffset===11932025&&manifest.bytes===11932025&&git(body)==="c8588e20e5166f38adc5b96f976763ecd13e01c5");
 const inv=JSON.parse(body),before=inv.before,after=inv.after;
 ck("original and selected source identities",git(before)==="a1e3f417cfde612cce04f7634c3698af9a5e6f7c"&&git(after)==="0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b"&&input.readbacks.before===inv.before_git_blob&&input.readbacks.after===inv.after_git_blob);
 ck("exact two permitted replacement classes",inv.stages.length===2&&same(inv.stages.map(x=>[x.before,x.after,x.occurrences]),[["<;> decide","<;> decide +kernel",11824],[":= by decide\n",":= by decide +kernel\n",2]]));
 function positions(s,n){const result=[];let p=0;while((p=s.indexOf(n,p))>=0){result.push(p);p+=n.length;}return result;}
 function at(s,a,b,ps){let p=0;const result=[];for(const x of ps){if(x<p||s.slice(x,x+a.length)!==a)throw Error("Bad positioned replacement");result.push(s.slice(p,x),b);p=x+a.length;}result.push(s.slice(p));return result.join("");}
 let current=before;
 for(const st of inv.stages){const ps=positions(current,st.before);ck("complete before-position set "+st.stage,st.position_unit==="JavaScript UTF-16 code units"&&same(ps,st.positions)&&ps.length===st.occurrences);const next=at(current,st.before,st.after,ps);ck("whole intermediate forward "+st.stage,git(current)===st.before_git_blob&&git(next)===st.after_git_blob);const qs=ps.map((p,i)=>p+i*(st.after.length-st.before.length));ck("whole intermediate inverse "+st.stage,at(next,st.after,st.before,qs)===current);current=next;}
 ck("complete final forward and reverse",current===after&&after.replaceAll("decide +kernel","decide")===before);
 ck("exact11826 tactics and94608-byte delta",positions(after,"decide +kernel").length===11826&&utf8(before).length===5762498&&utf8(after).length===5857106&&after.length-before.length===11826*8);
 const declarations=s=>{const ms=[...s.matchAll(/^(?:(?:private|protected)\s+)?(inductive|structure|def|abbrev|theorem)\s+([A-Za-z0-9_']+)/gm)];return ms.map((m,i)=>({name:m[2],kind:m[1],start:m.index,body:s.slice(m.index,ms[i+1]?.index??s.length)}));};
 const oldDecl=declarations(before),newDecl=declarations(after),nextByName=new Map(newDecl.map(d=>[d.name,d]));
 ck("all6959 written declaration names and kinds preserved",oldDecl.length===6959&&same(oldDecl.map(d=>[d.kind,d.name]),newDecl.map(d=>[d.kind,d.name])));
 const data=oldDecl.filter(d=>d.kind!=="theorem"),theorems=oldDecl.filter(d=>d.kind==="theorem");
 ck("all2971 complete data and checker declarations remain literal",data.length===2971&&data.every(d=>d.body===nextByName.get(d.name).body));
 ck("all3988 theorem headers remain literal",theorems.length===3988&&theorems.every(d=>d.body.slice(0,d.body.indexOf(":="))===nextByName.get(d.name).body.slice(0,nextByName.get(d.name).body.indexOf(":="))));
 ck("changed proofs contain only the selected tactic option",theorems.every(d=>nextByName.get(d.name).body.replaceAll("decide +kernel","decide")===d.body));
 ck("four term-level decide filters remain literal",data.reduce((n,d)=>n+(d.body.match(/\bdecide\b/g)||[]).length,0)===4&&data.every(d=>!nextByName.get(d.name).body.includes("decide +kernel")));
 const options=s=>s.split("\n").filter(l=>l.startsWith("set_option "));
 ck("complete imports/options/namespace prefix unchanged",before.slice(0,oldDecl[0].start)===after.slice(0,newDecl[0].start)&&same(options(before),options(after))&&same(options(after),api.resource_options));
 ck("same source axiom prints and check commands",same(before.match(/^#(?:check|print).*$/gm),after.match(/^#(?:check|print).*$/gm)));
 const ep=api.selected_endpoint,epName=ep.name.split(".").at(-1),oldEndpoint=oldDecl.find(d=>d.name===epName).body,newEndpoint=nextByName.get(epName).body;
 ck("complete selected closed certificate proof remains literal",oldEndpoint===newEndpoint&&newEndpoint.startsWith(ep.full_public_type+" := by"));
 ck("zero public inputs and exact twelve full result clauses",ep.explicit_argument_count===0&&ep.complete_result_conjuncts===12&&ep.full_public_type.split("∧").length===12&&ep.result_type===ep.full_public_type.split(":\n")[1].trim());
 const audit=docs.audit.raw,example=audit.slice(audit.indexOf("example :")+"example :".length,audit.indexOf(" := by")).trim();
 ck("unchanged complete imported example and axiom audit",git(audit)==="95a38870d99ab7111ad6e7916c0df86fbb3ce60c"&&example===ep.result_type&&audit.includes("exact "+epName)&&audit.includes("#print axioms "+ep.name));
 ck("same exact geometry import",same([...after.matchAll(/^import (.+)$/gm)].map(m=>m[1]),Object.keys(api.imports))&&api.imports["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry"]==="ea4012b96675e27403b6cdb61553cc9f2f7bcc42");

 ck("no new axiom,hole,native or metaprogramming command",! /\b(sorry|admit|native_decide|axiom|run_cmd|run_elab|run_meta|addDecl|addAndCompile|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab)\b|#eval/.test(after)&&!after.includes("+native")&&!after.includes("Lean.ofReduceBool"));
 ck("canonical lexical guard unchanged",docs.parser.git_blob==="e5be91155c1263d12742047dee17bfc1a831b411"&&docs.parser.raw.includes("sorry|admit|native_decide")&&docs.parser.raw.includes("elab_rules|elab|#eval")&&!docs.parser.raw.includes("+kernel"));
 ck("official Lean4.19 source readbacks match fixture",input.official_readbacks.length===3&&input.official_readbacks.every(x=>x.fixture_exact===true&&x.git_blob===docs[x.key].git_blob)&&input.official_readbacks.filter(x=>x.key!=="parser").every(x=>x.repository_full_name==="leanprover/lean4"&&x.ref==="v4.19.0"));
 const init=docs.init_tactics.raw,elab=docs.elaborator.raw;
 ck("ordinary decide kernel option with native defaultfalse",init.includes("kernel : Bool := false")&&init.includes("native : Bool := false")&&init.includes("decide +kernel")&&init.includes("the default mode reduces twice"));
 ck("official native and kernel paths are distinct",elab.includes("if cfg.kernel && cfg.native then")&&elab.includes("if cfg.native then\n      elabNativeDecideCore tacticName expectedType\n    else if cfg.kernel then\n      doKernel expectedType\n    else\n      doElab expectedType"));
 const kernel=elab.slice(elab.indexOf("  doKernel (expectedType"),elab.indexOf("  diagnose {α"));
 ck("kernel checks the ordinary decision proof",kernel.includes("mkDecideProof expectedType")&&kernel.includes("mkAuxLemma lemmaLevels expectedType pf")&&kernel.includes("return mkConst lemmaName")&&!kernel.includes("elabNativeDecideCore"));
 ck("source declaration counts do not predict generated auxiliary declarations",input.qualification.written_declaration_counts_only===true&&input.qualification.generated_auxiliary_count===null&&input.qualification.native_axiom_audit_pending===true);
 const log=docs.log.raw,records=[];for(const l of log.split("\n")){const p=l.indexOf("{");if(p<0)continue;try{records.push(JSON.parse(l.slice(p)));}catch{}}
 const steps=records.filter(r=>r.schema==="p196-owned-streamed-stage-v1").map(r=>r.step),failed=steps[1],tail=failed.diagnostic_tail_utf8_replacement_view;
 ck("actual233 rules succeeded before first build failed",steps.length===2&&steps[0].returncode===0&&same(failed.command,["lake","build",api.module])&&failed.status==="FAILED"&&failed.returncode===1);
 ck("saved failure is1087-second Lean134 with no source location",tail.includes("Stack overflow detected. Aborting.\nerror: Lean exited with code 134")&&(Date.parse(failed.finished_utc)-Date.parse(failed.started_utc))/1000===1087&&failed.returncode!==124&&api.historical_failure.source_location_reported===false&&api.historical_failure.elaborator_or_kernel_or_compiler_subphase_reported===false);
 ck("original author tail is7980 characters with distinct27592-byte raw identity",failed.raw_log_identity.bytes===27592&&failed.raw_log_identity.computed_git_blob==="5da43f542e85a1924446f48883cf3dff209c01e5"&&tail.length===7980);
 const raw01=input.raw_stage_log.source;
 ck("later root-recovered full stage log read from exact saved Git blob",input.raw_stage_log.git_blob==="5da43f542e85a1924446f48883cf3dff209c01e5"&&git(raw01)===input.raw_stage_log.git_blob&&utf8(raw01).length===27592&&raw01.split("\n").length===210);
 ck("full stage log confirms target build and same stack failure",raw01.includes("Building "+api.module)&&raw01.includes("Stack overflow detected. Aborting.\nerror: Lean exited with code 134")&&raw01.includes("/leanprover--lean4---v4.19.0/bin/lean"));
 ck("full stage log adds no target theorem or target-line diagnosis",!raw01.includes(epName)&&!new RegExp("ZeroGapNineFifteenFiveRowCertificates\\.lean:[0-9]").test(raw01)&&same(raw01.split("\n").filter(l=>l.startsWith("error:")),["error: Lean exited with code 134","error: build failed"]));
 const host=JSON.parse(docs.host.raw),bound=JSON.parse(docs.manifest.raw);
 ck("host scope remains13 targets20 full373 with five reused sets",host.source_targets.length===13&&host.scope.reused_modules===5&&host.scope.reused_products===35&&host.scope.remaining_builds===8&&host.scope.first_replays===13&&host.scope.full_endpoints===20&&host.scope.explicit_arguments===373&&host.scope.final_products===357);
 ck("memory,time,serial and imported-audit limits unchanged",bound.resource_limits.native_wall_seconds===1800&&bound.resource_limits.native_cpu_seconds===1800&&bound.resource_limits.virtual_memory_kib===8388608&&bound.resource_limits.lean_num_threads===1&&bound.resource_limits.imported_audit_wall_seconds===900&&bound.resource_limits.audit_file_wall_seconds===60);
 ck("frozen author70 result exactly reproduced in this peer",git(input.author_result_text)==="3546e2e8ddd577ef8091d4173667b7192af908c0"&&same(JSON.parse(input.author_result_text),input.author_reproduced)&&input.author_reproduced.passed===70&&input.author_reproduced.failed===0);
 ck("bounded shape evidence remains no-hotspot observation",JSON.parse(docs.shape.raw).status==="SOURCE_STRUCTURE_ONLY_NO_HOTSPOT_IDENTIFIED"&&input.qualification.new_census===false);
 ck("mitigation effect and compilation remain unverified",api.status==="UNCOMPILED_MITIGATION_NOT_NATIVE_ACCEPTANCE"&&input.qualification.compiled===false&&input.qualification.mitigation_effect_established===false&&Object.values(input.actions).every(x=>x===0));
 return {schema:"p196-five-row-kernel-mitigation-independent-peer-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED_EFFECT_UNKNOWN",checks,check_count:checks.length,source:inv.after_git_blob,original:inv.before_git_blob,full_inverse:manifest.full_git_blob,stages:2,tactic_sites:11826,written_declarations:6959,written_theorem_headers:3988,data_checker_declarations:2971,selected_full_arguments:0,selected_result_fields:12,author70_reproduced:true,qualification:input.qualification,actions:input.actions};
}

