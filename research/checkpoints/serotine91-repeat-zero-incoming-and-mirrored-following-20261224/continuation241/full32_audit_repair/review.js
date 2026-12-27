/* Independent DATA-only full32 audit-proof-repair review. No native, provider-original, or ref action. */

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


const AUDIT_EXPECTED_PACKET={bytes:616014,sha256:"c822144d45b4ba039e46abbd866a59e828e39d2c22c6576e36a2eff3eda52d4a",git_blob:"ba92e2e36e894a6b3c7a8a97f8058bfba39ba14b"};
const AUDIT_MODULE="P196.Direct196Nongrowth.OneLowTwoBackSevenElevenFiniteCorridor";
const AUDIT_ENDPOINT=AUDIT_MODULE+".selected_eight_three_seven_eleven_finite_corridor";
const AUDIT_ARGS=["e","u","E","L","start","i","selected","he","hu","hEL","heg","heu","hi0","hi","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hPrevious","hMatched","hEight","hFirst","hStart","hBetween","hSelectedL","hExit","hPrefix"];
const AUDIT_LIMITS={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200};
function rawPin(s){const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}
function same(a,b){return canon(a)===canon(b);}
function stripComments(s){
 let out="",i=0,depth=0,line=false;
 while(i<s.length){if(line){if(s[i]==="\n"){line=false;out+="\n";}else out+=" ";i++;continue;}
 if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}continue;}
 if(s.slice(i,i+2)==="--"){line=true;out+="  ";i+=2;}else if(s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;}else out+=s[i++];}
 if(depth)throw Error("Unclosed Lean comment");return out;
}
function leanTokens(s){return stripComments(s).match(/[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+|[^\s]/g)||[];}
function splitPublicType(s){let depth=0;for(let i=0;i<s.length;i++){let c=s[i];if("({[".includes(c))depth++;else if(")}]".includes(c))depth--;else if(c===":"&&depth===0)return[s.slice(0,i).trimEnd(),s.slice(i+1).trim()];}throw Error("Missing result colon");}
function bindingNames(s){let out=[],i=0;while(i<s.length){if(/\s/.test(s[i])){i++;continue;}if(!"({[".includes(s[i]))throw Error("Invalid binder at "+s.slice(i,i+30));let stack=[s[i]],j=i+1;while(stack.length){if("({[".includes(s[j]))stack.push(s[j]);else if(")}]".includes(s[j])){if({"(":")","{":"}","[":"]"}[stack.pop()]!==s[j])throw Error("Unbalanced binder");}j++;}out.push(...splitPublicType(s.slice(i+1,j-1))[0].trim().split(/\s+/));i=j;}return out;}
function publicDefinitions(source){
 const s=stripComments(source),ds=[...s.matchAll(/^(?:(private|protected)\s+)?(def|abbrev|theorem|lemma|namespace|end)\b[^\n]*/gm)],out={},ns=[];
 for(let i=0;i<ds.length;i++){let m=ds[i];if(m[2]==="namespace"){ns.push(m[0].split(/\s+/)[1]);continue;}if(m[2]==="end"){if(ns.length)ns.pop();continue;}if(m[1]||!["def","abbrev"].includes(m[2]))continue;
 let body=s.slice(m.index,i+1<ds.length?ds[i+1].index:s.length).trim(),dm=body.match(/^(?:def|abbrev)\s+(\w+)\b/),rest=body.slice(dm[0].length),at=rest.indexOf(":=");if(at<0)throw Error("No definition body");
 let [params,result]=splitPublicType(rest.slice(0,at));out[dm[1]]={qualified:[...ns,dm[1]].join("."),parameters:bindingNames(params),result,body:rest.slice(at+2).trim(),source_body:body};}
 return out;
}
function atom(s,i){while(/\s/.test(s[i]))i++;let start=i;if(s[i]==="("){let depth=1;i++;while(depth){if(s[i]==="(")depth++;else if(s[i]===")")depth--;i++;}}else{let m=s.slice(i).match(/^[A-Za-z_][A-Za-z_0-9']*|^\d+/);if(!m)throw Error("Invalid application argument "+s.slice(i,i+35));i+=m[0].length;}return[s.slice(start,i),i];}
function expandPublicProps(text,definitions){
 const props=Object.fromEntries(Object.entries(definitions).filter(([n,d])=>d.result==="Prop")),names=Object.keys(props).sort((a,b)=>b.length-a.length||a.localeCompare(b)),pattern=new RegExp("\\b(?:"+names.join("|")+")\\b"),used=[];let steps=0;
 for(;;){let m=text.match(pattern);if(!m)return{text,used,steps};let d=props[m[0]],args=[],end=m.index+m[0].length;
 for(let i=0;i<d.parameters.length;i++){let a=atom(text,end);args.push(a[0]);end=a[1];}
 let substitution=Object.fromEntries(d.parameters.map((p,i)=>[p,args[i]])),body=d.body.replace(/\b[A-Za-z_][A-Za-z_0-9']*\b/g,n=>Object.hasOwn(substitution,n)?"("+substitution[n]+")":n);
 text=text.slice(0,m.index)+"("+body+")"+text.slice(end);if(!used.includes(m[0]))used.push(m[0]);if(++steps>2000)throw Error("Nonterminating expansion");}
}
function reviewAuditRepair(I,programText){
 const checks=[],negative=[];const ck=(id,ok,detail)=>{if(!ok)throw Error("Review failed: "+id);checks.push({id,passed:true,...(detail===undefined?{}:{detail})});};
 const P=JSON.parse(I.packet.content),F=P.files,B=I.baseline.files;
 const f=n=>F[n].content, b=n=>B[n].content, jo=JSON.parse;
 const a=jo(f("ACTIVATION.json")),old=jo(b("finite/original_activation")),original=jo(b("finite/original_result")),reuse=jo(b("finite/original_dependency_reuse")),ep=jo(b("finite/endpoints"));
 const repair=jo(f("REPAIR.json")),closure=jo(f("DEFINITION_CLOSURE.json")),delta=jo(f("DRIVER_DELTA.json")),prior=jo(I.prior_result.content),priorAudit=jo(I.prior_audit_receipt.content);
 const source=b("finite/source"),oldAudit=f("ORIGINAL_IMPORTED_AUDIT.lean.txt"),newAudit=f("ImportedAudit.lean.txt"),driver=f("run_bound_audit_proof_repair.py"),baseline=f("ORIGINAL_AUDIT_CONTINUATION_DRIVER.py");
 const actualPin=x=>{let q=rawPin(x.content);return same(q,{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});};
 ck("packet.identity",actualPin(I.packet)&&same(rawPin(I.packet.content),AUDIT_EXPECTED_PACKET));
 ck("packet.eleven_files",Object.keys(F).length===11);
 for(const[n,e]of Object.entries(F))ck("packet.file:"+n,actualPin(e));
 for(const[n,e]of Object.entries(B))ck("baseline.input:"+n,actualPin(e));
 for(const[n,e]of Object.entries(I.sources))ck("source.input:"+n,actualPin(e));
 for(const n of["prior_result","prior_audit_receipt","prior_audit_log"])ck("prior.raw_pin:"+n,actualPin(I[n]));
 ck("baseline.report_pin",actualPin(I.baseline.report)&&I.baseline.report.git_blob==="e9814512db04197dcf413ee4906e09be12493abc");
 ck("baseline.program_pin",actualPin(I.baseline.program)&&I.baseline.program.git_blob==="06d08a07bab90b22342cb257d95405057e53403f");
 ck("baseline.decoded_inputs_bound",I.baseline.raw_inputs_custody.raw_bytes===3996652&&I.baseline.raw_inputs_custody.raw_sha256==="ff6646a68179a87a0b8dac9e6f9432e8f00b2949b7d7c3cc8909084755859ea9");
 ck("activation.schema",a.schema==="p196-same-object-audit-proof-repair-activation-v1");
 ck("activation.module",a.module===old.module&&a.module===original.module&&a.module===prior.module&&a.module===AUDIT_MODULE);
 ck("activation.scope",same(a.scope,{new_native:1,new_compilations:0,new_replays:0,old_native:0,unchanged_complete_statement:true,audit_proof_only_repair:true}));
 ck("activation.cpu",a.cpu===1);ck("activation.driver_hash",a.driver_sha256===rawPin(driver).sha256);
 const boundPairs=[["original_result",b("finite/original_result")],["original_activation",b("finite/original_activation")],["source",source],["audit",newAudit],["endpoints",b("finite/endpoints")],["original_dependency_reuse",b("finite/original_dependency_reuse")],["runtime_control",b("shared/runtime_control")],["original_audit",oldAudit],["repair",f("REPAIR.json")],["prior_failed_continuation",I.prior_result.content]];
 for(const[n,s]of boundPairs){const d=a[n];ck("activation.bound:"+n,same(rawPin(s),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}));}
 ck("activation.output_separate",a.output!==old.output&&a.output!==a.prior_failed_continuation.local_path.replace(/\/RESULT.json$/,""));
 ck("baseline.current_literal",baseline===b("current/run_bound_audit_continuation.py")&&same(rawPin(baseline),delta.original)&&delta.original.git_blob==="e485f30b18753f86ca69e9abc59b28dad54f7ac5");
 const oldReview=jo(I.baseline.report.content);ck("baseline.independent_review",oldReview.status==="PASS"&&oldReview.check_count===357&&oldReview.data_rejection_count===12&&same(oldReview.current["current/run_bound_audit_continuation.py"],rawPin(baseline)));
 ck("driver.current_pin",same(rawPin(driver),delta.new));ck("driver.ten_edits",delta.edits.length===10);
 let forward=baseline;delta.edits.forEach((e,i)=>{ck("driver.unique_forward:"+i,forward.split(e.old).length===2);forward=forward.replace(e.old,e.new);});ck("driver.forward_exact",forward===driver);
 let inverse=driver;[...delta.edits].reverse().forEach((e,i)=>{ck("driver.unique_inverse:"+i,inverse.split(e.new).length===2);inverse=inverse.replace(e.new,e.old);});ck("driver.inverse_exact",inverse===baseline&&delta.whole_inverse_exact);
 ck("driver.scope_preserved",!delta.runtime_limits_changed&&!delta.old_compilation&&!delta.old_replay&&delta.native===0);
 const oldSplit=oldAudit.lastIndexOf(" := by\n"),newSplit=newAudit.lastIndexOf(" := by\n"),oh=oldAudit.slice(0,oldSplit),nh=newAudit.slice(0,newSplit),ot=oldAudit.slice(oldSplit+7),nt=newAudit.slice(newSplit+7);
 const oi=ot.indexOf("\n#print axioms "),ni=nt.indexOf("\n#print axioms "),op=ot.slice(0,oi),np=nt.slice(0,ni),oa=ot.slice(oi+15),na=nt.slice(ni+15);
 ck("repair.scope",repair.module===AUDIT_MODULE&&repair.endpoint===AUDIT_ENDPOINT.split(".").at(-1)&&repair.full_endpoint_count===1&&repair.argument_count===32);
 ck("repair.no_source_changes",repair.statement_changes===0&&repair.source_changes===0&&repair.object_changes===0&&repair.new_native===0);
 ck("audit.whole_statement",oh===nh&&same(rawPin(oh),repair.unchanged_complete_statement));
 ck("audit.axiom_suffix",oa===na&&same(rawPin(oa),repair.unchanged_axioms_suffix));
 ck("audit.full_pins",same(rawPin(oldAudit),repair.original_audit)&&same(rawPin(newAudit),repair.repaired_audit));
 ck("audit.proof_inverse",op===repair.original_proof&&np===repair.repaired_proof&&newAudit.replace(np,op)===oldAudit);
 const call=AUDIT_ENDPOINT+" "+AUDIT_ARGS.join(" ");
 ck("audit.original_call",op==="  exact "+call+"\n");
 ck("audit.new_call",np==="  simpa only [\n    "+repair.definition_names.join(",\n    ")+"] using\n    ("+call+")\n");
 ck("audit.no_holes",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(stripComments(newAudit)));
 ck("audit.single_query",same([...newAudit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[AUDIT_ENDPOINT]));
 ck("audit.single_example",[...newAudit.matchAll(/^example\b/gm)].length===1);
 ck("audit.options",same(newAudit.match(/^set_option.*$/gm),oldAudit.match(/^set_option.*$/gm))&&same(newAudit.match(/^set_option.*$/gm),["set_option autoImplicit false"]));
 ck("audit.target_import",same([...newAudit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[AUDIT_MODULE]));
 ck("metadata.original_pins",same(ep.source,rawPin(source))&&same(ep.audit,rawPin(oldAudit)));
 ck("metadata.repaired_audit_separate",ep.audit.sha256!==rawPin(newAudit).sha256&&a.audit.sha256===rawPin(newAudit).sha256);
 ck("metadata.full1",ep.full_endpoint_count===1&&ep.endpoints.length===1);
 const endpoint=ep.endpoints[0],match=new RegExp("^theorem "+endpoint.name+"\\b","m").exec(source),stype=source.slice(match.index+match[0].length,source.indexOf(":= by",match.index+match[0].length)).trimEnd(),[params,result]=splitPublicType(stype);
 ck("public.actual_source_type",stype===endpoint.source_type);ck("public.32_arguments",same(bindingNames(params),AUDIT_ARGS)&&same(endpoint.argument_names,AUDIT_ARGS)&&endpoint.argument_count===32);
 ck("public.unchanged_domain",oh.split("example")[1].trimStart().startsWith(params.trimStart()));
 ck("public.axiom_name",oa===AUDIT_ENDPOINT+"\n");
 ck("public.old_example_present",oldAudit.includes(endpoint.complete_audit_example));


 const work=old.output+"/work",sources={},graph={};
 for(const[rel,entry]of Object.entries(I.sources))sources[rel.slice(0,-5).replaceAll("/",".")]=entry.content;
 ck("closure.module_count",Object.keys(sources).length===30);
 ck("closure.old_scope",same(old.scope,{new_modules:1,full_endpoints:1,max_native:3,old_modules:29,old_native:0,closure:30})&&reuse.old_native===0&&Object.keys(reuse.files).length===59);
 for(const[rel,entry]of Object.entries(reuse.files)){
  ck("reuse.destination:"+rel,entry.destination===work+"/"+rel);
  const originalDesc=old.dependencies.find(d=>d.path===rel);ck("reuse.original_pin:"+rel,!!originalDesc&&entry.sha256===originalDesc.sha256&&entry.bytes===originalDesc.bytes&&entry.source===originalDesc.original_local_path);
  if(rel.endsWith(".lean"))ck("reuse.actual_source:"+rel,rawPin(I.sources[rel].content).sha256===entry.sha256&&rawPin(I.sources[rel].content).bytes===entry.bytes&&rawPin(I.sources[rel].content).git_blob===originalDesc.git_blob);
 }
 for(const[m,s]of Object.entries(sources)){graph[m]=[...stripComments(s).matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));ck("imports.resolved:"+m,graph[m].every(x=>x in sources||x==="Std"));}
 let visited=new Set(),todo=[AUDIT_MODULE];while(todo.length){let m=todo.pop();if(visited.has(m)||m==="Std")continue;visited.add(m);todo.push(...graph[m]);}
 ck("imports.exact_reachable_closure",same([...visited].sort(),Object.keys(sources).sort()));
 ck("imports.metadata",same(graph[AUDIT_MODULE],ep.imports));
 let publics={},locations={};for(const[m,s]of Object.entries(sources)){if(m==="P196.Foundations.LychrelDigitSums")continue;for(const[n,d]of Object.entries(publicDefinitions(s))){(publics[n]??=[]).push(d);locations[d.qualified]=m;}}
 const supplied=Object.fromEntries(closure.definitions.map(d=>[d.name,d]));ck("definitions.sixty",Object.keys(supplied).length===60&&closure.definitions.length===60&&new Set(repair.definition_names).size===60&&Object.keys(closure.ambiguous_reachable).length===0);
 let parsed={};closure.definitions.forEach((d,i)=>{const candidates=(publics[d.name]||[]).filter(x=>x.qualified===d.qualified);ck("definition.unique:"+d.name,candidates.length===1&&publics[d.name].length===1);
 const actual=candidates[0],rec=repair.definition_sources[i],provider=sources[locations[d.qualified]],providerPath=work+"/"+locations[d.qualified].replaceAll(".","/")+".lean";parsed[d.name]=actual;
 ck("definition.closure_provider:"+d.name,visited.has(locations[d.qualified])&&(rec.source_local_path===providerPath||rec.source_local_path==providerPath.replace("/workspace/scratch/ab208c869d0b/","")));
 ck("definition.literal:"+d.name,provider.includes(d.body)&&same(leanTokens(d.body),leanTokens(actual.source_body)));
 ck("definition.pins:"+d.name,same(rawPin(provider),rec.source)&&same(rawPin(d.body),rec.body));
 ck("definition.qualified:"+d.name,rec.qualified===repair.definition_names[i]&&rec.qualified===actual.qualified);
 });
 let reached=new Set();todo=[closure.root];while(todo.length){let n=todo.pop();if(reached.has(n))continue;ck("definition.reachable:"+n,n in parsed);reached.add(n);todo.push(...(parsed[n].body.match(/\b[A-Za-z_][A-Za-z_0-9]*\b/g)||[]).filter(x=>x in publics&&!reached.has(x)));}
 ck("definitions.exact_closure",closure.root==="SevenElevenFiniteSelectedProgress"&&same([...reached].sort(),Object.keys(parsed).sort()));
 const expandedResult=expandPublicProps(result,parsed),expandedParams=expandPublicProps(params,parsed),expanded=expandedParams.text+" :\n    "+expandedResult.text;
 ck("public.expansion_token_exact",same(leanTokens(expanded),leanTokens(endpoint.expanded_type)));
 ck("public.expansion_byte_exact",expanded===endpoint.expanded_type);
 ck("public.expanded_definition_inventory",same(expandedResult.used,endpoint.unfolded_definitions)&&expandedResult.used.length===59&&expandedParams.used.length===0);
 ck("public.expanded_example_exact",oldAudit.includes("example"+expanded+" := by\n"+op));
 ck("public.row_alias",same(parsed.MirroredThirdRow.parameters,["u","L"])&&same(leanTokens(parsed.MirroredThirdRow.body),leanTokens("nextColumns (nextColumns (nextColumns u L) L) L")));
 ck("public.no_extra_commands",!/^(?:macro|syntax|elab|instance|axiom)\b/m.test(stripComments(newAudit)));
 const objectPin={bytes:a.object.bytes,sha256:a.object.sha256,git_blob:a.object.git_blob};
 ck("original.failed_no_admission",original.status==="FAILED"&&original.acceptance_credit===0&&original.old_native===0&&original.native_processes===3);
 ck("original.activation",original.activation_blob===rawPin(b("finite/original_activation")).git_blob);
 ck("original.source",original.source_sha256===old.source.sha256&&old.source.sha256===rawPin(source).sha256);
 ck("original.audit",original.audit_sha256===old.audit.sha256&&old.audit.sha256===rawPin(oldAudit).sha256&&oldAudit===b("finite/audit"));
 ck("original.endpoint",same(old.endpoint_names,[AUDIT_ENDPOINT]));
 ck("original.stages",same(original.stages.map(s=>s.stage),["compile","replay","audit"]));
 const originalDir=a.original_result.local_path.replace(/\/RESULT.json$/,""),priorDir=a.prior_failed_continuation.local_path.replace(/\/RESULT.json$/,"");
 const commands=[[old.compiler,"-DwarningAsError=true","-j1","-o",a.object.local_path,a.source.local_path],[old.checker,AUDIT_MODULE],[old.compiler,"-DwarningAsError=true","-j1",originalDir+"/ImportedAudit.lean"]];
 original.stages.forEach((s,i)=>{const log=b("finite/evidence/"+s.stage+".log"),receipt=jo(b("finite/evidence/"+s.stage+".json"));
 ck("original.receipt:"+s.stage,same(receipt,s));ck("original.log:"+s.stage,rawPin(log).sha256===s.log_sha256&&log==="");
 ck("original.command:"+s.stage,same(s.command,commands[i]));
 ck("original.limits:"+s.stage,same(s.limits,AUDIT_LIMITS)&&s.LEAN_NUM_THREADS==="1"&&s.LEAN_PATH===work&&s.cwd===work);
 ck("original.object:"+s.stage,s.object_sha256===objectPin.sha256&&s.object_bytes===objectPin.bytes&&(i===0||s.input_object_sha256===objectPin.sha256));
 ck("original.inputs:"+s.stage,s.source_sha256===rawPin(source).sha256&&s.audit_source_sha256===rawPin(oldAudit).sha256&&s.dependency_reuse_sha256===rawPin(b("finite/original_dependency_reuse")).sha256);
 ck("original.status:"+s.stage,same([s.status,s.exit_code],[["PASS",0],["PASS",0],["TIMEOUT",124]][i]));
 });
 ck("original.timeout_duration",original.stages[2].seconds>=1200&&original.stages[2].seconds<1202);
 ck("prior.failed_scope",prior.status==="FAILED"&&prior.acceptance_credit===0&&prior.new_native_processes===1&&prior.new_compilations===0&&prior.new_replays===0&&prior.old_native===0);
 ck("prior.activation",prior.continuation_activation_blob===rawPin(b("current/SEVEN_ELEVEN_FINITE_AUDIT_CONTINUATION_2.json")).git_blob);
 ck("prior.driver",jo(b("current/SEVEN_ELEVEN_FINITE_AUDIT_CONTINUATION_2.json")).driver_sha256===rawPin(baseline).sha256);
 ck("prior.original_stages_retained",same(prior.stages.slice(0,2),original.stages.slice(0,2))&&same(prior.prior_failed_audit,original.stages[2]));
 ck("prior.same_source_object",prior.source_sha256===rawPin(source).sha256&&prior.object_sha256===objectPin.sha256&&prior.audit_sha256===rawPin(oldAudit).sha256);
 ck("prior.raw_receipt",same(priorAudit,prior.stages.at(-1))&&I.prior_audit_receipt.git_blob==="43e2de90e7eb32103e8c6c7fbc820c1acf156f75");
 ck("prior.kill",priorAudit.status==="FAIL"&&priorAudit.exit_code===-9&&priorAudit.seconds===1088.4752718460004);
 ck("prior.empty_log",I.prior_audit_log.content===""&&priorAudit.log_sha256===rawPin("").sha256);
 ck("prior.command",same(priorAudit.command,[old.compiler,"-DwarningAsError=true","-j1",priorDir+"/ImportedAudit.lean"]));
 ck("prior.limits",same(priorAudit.limits,AUDIT_LIMITS)&&priorAudit.LEAN_NUM_THREADS==="1"&&priorAudit.LEAN_PATH===work&&priorAudit.cwd===work);
 ck("prior.same_object_stage",priorAudit.input_object_sha256===objectPin.sha256&&priorAudit.object_sha256===objectPin.sha256);
 ck("prior.dependency_pin",priorAudit.dependency_reuse_sha256===rawPin(b("finite/original_dependency_reuse")).sha256);


 const helper=b("shared/stage_helper"),sections={};const defs=[...helper.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];defs.forEach((m,i)=>sections[m[1]]=helper.slice(m.index,i+1<defs.length?defs[i+1].index:helper.indexOf("\nif __name__",m.index)));
 ck("helper.pin",rawPin(helper).sha256===old.stage_helper_sha256&&old.stage_helper_sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6");
 ck("helper.import_guard",helper.trimEnd().endsWith("if __name__ == '__main__':\n    sys.exit(main())"));
 ck("helper.constants",helper.includes("NATIVE_PROCESSES = 0")&&helper.includes("MEMORY = 8 * 1024**3")&&helper.includes("SECONDS = 1200"));
 const helperSpans={memory:"resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))",cpu:"resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))",timeout:"process.wait(timeout=SECONDS)",kill_group:"os.killpg(process.pid, signal.SIGKILL); process.wait()",process_counter:"NATIVE_PROCESSES += 1",same_object:"record.get('input_object_sha256') == record.get('object_sha256')",strict_receipt:"require(record['status'] == 'PASS'",receipt:"save(args.output / 'evidence' / (stage + '.json'), record)",preexec:"preexec_fn=limits, start_new_session=True"};
 for(const[n,s]of Object.entries(helperSpans))ck("helper.guard:"+n,(["memory","cpu"].includes(n)?sections.limits:sections.run_stage).includes(s));
 ck("helper.snapshots_twice",sections.run_stage.split("check_snapshots(snapshots)").length===3);
 ck("helper.exclusive_install",sections.install.includes("path.open('xb')")&&sections.install.includes("path.read_bytes() == data"));
 ck("helper.standard_axioms",sections.parse_axioms.includes("set(axioms) - ALLOWED")&&sections.parse_axioms.includes("len(found) == len(expected) == len(parsed)")&&sections.parse_axioms.includes("require(not AXIOMS.sub('', text).strip()"));
 ck("driver.one_audit_call",[...driver.matchAll(/\bh\.run_stage\(/g)].length===1&&driver.includes("h.run_stage('audit',[str(args.compiler),'-DwarningAsError=true','-j1',str(audit)],work,args,env,source,obj,audit,snapshots)"));
 ck("driver.no_other_process_api",!/\b(?:subprocess|Popen|os\.system|execv|execve|check_output)\b/.test(driver));
 ck("driver.no_compile_replay",!driver.includes("run_stage('compile'")&&!driver.includes("run_stage('replay'")&&!driver.includes("'-o'"));
 const guards={
 exact_scope:"assert a['scope']==dict(new_native=1,new_compilations=0,new_replays=0,old_native=0,unchanged_complete_statement=True,audit_proof_only_repair=True)",
 fresh_output:"assert not out.exists()",activation_hash:"assert hashlib.sha256(ab).hexdigest()==v.activation_sha256",
 self_hash:"digest(__file__)==a['driver_sha256']",source_object:"source==work/(a['module'].replace('.','/')+'.lean') and obj==source.with_suffix('.olean')",
 successful_prefix:"all(x['status']=='PASS' and x['exit_code']==0 for x in ss[:2])",timeout:"ss[2]['status']=='TIMEOUT' and ss[2]['exit_code']==124",
 provider_bytes:"digest(q)==d['source']['sha256'] and len(b)==d['source']['bytes'] and blob(b)==d['source']['git_blob']",
 sixty:"len(repair['definition_names'])==60",inverse:"new_text.replace(new_proof,old_proof,1)==old_text",statement:"old_head==new_head and old_suffix==new_suffix",
 prior_kill:"prior_continuation['stages'][-1]['exit_code']==-9",prior_log:"digest(prior_audit_log)==prior_continuation['stages'][-1]['log_sha256']",
 old_native:"assert reuse['old_native']==0",old_bytes:"q.stat().st_size==f['bytes'] and digest(q)==f['sha256']",
 cpu:"os.sched_setaffinity(0,{cpu});assert os.sched_getaffinity(0)=={cpu}",cpu_available:"assert cpu in os.sched_getaffinity(0)",
 lean_path:"LEAN_PATH=str(work),LEAN_NUM_THREADS='1'",runtime:"h.validate_runtime(args,control)",snapshots:"h.check_snapshots(snapshots)",
 one_process:"assert h.NATIVE_PROCESSES==1",standard_axioms:"all(set(x)<=set(['propext','Classical.choice','Quot.sound']) for x in axioms.values())",
 no_credit:"acceptance_credit=0",failed_history:"prior_failed_audit=ss[2],prior_failed_continuation=a['prior_failed_continuation'],audit_repair=a['repair']",
 earlier_prefix:"stages=ss[:2]+[audit_record]",pending:"PASS_COMPOSED_ORIGINAL_AUDIT_PROOF_REPAIR_PENDING_INDEPENDENT_ADMISSION",
 full1:"repair['full_endpoint_count']==old['scope']['full_endpoints']==1 and repair['argument_count']==32",
 helper_limits:"h.LIMITS==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200)",
 explicit_execute:"p.add_argument('--execute-local',action='store_true',required=True)"
 };
 for(const[n,s]of Object.entries(guards))ck("driver.guard:"+n,driver.includes(s));
 ck("driver.runtime_twice",driver.split("h.validate_runtime(args,control)").length===3);
 ck("driver.providers_snapshotted",repair.definition_sources.every(d=>{let p=d.source_local_path.startsWith("/")?d.source_local_path:"/workspace/scratch/ab208c869d0b/"+d.source_local_path;return p===a.source.local_path||Object.values(reuse.files).some(f=>f.destination===p);}));
 ck("driver.fixed_authorities",driver.includes("fixed=[source,obj,original_audit,repaired_audit,repair_path,prior_continuation_path,prior_audit_json,prior_audit_log,metadata,reuse_path,old_result_path,old_activation,activation"));
 ck("driver.original_snapshots",driver.includes("snapshots[str(q)]=digest(q)")&&driver.includes("record['dependency_reuse_sha256']==digest(reuse_path)"));
 ck("driver.no_network_or_ref",!/\b(?:requests|urllib|curl|gh|git|create_ref|update_ref|download_artifact)\b/.test(driver));
 const cutoff=driver.indexOf("out=pathlib.Path(a['output'])"),prefix=driver.slice(0,cutoff),observed=I.read_only_prefix_observation;
 ck("preflight.literal_hash",rawPin(prefix).bytes===5602&&rawPin(prefix).sha256===observed.prefix_sha256&&observed.prefix_bytes===5602);
 ck("preflight.no_stage_output",observed.native===0&&observed.output_exists===false&&!["h.run_stage(",".mkdir(",".install(",".Popen(","sched_setaffinity"].some(x=>prefix.includes(x)));
 ck("preflight.before_output_creation",driver.slice(cutoff).startsWith("out=pathlib.Path(a['output']);assert not out.exists();(out/'evidence').mkdir(parents=True)"));
 const control=jo(b("shared/runtime_control")),runtime=jo(b("shared/runtime_receipt")),manifest=jo(b("shared/runtime_manifest")),rp=control.runtime;
 ck("runtime.receipt",rawPin(b("shared/runtime_receipt")).sha256===rp.export_receipt_sha256);
 ck("runtime.manifest",rawPin(b("shared/runtime_manifest")).sha256===rp.manifest_sha256&&rp.manifest_sha256===runtime.manifest_sha256);
 ck("runtime.identity",runtime.status==="PASS_TOOL_EXPORT"&&runtime.toolchain===manifest.toolchain&&manifest.toolchain===control.toolchain&&runtime.checker_commit===manifest.checker_commit&&manifest.checker_commit===control.checker_commit);
 for(const n of["lean_sha256","checker_sha256"])ck("runtime.recorded_binary:"+n,runtime[n]===manifest[n]&&manifest[n]===rp[n]);
 ck("runtime.future_actual_checks",sections.validate_runtime.includes("exact(args.runtime_receipt, pin['export_receipt_sha256'])")&&sections.validate_runtime.includes("digest(executable) == receipt[key] == manifest[key] == pin[key]"));
 ck("outage.honest_execution_status",I.outage.local_collector_executed===false&&I.outage.local_checker_completed===false&&I.outage.local_checker_executed===false&&I.actions.native===0&&I.actions.provider_original_acquisitions===0&&I.actions.ref_actions===0);
 // Negative DATA mutations challenge this independent contract, not the native driver.
 const baseCase={activation:a,driver,audit:newAudit,old_audit:oldAudit,source,object:objectPin,runtime:rp,providers:repair.definition_sources.map(d=>({name:d.qualified,source:d.source,body:d.body})),original,prior,reuse,output_exists:false,endpoint_names:[AUDIT_ENDPOINT]};
 const clone=x=>JSON.parse(JSON.stringify(x));
 function validate(c){
  if(!same(c.activation.scope,a.scope)||c.activation.cpu!==1||c.activation.module!==AUDIT_MODULE)throw Error("scope");
  if(c.activation.driver_sha256!==rawPin(c.driver).sha256||!same(rawPin(c.driver),delta.new))throw Error("driver");
  if(c.audit!==newAudit||c.old_audit!==oldAudit||c.source!==source||c.activation.audit.sha256!==rawPin(c.audit).sha256)throw Error("source/audit");
  if(!same(c.object,objectPin)||!same(c.runtime,rp)||!same(c.providers,baseCase.providers))throw Error("providers");
  if(!same(c.original,original)||!same(c.prior,prior)||!same(c.reuse,reuse))throw Error("history");
  if(c.output_exists||!same(c.endpoint_names,[AUDIT_ENDPOINT]))throw Error("output/scope");
 }
 validate(baseCase);
 function reject(name,mutation){const c=clone(baseCase);mutation(c);let failed=false;try{validate(c);}catch(e){failed=true;}ck("rejection:"+name,failed);negative.push({id:name,rejected:true});}
 reject("add_compile",c=>c.activation.scope.new_compilations=1);reject("add_replay",c=>c.activation.scope.new_replays=1);
 reject("two_audits",c=>c.activation.scope.new_native=2);reject("old_native",c=>c.activation.scope.old_native=1);
 reject("different_cpu",c=>c.activation.cpu=0);reject("wrong_module",c=>c.activation.module+="Other");
 reject("source_changed",c=>c.source+="\n");reject("object_changed",c=>c.object.sha256="0".repeat(64));
 reject("runtime_changed",c=>c.runtime.lean_sha256="0".repeat(64));reject("output_reused",c=>c.output_exists=true);
 reject("statement_changed",c=>c.audit=c.audit.replace("(hFirst : u 0=1)","(hFirst : u 0=2)"));
 reject("axiom_query_changed",c=>c.audit=c.audit.replace("#print axioms "+AUDIT_ENDPOINT,"#print axioms Wrong.endpoint"));
 reject("definition_omitted",c=>c.audit=c.audit.replace(repair.definition_names[0]+",\n    ",""));
 reject("call_changed",c=>c.audit=c.audit.replace("("+call+")","("+call.replace("hFirst","hSecond")+")"));
 reject("old_audit_changed",c=>c.old_audit+="\n");reject("provider_pin_changed",c=>c.providers[0].source.sha256="0".repeat(64));
 reject("provider_omitted",c=>c.providers.shift());reject("native_count_changed",c=>c.driver=c.driver.replace("NATIVE_PROCESSES==1","NATIVE_PROCESSES==2"));
 reject("unrelated_original",c=>c.original.activation_blob="0".repeat(40));reject("timeout_erased",c=>c.original.stages[2].status="PASS");
 reject("kill_erased",c=>c.prior.stages.at(-1).exit_code=0);reject("dependency_object_changed",c=>c.reuse.files[Object.keys(c.reuse.files).find(k=>k.endsWith(".olean"))].sha256="0".repeat(64));
 reject("endpoint_added",c=>c.endpoint_names.push(AUDIT_ENDPOINT));reject("audit_hash_not_rebound",c=>c.activation.audit.sha256=rawPin(oldAudit).sha256);


 const findings=[
 "The exact frozen ba92 packet is reviewed. No authoritative source, audit, driver or activation bytes were changed.",
 "The complete 32-argument expanded statement and axiom suffix are byte-identical to the original audit. The proof alone changes from exact to simpa only using the same fully applied endpoint.",
 "All 60 named public definitions are independently located in 16 exact provider sources from the unchanged 30-module import closure. Their full source and literal body pins match.",
 "An independent parser reconstructs the historical complete expanded type using 59 actual public Prop definitions. The sixtieth name, MirroredThirdRow, is separately bound to its literal row-alias body and is unfolded on both sides.",
 "Original ENDPOINTS deliberately retains the historical audit hash. REPAIR and ACTIVATION bind the new audit separately, so historical evidence is not rewritten.",
 "Original compile and official same-object replay passed. The first full audit timed out after 1200.1718905340003 seconds; the later unchanged audit failed with -9 after 1088.4752718460004 seconds. Both logs are empty and neither cause nor location is inferred.",
 "All ten driver edits reverse exactly to independently reviewed e485. The native helper, runtime identity and limits are unchanged.",
 "Exactly one future audit invocation is present, using the original work/import directory and retained object. There is no compile/replay invocation, output-object flag or theorem-admission operation.",
 "The helper retains 8 GiB address-space, 1200 CPU and wall seconds, warning-as-error, -j1, one CPU affinity, LEAN_NUM_THREADS=1, process-group timeout handling and same-object snapshots.",
 "All 59 original dependency records are bound: 29 sources, 29 objects and the Foundation trace. The complete source import graph is closed except Std from the pinned runtime.",
 "The proposed driver will hash every actual copied dependency and compiler/checker before and after the audit. This cloud checker does not fetch or execute those binary bodies.",
 "Before host loss the exact 5602-byte read-only driver prefix executed successfully, binding the actual target object and 60 provider sources; native count remained zero and no proposed output directory was created. That observation is preserved separately from this cloud execution.",
 "The host disconnected while the Python reviewer was incomplete. The local collector and complete Python checker did not execute. This standalone JavaScript checker is the authoritative executed DATA review, using complete immutable text recovered from existing Git custody.",
 "Twenty-four negative DATA mutations are rejected by the independent review contract. They do not execute or emulate a native Lean stage.",
 "Every original witness, retained parent arm and conclusion-side u1=7 guard remains in the identical public type. No domain hypothesis, scalar table or endpoint is added.",
 "No concrete source or control binding gap was found. The repair's runtime cost and strict-linter success remain pending the single authorized audit; source review does not promise completion.",
 "A future successful driver result still carries acceptance_credit=0 and pending-independent-admission status. Root retains sole execution and admission authority.",
 "Existing original/provider custody was reused. This review performs no new provider-original acquisition, native stage or ref mutation."
 ];
 return {schema:"p196-independent-full32-audit-proof-repair-review-v1",status:"PASS",
 packet:AUDIT_EXPECTED_PACKET,program:rawPin(programText),inputs:rawPin(JSON.stringify(I,null,2)+"\n"),
 module:AUDIT_MODULE,endpoint:AUDIT_ENDPOINT,full_endpoint_count:1,argument_count:32,
 original_source:rawPin(source),same_original_object:objectPin,original_audit:rawPin(oldAudit),repaired_audit:rawPin(newAudit),
 driver:rawPin(driver),activation:rawPin(f("ACTIVATION.json")),definition_count:60,
 definition_provider_count:new Set(repair.definition_sources.map(d=>d.source_local_path)).size,
 expansion_steps:expandedResult.steps+expandedParams.steps,old_module_count:29,old_dependency_file_count:59,
 import_graph:graph,definition_bindings:repair.definition_sources,
 original_stage_summary:original.stages.map(s=>Object.fromEntries(["stage","status","exit_code","seconds","log_sha256","object_sha256"].map(k=>[k,s[k]]))),
 prior_failed_continuation_summary:Object.fromEntries(["stage","status","exit_code","seconds","log_sha256","object_sha256"].map(k=>[k,priorAudit[k]])),
 exact_read_only_prefix:observed,binary_qualification:I.binary_qualification,outage:I.outage,
 checks,check_count:checks.length,negative_data_cases:negative,negative_data_case_count:negative.length,
 findings,finding_count:findings.length,native_executions:0,provider_original_acquisitions:0,ref_actions:0,
 future_scope:a.scope,acceptance_credit:0,
 reviewer_history:I.reviewer_history||["Read-only development listing corrected packet.files from an assumed list to its actual mapping. No source mutation."]};
}
if(typeof module!=="undefined"&&module.exports){
 module.exports={reviewAuditRepair};
 if(typeof require!=="undefined"&&require.main===module){
  const fs=require("fs");const [inputPath,outputPath]=process.argv.slice(2);
  if(!inputPath||!outputPath)throw Error("Usage: node review.js INPUTS.json REVIEW.json");
  const input=JSON.parse(fs.readFileSync(inputPath,"utf8")),program=fs.readFileSync(__filename,"utf8");
  const report=reviewAuditRepair(input,program);fs.writeFileSync(outputPath,JSON.stringify(report,null,2)+"\n");
  process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,negative:report.negative_data_case_count,findings:report.finding_count})+"\n");
 }
}
