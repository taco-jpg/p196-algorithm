"use strict";
function makeStreamingDigests(){
 const K=[1116352408,1899447441,3049323471,3921009573,961987163,1508970993,2453635748,2870763221,3624381080,310598401,607225278,1426881987,1925078388,2162078206,2614888103,3248222580,3835390401,4022224774,264347078,604807628,770255983,1249150122,1555081692,1996064986,2554220882,2821834349,2952996808,3210313671,3336571891,3584528711,113926993,338241895,666307205,773529912,1294757372,1396182291,1695183700,1986661051,2177026350,2456956037,2730485921,2820302411,3259730800,3345764771,3516065817,3600352804,4094571909,275423344,430227734,506948616,659060556,883997877,958139571,1322822218,1537002063,1747873779,1955562222,2024104815,2227730452,2361852424,2428436474,2756734187,3204031479,3329325298];
 const MAX_INPUT=64*1024*1024+64;
 const rotr=(x,n)=>(x>>>n)|(x<<(32-n)),rol=(x,n)=>(x<<n)|(x>>>(32-n));
 const need=(b,c)=>{if(!b)throw Error(c);};
 function create(kind){
  need(kind==="sha256"||kind==="sha1","DIGEST_KIND");
  return {kind,h:kind==="sha256"?[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]:[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],tail:[],total:0,finished:false};
 }
 function block(s,v,off,w){
  for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4,false);
  if(s.kind==="sha256"){
   for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))>>>0;}
   let[a,b,c,d,e,f,g,h]=s.h;
   for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
   const x=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)s.h[i]=(s.h[i]+x[i])>>>0;
  }else{
   for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
   let[a,b,c,d,e]=s.h;
   for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=t;}
   const x=[a,b,c,d,e];for(let i=0;i<5;i++)s.h[i]=(s.h[i]+x[i])>>>0;
  }
 }
 function update(s,data){
  need(data instanceof Uint8Array,"DIGEST_BYTES");need(!s.finished,"DIGEST_ALREADY_FINISHED");
  need(Number.isSafeInteger(s.total)&&s.total>=0&&s.total+data.length<=MAX_INPUT,"DIGEST_SIZE");
  need(Array.isArray(s.tail)&&s.tail.length<64,"DIGEST_TAIL");const w=new Uint32Array(80);let p=0;
  if(s.tail.length){const take=Math.min(64-s.tail.length,data.length);for(let i=0;i<take;i++)s.tail.push(data[i]);p=take;if(s.tail.length===64){const b=Uint8Array.from(s.tail);block(s,new DataView(b.buffer),0,w);s.tail=[];}}
  const v=new DataView(data.buffer,data.byteOffset,data.byteLength);
  while(p+64<=data.length){block(s,v,p,w);p+=64;}
  for(;p<data.length;p++)s.tail.push(data[p]);
  s.total+=data.length;return s;
 }
 function finish(s){
  need(!s.finished,"DIGEST_ALREADY_FINISHED");need(s.tail.length<64,"DIGEST_TAIL");
  const b=new Uint8Array(s.tail.length<56?64:128);b.set(s.tail);b[s.tail.length]=128;
  const v=new DataView(b.buffer);v.setUint32(b.length-8,Math.floor(s.total/0x20000000),false);v.setUint32(b.length-4,(s.total*8)>>>0,false);
  const w=new Uint32Array(80);for(let i=0;i<b.length;i+=64)block(s,v,i,w);
  s.finished=true;s.tail=[];return s.h.map(x=>x.toString(16).padStart(8,"0")).join("");
 }
 const table=new Uint32Array(256);for(let i=0;i<256;i++){let x=i;for(let k=0;k<8;k++)x=x&1?0xedb88320^(x>>>1):x>>>1;table[i]=x>>>0;}
 function crcUpdate(state,data){let c=state>>>0;for(let i=0;i<data.length;i++)c=table[(c^data[i])&255]^(c>>>8);return c>>>0;}
 function crcFinish(state){return (state^0xffffffff)>>>0;}
 function ascii(text){need([...text].every(c=>c.charCodeAt(0)<128),"NON_ASCII_PREFIX");return Uint8Array.from(text,c=>c.charCodeAt(0));}
 function gitCreate(size){need(Number.isSafeInteger(size)&&size>=0&&size<=64*1024*1024,"GIT_BLOB_SIZE");const s=create("sha1");update(s,ascii("blob "+size+"\0"));return s;}
 return {create,update,finish,crcUpdate,crcFinish,gitCreate};
}

const D=makeStreamingDigests();
function hashText(s){const bytes=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)bytes.push(n);else if(n<2048)bytes.push(192|(n>>6),128|(n&63));else if(n<65536)bytes.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else bytes.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}const b=Uint8Array.from(bytes),a=D.create("sha256"),g=D.gitCreate(b.length);D.update(a,b);D.update(g,b);return{bytes:b.length,sha256:D.finish(a),git_blob:D.finish(g)};}
function pythonRegions(body){
 const lines=body.match(/[^\n]*\n|[^\n]+$/g)||[],offsets=[];let n=0;for(const line of lines){offsets.push(n);n+=line.length;}
 const declarations=[];
 for(let i=0;i<lines.length;i++){
  const m=/^(\s*)(def|class) ([A-Za-z_]\w*)\b/.exec(lines[i]);if(!m)continue;
  declarations.push({line:i,indent:m[1].length,kind:m[2],short:m[3]});
 }
 return declarations.map((d,idx)=>{
  let endLine=lines.length;
  for(let i=d.line+1;i<lines.length;i++){
   if(!lines[i].trim())continue;
   const indent=/^ */.exec(lines[i])[0].length;
   if(indent<=d.indent){endLine=i;break;}
  }
  let raw=body.slice(offsets[d.line],endLine<lines.length?offsets[endLine]:body.length);
  const parents=declarations.slice(0,idx).filter(p=>p.indent<d.indent&&p.line<d.line).filter((p,j,a)=>!a.slice(j+1).some(q=>q.indent<=p.indent));
  return{name:parents.map(x=>x.short).concat(d.short).join("."),kind:d.kind,body:raw,start:offsets[d.line]};
 });
}


function verifyRemainingFourControl(N,B,H,R){
const checks=[],type_bindings=[],target_bindings=[],add=(group,id,ok,evidence)=>checks.push({group,id,status:ok?"PASS":"FAIL",evidence});
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),J=r=>JSON.parse(r.content),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
const local=p=>p.startsWith(N.identity.prefix+"/")?p.slice(N.identity.prefix.length+1):p,cn=N.identity.controller_name,wn=N.identity.workflow_name,nc=N.core[cn],bc=B.core[cn],nw=N.core[wn],bw=B.core[wn];
const sc=J(N.core["scope.json"]),fs=J(N.final["scope.json"]),ct=J(N.final["CONTROL_REVIEW_CONTRACT.json"]),d=J(N.core["CONTROL_DELTA.json"]),fb=J(N.core["FUNCTION_BINDINGS.json"]),bb=J(N.core["BASELINE_BINDINGS.json"]),prior=J(N.core["remaining-four-baseline/COMBINED_CONTROL_REVIEW.json"]),project=J(N.core["PROJECT_CLOSURE.json"]),api=J(N.core["SOURCE_API_BINDINGS.json"]),full=J(N.core["FULL_TYPE_INVENTORY.json"]);
const ns="P196.Actual196NongrowthAdjacency.",foundation="P196.Foundations.LychrelDigitSums";
const names=["FourElevenThirteenAffineIncomingProfile","Source35FifthColumnConstraint","TenTwelveElevenNineIncomingProfile","TwoFourSevenAffineIncomingProfile"];
const short=[["actual196_four_eleven_thirteen_affine_incoming_profile"],["three_nongrowing_fifth_columns","growing_parent_fifth_column"],["actual196_ten_twelve_eleven_nine_first_incoming_profile","actual196_ten_twelve_eleven_nine_two_predecessor_profile","actual196_ten_twelve_eleven_nine_selected_two_predecessor_profile","actual196_ten_twelve_eleven_nine_fifth_predecessor_profile"],["actual196_two_four_seven_affine_incoming_profile"]];
const modules=names.map(n=>ns+n),endpoints=names.flatMap((n,i)=>short[i].map(e=>ns+n+"."+e));
function jc(s,name){const m=s.match(new RegExp("^"+name+"=([\\[{][\\s\\S]*?^[\\]}])","m"));if(!m)throw Error("Missing JSON literal "+name);return JSON.parse(m[1]);}
function rewrite(s,frames,inv=false){for(const f of inv?[...frames].reverse():frames){const a=inv?f.after:f.before,b=inv?f.before:f.after;if(s.split(a).length!==2)throw Error("Nonunique "+f.label);s=s.replace(a,b);}return s;}
function diffs(a,b,path=[]){if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object")return [...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>diffs(a[k],b[k],path.concat(k)));return[{path:"/"+path.join("/"),before:a,after:b}];}
for(const [group,records]of Object.entries({core:N.core,final:N.final,parent_metadata:N.parent_metadata}))for(const [name,r]of Object.entries(records)){
 add("hash",group+"/"+name,pin(H(r.content),r.pin)&&(!r.reported_git||r.reported_git===r.pin.git_blob),r.pin);
 if(r.acquisition==="AUTHENTICATED_BASELINE_TEXT_WITH_CURRENT_IMMUTABLE_METADATA")add("reuse",name,r.current_metadata.sha===r.pin.git_blob&&r.current_metadata.size===r.pin.bytes&&r.content===B.core[name].content&&pin(r.pin,B.core[name].pin),{baseline:r.baseline_commit,current:N.identity.core});
}
for(const t of Object.values(N.targets))for(const role of ["source","audit","review"]){const r=t[role];add("hash","target"+t.index+"/"+role,pin(H(r.content),r.pin)&&r.reported_git===r.pin.git_blob,r.pin);}
add("baseline","genuine268",prior.schema===ct.required_schema&&prior.status===ct.required_status&&prior.reviewed_commit===N.identity.baseline_core&&prior.checks_passed===268&&prior.checks_failed===0&&eq(prior.blockers,[])&&pin(H(N.core["remaining-four-baseline/COMBINED_CONTROL_REVIEW.json"].content),bb.genuine_control_baseline),bb.genuine_control_baseline);
add("baseline","prior_roles",pin(bc.pin,prior.controller)&&pin(bw.pin,prior.workflow)&&pin(bc.pin,bb.controller)&&pin(bw.pin,bb.workflow)&&bb.complete_baseline===N.identity.baseline_final,{core:N.identity.baseline_core,complete:N.identity.baseline_final});
add("control","fixed4_full8_12_old5",sc.new_module_count===4&&sc.new_endpoint_count===8&&sc.new_native_stages===12&&sc.old_module_count===5&&eq(sc.targets.map(t=>t.module),modules)&&eq(sc.targets.flatMap(t=>t.endpoints),endpoints),{modules,endpoints,stages:12,old:5});
add("control","constant_order",eq(jc(nc.content,"EXPECTED_MODULES"),modules)&&eq(jc(nc.content,"EXPECTED_ENDPOINTS"),endpoints),{modules:4,endpoints:8});
add("control","reserved_branch",sc.activation_branch===J(B.core["scope.json"]).activation_branch&&sc.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&nc.content.includes('BRANCH="'+sc.activation_branch+'"'),sc.activation_branch);
const desc=H(JSON.stringify(canon(sc.targets)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))).sha256;
add("control","descriptor",desc==="f7b3f067dbca581d005543c9c67422015c13cc6f9a11330ef1f6afb02e04543f"&&desc===ct.target_descriptor_sha256&&nc.content.includes('TARGET_DESCRIPTOR_SHA="'+desc+'"'),desc);
const labels=["description","EXPECTED_MODULES","EXPECTED_ENDPOINTS","target_descriptor","INPUT_PINS","CONTROL_FILES","EXECUTABLE_INPUT_FILES","scope_schema","scope_counts","scope_stages","review_counts","review_stages","project_modules","project_counts","actual_stage_receipt_count","accepted_endpoint_summary","accepted_native_summary","collector_audit_range"];
add("delta","18_controller_3_workflow",eq(d.controller.substitutions.map(x=>x.label),labels)&&eq(d.workflow.substitutions.map(x=>x.label),["workflow_title","preflight_label","native_label"]),{controller:18,workflow:3});
for(const [kind,a,b]of [["controller",bc,nc],["workflow",bw,nw]])add("delta",kind+"_whole_forward_inverse",rewrite(a.content,d[kind].substitutions)===b.content&&rewrite(b.content,d[kind].substitutions,true)===a.content&&pin(a.pin,d[kind].before)&&pin(b.pin,d[kind].after),{before:a.pin,after:b.pin});
const beforePins=jc(bc.content,"INPUT_PINS"),expectedPins=JSON.parse(JSON.stringify(beforePins));for(const k of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"])expectedPins[k]={bytes:N.core[k].pin.bytes,sha256:N.core[k].pin.sha256};
add("delta","only_two_input_pins",eq(jc(nc.content,"INPUT_PINS"),expectedPins),expectedPins);
for(const k of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const old=jc(bc.content,k),now=jc(nc.content,k),reviews=old.filter(x=>x.startsWith("reviews/")),at=old.indexOf(reviews[0]),expected=old.slice(0,at).concat(names.map(n=>"reviews/"+n+".COMBINED_REVIEW.json"),old.slice(at+reviews.length));add("delta",k+"_only_reviews",eq(now,expected)&&reviews.length===6,{old_review_count:6,new_review_count:4});}
const expectedLiteral={
 "description": [
  "\"\"\"Inactive fixed six-module/full-ten successor with five original import-only modules.\"\"\"",
  "\"\"\"Inactive four remaining/new modules/full-eight successor with five original import-only modules.\"\"\""
 ],
 "scope_schema": [
  "\"p196-r95-affine-nine-consumers-fixed-six-scope-v1\"",
  "\"p196-r95-affine-nine-consumers-fixed-four-scope-v1\""
 ],
 "scope_counts": [
  "assert scope[\"new_module_count\"]==6 and scope[\"new_endpoint_count\"]==10",
  "assert scope[\"new_module_count\"]==4 and scope[\"new_endpoint_count\"]==8"
 ],
 "scope_stages": [
  "assert scope[\"old_module_count\"]==5 and scope[\"new_native_stages\"]==18",
  "assert scope[\"old_module_count\"]==5 and scope[\"new_native_stages\"]==12"
 ],
 "review_counts": [
  "assert review[\"new_module_count\"]==6 and review[\"new_endpoint_count\"]==10",
  "assert review[\"new_module_count\"]==4 and review[\"new_endpoint_count\"]==8"
 ],
 "review_stages": [
  "assert review[\"old_module_count\"]==5 and review[\"new_native_stages\"]==18",
  "assert review[\"old_module_count\"]==5 and review[\"new_native_stages\"]==12"
 ],
 "project_modules": [
  "assert project[\"old_module_count\"]==5 and project[\"new_module_count\"]==6",
  "assert project[\"old_module_count\"]==5 and project[\"new_module_count\"]==4"
 ],
 "project_counts": [
  "assert project[\"new_endpoint_count\"]==10 and project[\"new_native_stages\"]==18",
  "assert project[\"new_endpoint_count\"]==8 and project[\"new_native_stages\"]==12"
 ],
 "actual_stage_receipt_count": [
  "assert len(self.receipts)==18 and len(self.accepted)==6",
  "assert len(self.receipts)==12 and len(self.accepted)==4"
 ],
 "accepted_endpoint_summary": [
  "\"modules\":self.accepted,\"endpoint_count\":10,\"explicit_imported_types\":10,",
  "\"modules\":self.accepted,\"endpoint_count\":8,\"explicit_imported_types\":8,"
 ],
 "accepted_native_summary": [
  "\"strict_compilations\":6,\"official_same_object_replays\":6,\"native_processes\":18,",
  "\"strict_compilations\":4,\"official_same_object_replays\":4,\"native_processes\":12,"
 ],
 "collector_audit_range": [
  "for index in range(1,7):",
  "for index in range(1,5):"
 ]
};
for(const [label,[a,b]]of Object.entries(expectedLiteral)){const f=d.controller.substitutions.find(x=>x.label===label);add("delta","literal_"+label,f.before===a&&f.after===b,{before:a,after:b});}
const stripDisplay=s=>s.split("\n").filter(l=>!/^name: /.test(l)&&!/^\s+- name: /.test(l)).join("\n");
add("workflow","commands_permissions_resources_exact",stripDisplay(nw.content)===stripDisplay(bw.content)&&d.workflow.substitutions.every(x=>/^name:|^- name:/.test(x.before)),{display_changes:3});


const br=R(bc.content),nr=R(nc.content),changed=["load_scope","bind_control_review","preflight","NativeGate.execute","collect"];
add("regions","inventory35_32_27",br.length===35&&nr.length===35&&eq(br.map(x=>[x.name,x.kind]),nr.map(x=>[x.name,x.kind]))&&fb.total_regions===35&&fb.non_nested_callables===32&&fb.unchanged_non_nested_callables===27&&fb.exact_nested_closures===2&&eq(fb.changed_non_nested_callables,changed),{changed,regions:35,callables:32,unchanged:27});
for(const f of fb.regions){const a=br.find(x=>x.name===f.name),b=nr.find(x=>x.name===f.name),same=a?.body===b?.body;add("regions",f.name,!!a&&!!b&&same===f.byte_identical&&pin(H(a.body),f.before)&&pin(H(b.body),f.after)&&(same||changed.includes(f.name)||f.name==="NativeGate"),{byte_identical:same,before:f.before,after:f.after});}
for(const name of changed){const a=br.find(x=>x.name===name),b=nr.find(x=>x.name===name);let body=a.body;for(const f of d.controller.substitutions)if(body.includes(f.before))body=body.replace(f.before,f.after);add("regions",name+"_literal_only",body===b.body,{before:H(a.body),after:H(b.body)});}
add("native","strict_stage_six_methods_two_closures_exact",["NativeGate.__init__","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","NativeGate.stage.kill_group","NativeGate.stage.interrupt"].every(name=>br.find(x=>x.name===name).body===nr.find(x=>x.name===name).body),{unchanged_methods:6,unchanged_closures:2});
add("native","limits_flags",nc.content.includes("CAP=8*1024**3\nBUDGET=1200")&&nc.content.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&nw.content.includes("ulimit -v 8388608")&&nw.content.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'),{cpu:1,address_space:8589934592,seconds:1200});
add("native","4_4_4_receipts",nc.content.includes('"strict_compilations":4,"official_same_object_replays":4,"native_processes":12,')&&nc.content.includes('"endpoint_count":8,"explicit_imported_types":8,')&&nc.content.includes("assert len(self.receipts)==12 and len(self.accepted)==4"),{compile:4,replay:4,audit:4,full_types:8});
for(const name of ["original_provider.py","restore_original_members.py","ADDITIONAL_ORIGINAL_IMPORTS.json","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","minimal-dependency-closure.json"])add("old_imports",name,N.core[name].content===B.core[name].content&&pin(N.core[name].pin,B.core[name].pin),N.core[name].pin);
add("old_imports","original_member_tree",N.original_member_identity.unchanged&&N.original_member_identity.git_tree==="7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4"&&N.original_member_identity.binary_reads===0,N.original_member_identity);
for(const old of B.metadata.packet_directory.data.filter(x=>/original92|original-foundation-acceptance/.test(x.name))){const a=N.metadata.packet_directory.data.find(x=>x.name===old.name);add("old_imports","metadata_"+old.name,!!a&&a.sha===old.sha&&a.size===old.size&&a.type===old.type,{sha:a?.sha,size:a?.size,body_reads:0});}
add("project","five_originals_exact",project.old_module_count===5&&project.old_modules.length===5&&eq(project.old_modules,J(B.core["PROJECT_CLOSURE.json"]).old_modules)&&project.native_reexecution_of_old===0&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>sc[k]===0),project.old_modules.map(x=>x.module));
add("project","new_order",project.new_module_count===4&&project.new_endpoint_count===8&&project.new_native_stages===12&&eq(project.new_modules,sc.targets.map(({module,imports,endpoints})=>({module,imports,endpoints})))&&eq(project.project_order,project.old_modules.map(x=>x.module).concat(modules))&&eq(project.unselected_dependencies,[]),project.project_order);
const seen=new Set();for(const node of project.old_modules.concat(project.new_modules)){const deps=node.imports.filter(x=>x.startsWith("P196."));add("project","dependencies_"+node.module,eq(project.project_edges[node.module],deps)&&deps.every(x=>seen.has(x)),deps);seen.add(node.module);}
add("roles","eight_exact_names",eq(Object.keys(ct.roles).sort(),["controller","original_provider","workflow","project_closure","original_import_bindings","original_graft_bindings","additional_original_imports","additional_original_restorer"].sort()),Object.keys(ct.roles));
for(const [role,r]of Object.entries(ct.roles)){const a=N.core[local(r.path)],old=B.core[local(r.path)];add("roles",role,!!a&&pin(a.pin,r)&&pin(old.pin,bb.baseline_roles[role])&&pin(old.pin,prior[role]),r);}
add("roles","final_contract",ct.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&ct.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&ct.reviewed_commit===N.identity.core&&ct.source_snapshot===N.identity.core&&ct.new_module_count===4&&ct.new_endpoint_count===8&&ct.new_native_stages===12&&ct.old_module_count===5&&ct.source_api_reviews_preserved===true&&ct.source_audit_changed===false&&eq(ct.blockers,[]),{core:N.identity.core,descriptor:desc});
for(const t of Object.values(N.targets)){
 const i=t.index,target=sc.targets[i],r=J(t.review),a=api.targets[i],m=full.modules[i],body=t.source.content,audit=t.audit.content;
 add("sources","target"+i+"_genuine",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false&&r.module===target.module&&r.reviewed_commit===target.source_origin_commit&&eq(r.endpoints,target.endpoints),{commit:target.original_source_review.commit,reviewer:r.reviewer,checks:r.checks_passed});
 for(const role of ["source","audit"]){const e=r[role],p=t[role].pin,origin=t["origin_"+role];add("sources","target"+i+"_"+role+"_origin",e.commit===target[role+"_origin_commit"]&&e.path===target[role+"_origin_path"]&&pin({...e,git_blob:e.git_blob??e.git_blob_sha1},p)&&e.git_blob_sha1===p.git_blob&&origin?.commit===e.commit&&origin?.path===e.path&&origin?.reported_git===p.git_blob&&pin(origin.pin,p)&&origin.content===t[role].content,{commit:e.commit,path:e.path,...p});add("sources","target"+i+"_"+role+"_descriptor",target[role+"_bytes"]===p.bytes&&target[role+"_sha256"]===p.sha256&&target[role+"_git_blob"]===p.git_blob&&t[role].path===target[role+"_path"],p);}
 const originReview=t.origin_review;
 add("sources","target"+i+"_review_origin",pin(target.original_source_review,t.review.pin)&&originReview?.commit===target.original_source_review.commit&&originReview?.path===target.original_source_review.path&&originReview?.reported_git===t.review.pin.git_blob&&pin(originReview.pin,t.review.pin)&&originReview.content===t.review.content&&t.review.path===N.identity.prefix+"/"+target.original_source_review.local_file,target.original_source_review);
 add("sources","target"+i+"_api_record",a.module===target.module&&a.source.commit===target.source_origin_commit&&a.source.path===target.source_origin_path&&pin(a.source,t.source.pin)&&a.audit.commit===target.audit_origin_commit&&a.audit.path===target.audit_origin_path&&pin(a.audit,t.audit.pin)&&eq(a.genuine_source_review,target.original_source_review)&&eq(a.imports,target.imports)&&eq(a.endpoints,target.endpoints)&&a.source_and_audit_unedited===true,a.module);
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1].trim());
 add("sources","target"+i+"_imports",eq(imports(body),target.imports)&&target.imports.every(x=>project.old_modules.some(y=>y.module===x))&&target.imports[0]===foundation&&eq(imports(audit),[target.module]),{source:imports(body),audit:imports(audit)});
 const commands=[...body.matchAll(/^#print axioms (.+)$/gm)],auditCommands=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),start=body.indexOf("namespace "+target.module+"\n"),end=body.lastIndexOf("end "+target.module);
 add("commands","target"+i+"_literals",eq(commands.map(x=>x[1]),target.source_axiom_commands)&&eq(auditCommands,target.audit_axiom_commands)&&eq(auditCommands,target.endpoints)&&commands.every(x=>x.index>start&&x.index<end),{source:commands.map(x=>x[1]),audit:auditCommands});
 const resolved=commands.map(x=>x[1].includes(".")?x[1]:target.module+"."+x[1]);
 add("commands","target"+i+"_namespace",target.source_axiom_namespace===target.module&&eq([...body.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[target.module])&&eq([...body.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[target.module])&&eq(resolved,target.source_axiom_resolved_endpoints)&&eq(resolved,target.endpoints),resolved);
 const pub={},rawPub={},exp={},rawExp={},decls=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...audit.matchAll(/^example\b/gm)];
 for(const x of decls){const e=target.module+"."+x[1],raw=body.slice(x.index+x[0].length,body.indexOf(":=",x.index+x[0].length));rawPub[e]=raw;pub[e]=raw.trim();}
 examples.forEach((x,j)=>{const e=target.endpoints[j],raw=audit.slice(x.index+x[0].length,audit.indexOf(":=",x.index+x[0].length));rawExp[e]=raw;exp[e]=raw.trim();});
 add("types","target"+i+"_full_maps",eq(Object.keys(pub),target.endpoints)&&examples.length===target.explicit_imported_types&&eq(pub,exp)&&eq(pub,r.full_public_types)&&eq(exp,r.full_expanded_types)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true,{endpoints:target.endpoints,raw_equal:eq(rawPub,rawExp)});
 add("types","target"+i+"_inventory_raw_slices",m.module===target.module&&eq(m.endpoints,target.endpoints)&&eq(m.full_public_types,pub)&&eq(m.full_expanded_types,exp)&&eq(m.raw_public_types,rawPub)&&eq(m.raw_expanded_types,rawExp)&&a.raw_types_equal===eq(rawPub,rawExp)&&a.public_and_expanded_trimmed_types_equal===true,{raw_equal:eq(rawPub,rawExp)});
 for(const e of target.endpoints){add("types",e,pub[e]===exp[e]&&typeof pub[e]==="string"&&pub[e].length>0,H(pub[e]));type_bindings.push({endpoint:e,type:pub[e],pin:H(pub[e]),raw_equal:rawPub[e]===rawExp[e]});}
 target_bindings.push({module:target.module,source:r.source,audit:r.audit,review:target.original_source_review,endpoints:target.endpoints,source_commands:target.source_axiom_commands,audit_commands:target.audit_axiom_commands});
}
add("types","eight_complete",type_bindings.length===8&&full.new_module_count===4&&full.new_endpoint_count===8&&api.new_module_count===4&&api.new_endpoint_count===8&&api.source_math_reproved===false&&eq(type_bindings.map(x=>x.endpoint),endpoints),{full_endpoints:8});


const md=J(N.core["METADATA_DELTA.json"]);
add("metadata","five_frames",md.frames.length===5&&md.complete_raw_forward_inverse===true&&md.baseline_metadata_commit===bb.base_commit,md.frames.map(f=>f.path));
for(const f of md.frames){const name=local(f.path);add("metadata",name,f.before===N.parent_metadata[name].content&&f.after===N.core[name].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin),{before:f.before_pin,after:f.after_pin});}
const lineage=J(N.core["NATIVE_ATTEMPT_LINEAGE.json"]),acceptance=J(N.core["baseline-original-six-acceptance.json"]);
add("lineage","saved_six_accepted",eq(lineage.prior,bb.latest_original_result)&&lineage.prior.identity.run_id===51951601528&&lineage.prior.identity.job_id===160624519643&&lineage.prior.commit==="65e0f95568d814941f675dc5176766898e3a316a"&&pin(lineage.prior,N.core["baseline-original-six-acceptance.json"].pin)&&acceptance.checks_passed===633&&acceptance.checks_failed===0&&acceptance.full_cohort_native_acceptance===true&&acceptance.accepted_module_count===6&&acceptance.accepted_endpoint_count===10&&eq(acceptance.verified_accepted_modules,lineage.prior.verified_accepted_modules),{run:51951601528,accepted_modules:6,accepted_endpoints:10,parser:633,verification:"SAVED_REPORT_BINDING_ONLY_NO_TRANSCRIPT_REPLAY"});
add("lineage","accepted_targets_excluded",lineage.prior.verified_accepted_modules.every(x=>!modules.includes(x))&&J(B.core["scope.json"]).targets.every(x=>!modules.includes(x.module))&&!modules.some(x=>/NineTwoSeven|NineFourteenTenTwo|ThirteenEighteenIncomingObstruction|ThirteenSevenOneZeroObstruction/.test(x))&&lineage.successor.accepted_native_reexecutions===0&&lineage.successor.prior_six_targets_excluded===true&&lineage.successor.accepted_nine_fourteen_ten_two_excluded===true&&lineage.successor.accepted_nine_two_excluded===true&&lineage.successor.accepted_obstructions_excluded===true&&eq(lineage.successor.target_order,modules),lineage.successor.counts);
const bd=J(N.final["FINAL_BINDING_DELTA.json"]);let leaves=0;
for(const f of bd.frames){const name=local(f.path),ds=diffs(JSON.parse(f.before),JSON.parse(f.after));leaves+=ds.length;add("binding",name,f.before===N.core[name].content&&f.after===N.final[name].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin)&&eq(ds,f.semantic_leaf_changes),{leaves:ds.length,before:f.before_pin,after:f.after_pin});}
add("binding","four_frames_fifteen_fields",bd.frames.length===4&&leaves===15&&bd.semantic_leaf_change_count===15&&bd.source_snapshot===N.identity.core&&bd.parent_core===N.identity.core&&bd.source_and_executable_edits===0&&bd.scope_unfrozen===true&&bd.approval_fields_null===true,{frames:4,leaves});
add("binding","inactive_scope",fs.status==="UNFROZEN"&&fs.source_commit===N.identity.core&&fs.activation_base===null&&fs.root_control_review===null&&fs.independent_control_review===null&&eq(fs.targets,sc.targets)&&eq({...sc,source_commit:N.identity.core},fs),{status:fs.status,source:fs.source_commit});
const ready=J(N.final["READINESS.json"]),prep=J(N.final["PREPARATION_MANIFEST.json"]);
add("binding","readiness",ready.source_snapshot===N.identity.core&&ready.root_control_review===null&&ready.independent_control_review===null&&ready.original_custody_ready===true&&ready.activation_performed===false&&ready.new_native_actions===0&&ready.accepted_module_reexecution===0&&prep.source_snapshot===N.identity.core&&prep.reviewed_commit===N.identity.core&&prep.active_workflow_written===false,ready);
for(const name of ["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json"])add("binding","manifest_"+name,pin(prep.files[name],N.final[name].pin),prep.files[name]);
const pc=N.metadata.parent_to_core.data,cb=N.metadata.core_to_binding.data,bf=N.metadata.binding_to_final.data,cr=J(N.final["CORE_READBACK_RECEIPT.json"]),pr=J(N.final["PUBLICATION_READBACK.json"]);
add("git","actual_core_parent",N.metadata.core_commit.data.tree.sha==="b22da5093301f5a70e6080dcc79ef66d037d8668"&&eq(N.metadata.core_commit.data.parents.map(x=>x.sha),[bb.base_commit,...J(N.core["PREPARATION_MANIFEST.json"]).additional_parent_commits])&&bb.base_tree==="21a5f8e8c6e703f2e2e5bcb091696e8c22089a97",{parents:N.metadata.core_commit.data.parents.map(x=>x.sha),tree:N.metadata.core_commit.data.tree.sha});
add("git","exact30_core_paths",pc.too_large!==true&&pc.files.length===30&&pc.files.every(f=>f.filename.startsWith(N.identity.prefix+"/")&&(Object.hasOwn(J(N.core["PREPARATION_MANIFEST.json"]).files,local(f.filename))||["METADATA_DELTA.json","PREPARATION_MANIFEST.json"].includes(local(f.filename))))&&pc.files.filter(f=>f.status==="modified").length===cr.actual_delta.modified&&pc.files.filter(f=>f.status==="added").length===cr.actual_delta.added&&pc.files.length===cr.actual_delta.total,{count:pc.files.length,paths:pc.files.map(f=>({path:f.filename,status:f.status})),author_shape:Object.keys(cr.actual_delta)});
const expectedBinding=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION_MANIFEST.json","READINESS.json","scope.json"];
add("git","six_doc_binding_paths",cb.too_large!==true&&eq(cb.files.map(x=>local(x.filename)).sort(),expectedBinding.sort())&&cb.files.every(x=>x.status==="modified"),expectedBinding);
add("git","sole_final_receipt",bf.too_large!==true&&bf.files.length===1&&local(bf.files[0].filename)==="PUBLICATION_READBACK.json"&&bf.files[0].status==="modified"&&N.metadata.final_commit.data.tree.sha==="010e3f13610d9df454c8c6b1d508a3f0e695b4ad",{final:N.identity.final,tree:N.metadata.final_commit.data.tree.sha});
add("publication","author_readback_attribution",cr.complete_readback_count===34&&cr.status==="ALL_CORE_FILES_FULL_READBACK_EXACT"&&pr.reviewed_commit===N.identity.core&&pr.source_snapshot===N.identity.core&&pr.author_checks_passed===227&&pr.author_checks_failed===0&&pr.accepted_targets_reexecuted===0&&pr.new_native_actions===0&&pr.original_endpoint_requests===0&&pr.ref_mutations===0&&pr.activation_performed===false&&pr.full_file_versions_readback_before_receipt===40,{author_checks:227,core_reads:34,binding_reads:6,total_before_receipt:40,reviewer_repeated_author_checks:false});
return{checks,checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length,failures:checks.filter(c=>c.status==="FAIL"),type_bindings,target_bindings,descriptor:desc,modules,endpoints};
}
function runRemainingFourReview(input) { return verifyRemainingFourControl(input.current,input.baseline,hashText,pythonRegions); }
function assembleRemainingFourInputs(parts) { return {schema:parts[0].schema,current:Object.assign({},...parts.map(p=>p.current||{})),baseline:parts.find(p=>p.baseline)?.baseline}; }
if (typeof module !== "undefined" && module.exports) module.exports={runRemainingFourReview,assembleRemainingFourInputs};
