import {execFileSync} from "node:child_process";

function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}




function verifyRetryDelta(delta,bases,H){
 const checks=[],texts={},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x)),fmt=x=>JSON.stringify(x,null,2)+"\n";
 const ck=(name,b)=>{checks.push({name,pass:!!b});if(!b)throw Error(name);};
 const pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 const at=(r,p)=>p.reduce((x,k)=>x[k],r);
 const set=(r,p,v,exists)=>{if(!p.length){if(!exists)throw Error("Cannot remove root");return v;}const parent=at(r,p.slice(0,-1)),k=p.at(-1);if(exists)parent[k]=v;else delete parent[k];return r;};
 function jsonFrames(base,frames,orders,reverse,label){
  let r=clone(base);
  for(const o of orders||[])ck(label+".original.order."+o.path.join("/"),eq(Object.keys(at(r,o.path)),reverse?o.after:o.before));
  for(const f of reverse?[...frames].reverse():frames){
   const before=reverse?f.after:f.before,after=reverse?f.before:f.after;
   const be=reverse?f.after_exists:f.before_exists,ae=reverse?f.before_exists:f.after_exists;
   const par=f.path.length?at(r,f.path.slice(0,-1)):null,k=f.path.at(-1),exists=f.path.length?Object.hasOwn(par,k):true;
   ck(label+".frame.existence."+f.path.join("/"),exists===be);
   if(be)ck(label+".frame.value."+f.path.join("/"),eq(f.path.length?par[k]:r,before));
   r=set(r,f.path,ae?clone(after):null,ae);
  }
  for(const o of orders||[]){
   const keys=reverse?o.before:o.after,obj=at(r,o.path);
   ck(label+".result.keyset."+o.path.join("/"),eq(Object.keys(obj).sort(),[...keys].sort()));
   r=set(r,o.path,Object.fromEntries(keys.map(k=>[k,obj[k]])),true);
  }
  return r;
 }
 function textFrames(s,frames,reverse,label){
  for(const f of reverse?[...frames].reverse():frames){
   const a=reverse?f.after:f.before,b=reverse?f.before:f.after;
   ck(label+".literal."+f.id,a.length>0&&s.split(a).length-1===f.count);
   s=s.split(a).join(b);
  }return s;
 }
 ck("exact.nineteen.pairs",delta.file_pairs.length===19);
 for(const p of delta.file_pairs){
  const old=bases[p.path];ck("baseline.pin."+p.path,typeof old==="string"&&pin(old,p.before));
  let now,back;
  if(p.kind==="text"){now=textFrames(old,p.frames,false,p.path);back=textFrames(now,p.frames,true,p.path+".inverse");}
  else if(p.kind==="json"){now=fmt(jsonFrames(JSON.parse(old),p.frames,p.key_orders,false,p.path));back=fmt(jsonFrames(JSON.parse(now),p.frames,p.key_orders,true,p.path+".inverse"));}
  else throw Error("Unknown delta kind "+p.kind);
  ck("current.pin."+p.path,pin(now,p.after_pin));ck("inverse.exact."+p.path,back===old);texts[p.path]=now;
 }
 const c=delta.cache_manifest_delta,cachePath="GIT_ORIGIN_CACHE_MANIFEST.json",oldText=bases[cachePath],old=JSON.parse(oldText);
 ck("cache.baseline.pin",pin(oldText,c.before));
 ck("cache.old.shape",old.entries.length===450&&Object.keys(old.original_api_commits).length===89);
 ck("cache.literal.counts",c.old_entries_literal===450&&c.old_original_api_records_literal===89&&c.opaque_unchanged===44);
 ck("cache.only.two.ordinary",c.appended_entries.length===2&&Object.keys(c.appended_original_api_records).length===2&&c.appended_entries.every(x=>x.content_kind==="utf8")&&c.ordinary_body_reads===2&&c.opaque_body_reads===0);
 ck("cache.exact.new.addresses",eq(c.appended_entries.map(x=>x.original_commit),["31142d47cb053264f0baf435107dcfe16ec932f3","2c3e9b5241fd875de0f0cbeb634ddc25ef1b3866"]));
 let now=jsonFrames(old,c.metadata_frames,c.metadata_key_orders,false,"cache");
 now.entries=now.entries.concat(clone(c.appended_entries));
 for(const[k,value]of Object.entries(c.appended_original_api_records)){
   ck("cache.new.origin.absent."+k,!Object.hasOwn(now.original_api_commits,k));
   now.original_api_commits[k]=clone(value);
 }
 ck("cache.current.shape",now.entries.length===452&&Object.keys(now.original_api_commits).length===91);
 old.entries.forEach((e,i)=>ck("cache.old.entry.literal."+i,eq(now.entries[i],e)));
 for(const[k,value]of Object.entries(old.original_api_commits))ck("cache.old.origin.literal."+k,eq(now.original_api_commits[k],value));
 const nowText=fmt(now);ck("cache.current.pin",pin(nowText,c.after_pin));
 let back=clone(now);
 ck("cache.append.exact",eq(back.entries.slice(450),c.appended_entries));back.entries=back.entries.slice(0,450);
 for(const[k,value]of Object.entries(c.appended_original_api_records)){ck("cache.new.origin.exact."+k,eq(back.original_api_commits[k],value));delete back.original_api_commits[k];}
 back=jsonFrames(back,c.metadata_frames,c.metadata_key_orders,true,"cache.inverse");
 ck("cache.inverse.exact",fmt(back)===oldText);texts[cachePath]=nowText;
 return {checks,texts,passed:checks.length,failed:0};
}

function reviewRetrySemantics(T,B,F,D,C,R,held,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x));
 const ck=(name,b)=>{checks.push({name,pass:!!b});if(!b)throw Error(name);};
 const pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 const parse=s=>JSON.parse(s),blocks=(s,indent="")=>{const m=[...s.matchAll(new RegExp("^"+indent+"(?:def|class) ([A-Za-z0-9_]+)","gm"))];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.length)]));};
 const cur=T["prepare_next_history_gate.py"],old=B["prepare_next_history_gate.py"],cb=blocks(cur),ob=blocks(old),cm=blocks(cb.NativeGate,"    "),om=blocks(ob.NativeGate,"    ");
 ck("controller.twentyeight.blocks",Object.keys(cb).length===28&&eq(Object.keys(cb),Object.keys(ob)));
 for(const f of F.controller){ck("controller.before."+f.name,pin(ob[f.name],f.before));ck("controller.after."+f.name,pin(cb[f.name],f.after));ck("controller.literal."+f.name,f.literal===(cb[f.name]===ob[f.name]));}
 ck("controller.all.twentyeight.literal",F.controller.length===28&&F.controller.every(x=>x.literal)&&Object.keys(cb).every(k=>cb[k]===ob[k]));
 ck("native.seven.methods",Object.keys(cm).length===7&&eq(Object.keys(cm),Object.keys(om)));
 for(const f of F.native_methods){ck("native.before."+f.name,pin(om[f.name],f.before));ck("native.after."+f.name,pin(cm[f.name],f.after));ck("native.literal."+f.name,f.literal===(cm[f.name]===om[f.name]));}
 ck("native.all.seven.literal",F.native_methods.length===7&&F.native_methods.every(x=>x.literal)&&Object.keys(cm).every(k=>cm[k]===om[k]));
 ck("native.stage.literal5290",cm.stage===om.stage&&H(cm.stage).bytes===5290);
 ck("prepare.literal42510",cb.prepare===ob.prepare&&H(cb.prepare).bytes===42510);
 const restoredBlock=Object.keys(cb).find(k=>H(cb[k]).bytes===5581&&cb[k]===ob[k]);
 ck("original.restoration.literal5581",!!restoredBlock);
 const cr=blocks(T["git_origin_cache.py"]),br=blocks(B["git_origin_cache.py"]);
 ck("cache.reader.all.callables.literal",eq(Object.keys(cr),Object.keys(br))&&Object.keys(cr).every(k=>cr[k]===br[k]));
 const ip=JSON.parse(cur.match(/^INPUT_PINS=(\{[\s\S]*?^\})/m)[1]),bp=JSON.parse(old.match(/^INPUT_PINS=(\{[\s\S]*?^\})/m)[1]);
 const changed=["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"];
 ck("sixtyone.exact.inputs",Object.keys(ip).length===61&&eq(Object.keys(ip),Object.keys(bp)));
 ck("four.changed.input.pins",eq(Object.keys(ip).filter(k=>!eq(ip[k],bp[k])).sort(),[...changed].sort()));
 for(const k of changed)ck("new.input.body."+k,pin(T[k],ip[k]));
 for(const f of F.restoration_programs){const p=ip[f.path]??C.roles.original_provider,q=bp[f.path]??parse(B["CONTROL_REVIEW_CONTRACT.json"]).roles.original_provider;ck("literal.program."+f.path,f.literal===true&&p.git_blob===f.git_blob&&p.bytes===f.bytes&&["bytes","sha256","git_blob"].every(k=>p[k]===q[k])&&(f.path!=="original_provider.py"||(cur.includes('PROVIDER_SHA="'+p.sha256+'"')&&old.includes('PROVIDER_SHA="'+p.sha256+'"'))));}
 ck("fourteen.programs",F.restoration_programs.length===14);
 const scope=parse(T["scope.json"]),project=parse(T["PROJECT_CLOSURE.json"]),previous=parse(B["PROJECT_CLOSURE.json"]),contract=parse(T["CONTROL_REVIEW_CONTRACT.json"]),ready=parse(T["READINESS.json"]);
 const expected=["P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound","P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming","P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"];
 ck("targets.exact.three",eq(scope.targets.map(x=>x.module),expected)&&eq(project.new_modules.map(x=>x.module),expected));
 ck("target.endpoints.seven",scope.targets.reduce((n,x)=>n+x.endpoints.length,0)===7&&scope.new_module_count===3&&scope.new_endpoint_count===7&&scope.new_native_stages===9);
 ck("inactive.scope",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 ck("old122.literal",project.old_module_count===122&&project.old_modules.length===122&&eq(project.old_modules,previous.old_modules));
 ck("old244.immutable.files",cur.includes('"old_source_object_files_unchanged":244'));
 ck("project125.unique",project.project_order.length===125&&new Set(project.project_order).size===125);
 const order=new Map(project.project_order.map((m,i)=>[m,i])),std=new Set(project.standard_modules);
 for(const m of project.old_modules)ck("old.edge."+m.module,eq(project.project_edges[m.module],previous.project_edges[m.module]));
 for(const [m,edges] of Object.entries(project.project_edges))ck("topological.edge."+m,edges.every(e=>std.has(e)||(order.has(e)&&order.get(e)<order.get(m))));
 ck("current.two.predecessors.earlier",project.project_edges[expected[2]].includes(expected[0])&&project.project_edges[expected[2]].includes(expected[1])&&order.get(expected[0])<order.get(expected[2])&&order.get(expected[1])<order.get(expected[2]));
 ck("no.old.candidate.replay",!scope.targets.some(x=>/SixteenNineSmallOldestForwardFourthProfile|TwoFourteenFourteenWidthFourteen/.test(x.module)));
 ck("no.unselected.dependencies",project.unselected_dependencies.length===0&&scope.pending122_dependencies.length===0);
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const desc=JSON.stringify(sorted(scope.targets)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 ck("descriptor.complete.canonical",H(desc).sha256===contract.target_descriptor_sha256&&contract.target_descriptor_sha256==="e7434a8a7fc260e025d72bcc8645c21df6239b4b9c8b8f7f6537b2b1464a1a98");
 const cc=clone(C);ck("bound.contract.actual",cc.reviewed_commit==="65194f8a1a949a994deab4d84d8315c98649cb70"&&cc.source_identity_binding_pending===false);cc.reviewed_commit=null;cc.source_identity_binding_pending=true;ck("bound.contract.only.two.fields",eq(cc,contract));
 const rr=clone(R);ck("bound.readiness.actual",rr.source_core==="65194f8a1a949a994deab4d84d8315c98649cb70"&&rr.current_source_identity_bound===true);rr.source_core=null;rr.current_source_identity_bound=false;ck("bound.readiness.only.two.fields",eq(rr,ready));
 ck("unarmed.source.review.reports",C.current_approval===null&&C.future_activation_base===null&&C.distinct_reviewer_strings_required===true);
 ck("all64.current.roles",Object.keys(C.roles).length===64&&Object.values(C.roles).every(p=>p.path.startsWith(D.current_prefix+"/")));
 const wf=T["research-serotine95-next-history.yml.txt"];
 ck("onecore.resource.limits",wf.includes("taskset")&&wf.includes("ulimit -v 8388608")&&wf.includes("timeout --signal=TERM --kill-after=10s 1200")&&wf.includes('LEAN_NUM_THREADS: "1"'));
 ck("strict.flags.literal",["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"].every(s=>cur.includes(s)));
 ck("execute.total9accepted3",cm.execute.includes("len(self.receipts)==9 and len(self.accepted)==3")&&cm.execute.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
 const inv=parse(T["FULL_TYPE_INVENTORY.json"]),allow=parse(T["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),bindings=parse(T["SOURCE_REVIEW_BINDINGS.json"]);
 ck("three.full.type.records",inv.modules.length===3&&inv.new_endpoint_count===7&&inv.new_module_count===3);
 ck("one.standard.genuine.schema",eq(allow.allowed,["p196-independent-source-api-review-v1"]));
 for(let i=0;i<3;i++){
  const target=scope.targets[i],v=inv.modules[i],h=held[i],report=parse(h.review);
  ck("target.source.pin."+i,H(h.source).bytes===target.source_bytes&&H(h.source).sha256===target.source_sha256&&H(h.source).git_blob===target.source_git_blob);
  ck("target.audit.pin."+i,H(h.audit).bytes===target.audit_bytes&&H(h.audit).sha256===target.audit_sha256&&H(h.audit).git_blob===target.audit_git_blob);
  ck("target.genuine.pin."+i,pin(h.review,target.original_source_review));
  ck("target.genuine.scope."+i,report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.module===target.module&&report.checks_failed===0&&report.checks_passed>0&&report.native_acceptance===false&&report.explicit_imported_types===target.endpoints.length);
  ck("target.complete.maps."+i,["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"].every(k=>eq(v[k],report[k])));
  ck("target.imports."+i,eq([...h.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),target.imports)&&eq(target.imports,project.project_edges[target.module]));
  ck("target.prints."+i,eq([...h.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),target.endpoints)&&eq([...h.audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),target.endpoints));
  ck("target.source.authority."+i,report.source_origin_commit===target.source_origin_commit&&report.audit_origin_commit===target.audit_origin_commit&&report.source.path===target.source_origin_path&&report.audit.path===target.audit_origin_path&&pin(h.source,report.source)&&pin(h.audit,report.audit)&&(!("source_origin_path" in report)||report.source_origin_path===report.source.path)&&(!("audit_origin_path" in report)||report.audit_origin_path===report.audit.path));
  ck("target.metadata.no.edits."+i,target.source_or_audit_edited===false&&target.native_status==="SOURCE_REVIEWED_UNCOMPILED");
  ck("target.binding.origins."+i,bindings.targets[i].source_origin_commit===target.source_origin_commit&&bindings.targets[i].audit_origin_commit===target.audit_origin_commit);
 }
 ck("task16.repair.current.distinct",scope.targets[0].source_bytes===9292&&scope.targets[0].audit_bytes===1204&&scope.targets[0].source_origin_commit==="31142d47cb053264f0baf435107dcfe16ec932f3"&&scope.targets[0].audit_origin_commit==="c5de7bedfc04f42525c383222aef38fa60c7c1ad"&&scope.targets[0].original_source_review.commit==="2c3e9b5241fd875de0f0cbeb634ddc25ef1b3866");
 return {checks,passed:checks.length,failed:0,inputPins:ip,descriptor:H(desc),preparationPin:H(cb.prepare),originalRestorationBlock:restoredBlock};
}



const CORE="65194f8a1a949a994deab4d84d8315c98649cb70",BOUND="a1e9d5a9f0e5eb3515c811cc3748d3d63ab1b8d4",PREFIX="research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation";
const get=(commit,path)=>execFileSync("git",["show",commit+":"+path],{encoding:"utf8",maxBuffer:16777216});
const meta=(commit,path)=>({git_blob:execFileSync("git",["rev-parse",commit+":"+path],{encoding:"utf8"}).trim(),bytes:Number(execFileSync("git",["cat-file","-s",commit+":"+path],{encoding:"utf8"}).trim())});
const delta=JSON.parse(get(CORE,PREFIX+"/CONTROL_DELTA.json")),bases={};
for(const row of delta.file_pairs)bases[row.path]=get(row.before.commit,row.before.path);
bases["GIT_ORIGIN_CACHE_MANIFEST.json"]=get(delta.cache_manifest_delta.before.commit,delta.cache_manifest_delta.before.path);
const reversible=verifyRetryDelta(delta,bases,H),texts=reversible.texts;
let bodies=0;for(const[name,body]of Object.entries(texts)){if(get(CORE,PREFIX+"/"+name)!==body)throw Error("Complete current body "+name);bodies++;}
const oldContract=JSON.parse(bases["CONTROL_REVIEW_CONTRACT.json"]);
let literal=0;
for(const[role,path]of [["project_closure","PROJECT_CLOSURE.json"],["full_type_inventory","FULL_TYPE_INVENTORY.json"],["workflow","research-serotine95-next-history.yml.txt"],["source_review_contract","source_review_contract.py"]]){
const body=get(CORE,PREFIX+"/"+path),pin=H(body);
if(!["bytes","sha256","git_blob"].every(k=>pin[k]===oldContract.roles[role][k]))throw Error("Literal baseline "+path);
texts[path]=body;bases[path]=body;literal++;
}
const scope=JSON.parse(texts["scope.json"]),held=scope.targets.map(t=>({source:get(t.source_origin_commit,t.source_origin_path),audit:get(t.audit_origin_commit,t.audit_origin_path),review:get(t.original_source_review.commit,t.original_source_review.path)}));
const contract=JSON.parse(get(BOUND,PREFIX+"/CONTROL_REVIEW_CONTRACT.json"));
const semantic=reviewRetrySemantics(texts,bases,JSON.parse(texts["FUNCTION_BINDINGS.json"]),delta,contract,JSON.parse(get(BOUND,PREFIX+"/READINESS.json")),held,H);
let roles=0,inputs=0,targets=0;
function assertMeta(path,p){const m=meta(CORE,path);if(m.git_blob!==p.git_blob||m.bytes!==p.bytes)throw Error("Actual immutable leaf "+path);}
for(const p of Object.values(contract.roles)){assertMeta(p.path,p);roles++;}
for(const[path,p]of Object.entries(semantic.inputPins)){assertMeta(PREFIX+"/"+path,p);inputs++;}
for(const t of scope.targets){assertMeta(t.source_path,{git_blob:t.source_git_blob,bytes:t.source_bytes});assertMeta(t.audit_path,{git_blob:t.audit_git_blob,bytes:t.audit_bytes});assertMeta(PREFIX+"/"+t.original_source_review.local_file,t.original_source_review);targets+=3;}
const n=JSON.parse(get(CORE,PREFIX+"/retry-task16/PARENT_NORMALIZATION.json")),parentText=get(n.actual_scope.commit,n.actual_scope.path),parent=JSON.parse(parentText);
if(!["bytes","sha256","git_blob"].every(k=>H(parentText)[k]===n.actual_scope[k]))throw Error("Actual parent scope");
if(JSON.stringify(n.fields.map(x=>x.key))!==JSON.stringify(["status","source_commit","activation_base","root_control_review","independent_control_review"]))throw Error("Five normalization fields");
for(const f of n.fields){if(JSON.stringify(parent[f.key])!==JSON.stringify(f.before))throw Error("Normalization before "+f.key);parent[f.key]=f.after;}
if(JSON.stringify(parent,null,2)+"\n"!==bases["scope.json"])throw Error("Complete normalized parent");
process.stdout.write(JSON.stringify({status:"ROOT_CURRENT_RETRY_CONTROL_REPRODUCTION_PASS_NATIVE_PENDING",reversible_checks:reversible.passed,semantic_checks:semantic.passed,complete_current_bodies:bodies,unchanged_whole_bodies:literal,current_role_checks:roles,current_input_pin_checks:inputs,current_target_leaf_checks:targets,normalized_parent_scope:true,failed:0,native_processes:0,original_requests:0,opaque_body_reads:0},null,2)+"\n");
