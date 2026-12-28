import {execFileSync} from 'node:child_process';

function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}


function verify(delta,texts,H) {
 const checks=[],bases={};const J=x=>JSON.stringify(x),clone=x=>JSON.parse(J(x));
 function ck(name,b){checks.push({name,pass:!!b});if(!b)throw Error(name);}
 const pin=(s,p)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 const fmt=o=>JSON.stringify(o,null,2)+"\n";
 function edit(root,e,reverse){
  const path=e.path;let obj=root;
  for(const k of path.slice(0,-1))obj=obj[k];
  const key=path.at(-1),old=reverse?e.after:e.before,next=reverse?e.before:e.after;
  if(e.op==="replace"){ck("edit.replace."+path.join("."),J(obj[key])===J(old));obj[key]=clone(next);}
  else if(e.op==="splice"){const arr=path.length?obj[key]:root;ck("edit.splice."+path.join("."),J(arr.slice(e.index,e.index+old.length))===J(old));arr.splice(e.index,old.length,...clone(next));}
  else if(e.op==="order"){const target=path.length?obj[key]:root;ck("edit.order."+path.join("."),J(Object.keys(target))===J(old));const ordered=Object.fromEntries(next.map(k=>[k,target[k]]));if(path.length)obj[key]=ordered;else root=ordered;}
  else {
   const adding=(e.op==="add")!==reverse;
   if(adding){ck("edit.insert."+path.join("."),!Object.hasOwn(obj,key));const pairs=Object.entries(obj);pairs.splice(reverse?e.index:pairs.length,0,[key,clone(next)]);const ordered=Object.fromEntries(pairs);if(path.length===1)root=ordered;else {let parent=root;for(const k of path.slice(0,-2))parent=parent[k];parent[path.at(-2)]=ordered;}}
   else {ck("edit.remove."+path.join("."),J(obj[key])===J(old));delete obj[key];}
  }
  return root;
 }
 function applyJson(root,eds,rev){for(const e of rev?[...eds].reverse():eds)root=edit(root,e,rev);return root;}
 function frames(s,fs,rev){for(const f of rev?[...fs].reverse():fs){const a=rev?f.after:f.before,b=rev?f.before:f.after;ck("literal.frame.count",a.length>0&&s.split(a).length-1===f.count);s=s.split(a).join(b);}return s;}
 for(const p of delta.file_pairs){
  const now=texts[p.path];ck("current.pin."+p.path,pin(now,p.after_pin));let before;
  if(p.kind==="literal-text-frames"){before=frames(now,p.frames,true);ck("forward.exact."+p.path,frames(before,p.frames,false)===now);}
  else if(p.kind==="json-edits"){let b=applyJson(JSON.parse(now),p.edits,true);before=fmt(b);ck("forward.exact."+p.path,fmt(applyJson(clone(b),p.edits,false))===now);}
  else if(p.kind==="cache-relocate-append-and-order"){
   let obj=JSON.parse(now),ordered=obj.entries,combined=Array(ordered.length);
   ck("cache.permutation.complete",new Set(p.output_entry_permutation).size===ordered.length&&p.output_entry_permutation.every(i=>i>=0&&i<ordered.length));
   for(let i=0;i<ordered.length;i++)combined[p.output_entry_permutation[i]]=ordered[i];
   ck("cache.added.records.literal",J(combined.slice(p.baseline_entries))===J(p.added_entries));
   const old=combined.slice(0,p.baseline_entries).map(e=>{const x=clone(e);ck("cache.local.prefix",x.cache_path.startsWith(p.after_prefix+"/"));x.cache_path=p.before_prefix+x.cache_path.slice(p.after_prefix.length);return x;});
   delete obj.entries;obj=applyJson(obj,p.metadata_edits,true);
   const pairs=Object.entries(obj);pairs.splice(p.before_entries_key_index,0,["entries",old]);before=fmt(Object.fromEntries(pairs));
   let f=JSON.parse(before);delete f.entries;f=applyJson(f,p.metadata_edits,false);const all=old.map(e=>({...e,cache_path:p.after_prefix+e.cache_path.slice(p.before_prefix.length)})).concat(p.added_entries);const ents=p.output_entry_permutation.map(i=>all[i]);const fp=Object.entries(f);fp.splice(p.after_entries_key_index,0,["entries",ents]);ck("forward.exact."+p.path,fmt(Object.fromEntries(fp))===now);
  } else throw Error("Unknown pair "+p.kind);
  ck("baseline.pin."+p.path,pin(before,p.before));bases[p.path]=before;
 }
 const ar=delta.added_restorer,now=texts[ar.path];ck("restorer.current.pin",pin(now,ar.current_pin));const before=frames(now,ar.frames,true);ck("restorer.baseline.pin",pin(before,ar.derived_from));ck("restorer.forward.exact",frames(before,ar.frames,false)===now);bases[ar.path]=before;
 return {checks,bases,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}

function semantics(texts,bases,delta,bindings,contract,boundContract,boundReady,H){
 const checks=[];const J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b);function ck(name,b){checks.push({name,pass:!!b});if(!b)throw Error(name);}
 const pin=(s,p)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 function blocks(s,indent=""){const re=new RegExp("^"+indent+"(?:def|class) ([A-Za-z0-9_]+)","gm");const m=[...s.matchAll(re)],out={};for(let i=0;i<m.length;i++)out[m[i][1]]=s.slice(m[i].index,i+1<m.length?m[i+1].index:s.length);return out;}
 const curr=texts["prepare_next_history_gate.py"],old=bases["prepare_next_history_gate.py"],cb=blocks(curr),ob=blocks(old);
 ck("controller.blocks.complete",Object.keys(cb).length===28&&eq(Object.keys(cb),Object.keys(ob)));
 for(const x of bindings.controller){ck("block.before."+x.name,pin(ob[x.name],x.before));ck("block.after."+x.name,pin(cb[x.name],x.after));ck("block.literal."+x.name,x.literal===(cb[x.name]===ob[x.name]));}
 const cm=blocks(cb.NativeGate,"    "),om=blocks(ob.NativeGate,"    ");
 ck("native.methods.complete",Object.keys(cm).length===7&&eq(Object.keys(cm),Object.keys(om)));
 for(const x of bindings.native_methods){ck("method.before."+x.name,pin(om[x.name],x.before));ck("method.after."+x.name,pin(cm[x.name],x.after));ck("method.literal."+x.name,x.literal===(cm[x.name]===om[x.name]));}
 ck("native.stage.5290.literal",cm.stage===om.stage&&H(cm.stage).bytes===5290);
 const nr=blocks(texts["restore_received_native119_three.py"]),br=blocks(bases["restore_received_native119_three.py"]);
 for(const x of bindings.restorer_utility_bindings)ck("restorer.utility."+x.name,nr[x.name]===br[x.name]&&pin(nr[x.name],x.after)&&pin(br[x.name],x.before));
 const cr=blocks(texts["git_origin_cache.py"]),or=blocks(bases["git_origin_cache.py"]);ck("reader.callables.literal",eq(Object.keys(cr),Object.keys(or))&&Object.keys(cr).every(k=>cr[k]===or[k]));
 ck("counts.literal.blocks",bindings.controller.filter(x=>x.literal).length===23&&bindings.native_methods.filter(x=>x.literal).length===5);
 for(const a of delta.append_derivations){ck("append.old."+a.label,old.includes(a.baseline)&&pin(a.baseline,a.baseline_pin));ck("append.new."+a.label,curr.includes(a.current)&&pin(a.current,a.current_pin));}
 const scope=JSON.parse(texts["scope.json"]),project=JSON.parse(texts["PROJECT_CLOSURE.json"]);
 ck("inactive.scope",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 ck("fixed.cohort",scope.targets.length===2&&scope.targets.reduce((n,x)=>n+x.endpoints.length,0)===3&&project.old_module_count===122&&project.new_module_count===2&&project.new_native_stages===6);
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x; const td=JSON.stringify(sort(scope.targets)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));ck("fixed.descriptor",H(td).sha256===contract.target_descriptor_sha256);
 ck("project124",project.project_order.length===124&&new Set(project.project_order).size===124);
 const bc=JSON.parse(JSON.stringify(boundContract));ck("identity.actual",bc.reviewed_commit==="2e41cd746530afd284d926065223b7e140f4f080"&&bc.source_identity_binding_pending===false);bc.reviewed_commit=null;bc.source_identity_binding_pending=true;ck("identity.only.contract",eq(bc,contract));
 ck("no.opaq.body.allowed",delta.file_pairs[19].opaque_body_reads===0);
 ck("all.rolepaths.current",Object.values(contract.roles).every(p=>p.path.startsWith(delta.current_prefix+"/")));
 ck("stage.strict.flags",["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"].every(x=>curr.includes(x)));
 const wf=texts["research-serotine95-next-history.yml.txt"];
 ck("native.onecore.limits",wf.includes("taskset")&&wf.includes("ulimit -v 8388608")&&wf.includes("timeout --signal=TERM --kill-after=10s 1200")&&wf.includes('LEAN_NUM_THREADS: "1"'));
 ck("restorer.caps",texts["restore_received_native119_three.py"].includes("MAX_OBJECT_BYTES = 3289816")&&texts["restore_received_native119_three.py"].includes("MAX_METADATA_BYTES = 1048576")&&texts["restore_received_native119_three.py"].includes("MAX_TOTAL_BYTES = 16777216"));
 return {checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
const CORE="2e41cd746530afd284d926065223b7e140f4f080",BOUND="9b062433995f5facd3118e1909a7371e52c49ad5",PREFIX="research/checkpoints/actual196-next-two-history-union122-native-preparation";
const get=(commit,path)=>execFileSync('git',['show',commit+':'+path],{encoding:'utf8',maxBuffer:16*1024*1024});
const delta=JSON.parse(get(CORE,PREFIX+'/CONTROL_DELTA.json')),texts={};
for(const p of delta.file_pairs)texts[p.path]=get(CORE,PREFIX+'/'+p.path);
texts[delta.added_restorer.path]=get(CORE,PREFIX+'/'+delta.added_restorer.path);
const reversible=verify(delta,texts,H),contract=JSON.parse(texts['CONTROL_REVIEW_CONTRACT.json']);
const functions=JSON.parse(texts['FUNCTION_BINDINGS.json']);
const semantic=semantics(texts,reversible.bases,delta,functions,contract,JSON.parse(get(BOUND,PREFIX+'/CONTROL_REVIEW_CONTRACT.json')),JSON.parse(get(BOUND,PREFIX+'/READINESS.json')),H);
const roles=[];for(const[role,p]of Object.entries(contract.roles)){const sha=execFileSync('git',['rev-parse',CORE+':'+p.path],{encoding:'utf8'}).trim();if(sha!==p.git_blob)throw Error('Actual role '+role);roles.push(role);}
const result={status:'ROOT_CONTROL_REPRODUCTION_PASS_NATIVE_PENDING',reversible_checks:reversible.passed,semantic_checks:semantic.passed,role_checks:roles.length,failed:0,native_processes:0,original_requests:0};
process.stdout.write(JSON.stringify(result,null,2)+'\n');
