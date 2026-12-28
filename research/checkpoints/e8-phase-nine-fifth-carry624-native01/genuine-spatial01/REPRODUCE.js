async function reproduceFifthNativePeer(index,readOrdinaryText) {
 const mem={},load=k=>mem[k],cache=new Map(),verified=new Map(),forbidden=new Set(index.forbidden_body_or_local_gets);
 async function raw(p){if(forbidden.has(p.git_blob))throw Error("Forbidden opaque/local identity");if(!cache.has(p.git_blob))cache.set(p.git_blob,await readOrdinaryText(p.git_blob));return cache.get(p.git_blob);}
 const htext=await raw(index.utilities.utf8_sha256);mem.RootRecoveryUtilitiesSource=htext;mem.n2_HSource=htext;const H=eval(htext);
 const gtext=await raw(index.utilities.git_integrity);mem.n2_GSource=gtext;const G=eval(gtext);
 const equal=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 async function read(p){const text=await raw(p);if(!verified.has(p.git_blob))verified.set(p.git_blob,G.textPin(text));if(!equal(verified.get(p.git_blob),p))throw Error("Full ordinary pin mismatch "+p.git_blob);let value;try{value=JSON.parse(text);}catch{}return{pin:p,text,value};}
 await read(index.utilities.utf8_sha256);await read(index.utilities.git_integrity);
 const packet=await read(index.packet);mem.fifthpeer_packet=packet;
 const files={};for(const x of index.files)files[x.role]={...(await read(x.pin)),path:x.path,role:x.role};
 const author={};for(const [k,p]of Object.entries(index.author))author[k]=await read(p);
 const manifest=author.manifest.value;
 for(const x of manifest.files)await read(x.pin);
 const programs={};for(const [k,p]of Object.entries(index.programs))programs[k]=(await read(p)).text;
 const evidence={};for(const [k,p]of Object.entries(index.evidence))evidence[k]=(await read(p)).value;
 const trees=new Map();for(const n of evidence.candidate.nodes)for(const t of [n.before,n.after])if(t.sha)trees.set(t.sha,t);
 const getTree=async id=>{const t=trees.get(id);if(!t||t.truncated||G.treeHash(t.tree)!==id)throw Error("Absent/noncanonical saved node "+id);return t;};
 const candidate=evidence.candidate;
 if(!programs.core.startsWith("export function verifyFifthNativeCore("))throw Error("Unexpected core module declaration");
 const core=eval("("+programs.core.slice(7)+")")({packet:packet.value,files},G.textPin);
 const whole=await eval("("+programs.candidate+")")(packet.value,candidate.candidate,candidate.parent,candidate.baseline,getTree);
 const checkout=eval("("+programs.checkout+")")(packet.value,files,evidence.checkout,G.treeHash);
 const blobs=Object.fromEntries([...cache].map(([k,text])=>[k,{text}]));
 const I={manifest,manifest_pin:author.manifest.pin,custody:author.custody.value,author:author.author.value,whole:author.whole.value,handoff:author.handoff.value,packet:packet.value,packet_pin:packet.pin,blobs,readbacks:evidence.author_readbacks.files,current:{commit:candidate.candidate,parent:candidate.parent,nodes:candidate.nodes},authority_pins:{author:author.author.pin,whole:author.whole.pin,whole_checks:author.whole_checks.pin,static_checks:files.static_checks.pin},static_checks:files.static_checks.value,whole_checks:author.whole_checks.value,checkout:evidence.checkout,actual_admission_pin:files.source_root_admission.pin,recovery:JSON.parse(cache.get(author.handoff.value.reset_recovery.git_blob)),publication:evidence.author_closure};
 const custody=eval("("+programs.custody+")")(I,G.textPin,G.treeHash);
 const groups={source_control:core,candidate:whole,checkout,author_custody:custody};
 const summary=Object.fromEntries(Object.entries(groups).map(([k,v])=>[k,{checks:v.checks.length,passed:v.checks.filter(x=>x.pass).length,failed:v.checks.filter(x=>!x.pass).length}]));
 for(const [k,v]of Object.entries(summary))if(v.checks!==index.expected_counts[k]||v.failed)throw Error("Reproduction failure "+k);
 return{schema:"e8-fifth-native01-independent-offline-reproduction-v1",status:"PASS",candidate:index.subject.candidate,groups:summary,total:Object.values(summary).reduce((n,v)=>n+v.checks,0),original_requests:0,opaque_body_reads:0,local_source_gets:0,compiler:0,refs:0,runtime:0};
}
