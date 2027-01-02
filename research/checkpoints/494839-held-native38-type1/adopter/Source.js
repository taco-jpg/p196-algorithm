/* Pure current-byte observer. No network, compiler, provider, native process, activation or ref action. */
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}


const EXPECTED_HELD38_ADOPTION_BINDINGS={"git_blob":"c4d5ca29e6825979566b4b09512180b08b627b73","bytes":7905,"sha256":"86edbcaacd8f4518535249709d37e686fcb1f11acdb8c6d2b94e239eda731671"};
function checkHeldNative38Type1AdoptionInputs(input){
 const checks=[],D=input&&input.documents,docs={};
 const require=(pass,label)=>{checks.push({label,pass:!!pass});if(!pass)throw Error(label);};
 const exact=(a,b,label)=>require(equal(a,b),label);
 const copy=v=>JSON.parse(JSON.stringify(v));
 const wrap=v=>{const raw=JSON.stringify(v,null,2)+"\n";return{raw,pin:textPin(raw)};};
 const select=(v,path)=>path.reduce((x,k)=>{require(x!==null&&x!==undefined&&Object.prototype.hasOwnProperty.call(x,k),"Existing exact selector "+path.join("."));return x[k];},v);
 const read=(key,pin,asRaw=false)=>{const w=D[key];require(w&&typeof w.raw==="string","Whole UTF8 document "+key);exact(textPin(w.raw),w.pin,"Whole bytes "+key);if(pin)exact(w.pin,pin,"Exact frozen input "+key);return asRaw?w.raw:JSON.parse(w.raw);};
 require(input&&input.schema==="P196_HELD_NATIVE38_TYPE1_ADOPTION_INPUT_V1"&&D,"Exact data-only input");
 const B=read("bindings",EXPECTED_HELD38_ADOPTION_BINDINGS);
 exact(B.schema,"P196_HELD_NATIVE38_TYPE1_ADOPTION_BINDINGS_V1","Binding schema");
 exact(B.status,"FINAL_BOUND_ACTUAL_OBSERVATION_PENDING_ROOT_ADOPTION","Actual bound adoption prerequisite");
 exact(Object.keys(D).sort(),["bindings",...Object.keys(B.documents)].sort(),"Complete exact input role set");
 for(const[k,pin]of Object.entries(B.documents))docs[k]=read(k,pin,B.raw_document_roles.includes(k));
 const m=docs.manifest,p=docs.observer_plan,o=docs.observation,prior=docs.prior_providers,cur=docs.prior_consumption,pa=docs.prior_adoption,rat=docs.prior_ratification;
 exact(m.current_authority.providers,D.prior_providers.pin,"Current provider authority");
 exact(m.current_authority.consumption,D.prior_consumption.pin,"Current source ledger authority");
 exact(m.current_authority.adoption,D.prior_adoption.pin,"Current Native38 adoption");
 exact(m.current_authority.ratification,D.prior_ratification.pin,"Current Native38 ratification");
 exact([prior.schema,prior.status,prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],["P196_ACTUAL203_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE38_PARTITION_ADOPTED",203,203,113548136],"Actual203 whole provider authority");
 exact(prior.adoption,D.prior_adoption.pin,"Provider table adoption link");exact(prior.current1146,D.prior_consumption.pin,"Provider table unchanged current1146 link");
 exact(prior.providers.reduce((n,x)=>n+x.object.bytes,0),113548136,"Whole original203 object total");exact(new Set(prior.providers.map(x=>x.module)).size,203,"Original203 unique modules");
 exact([cur.schema,cur.status,cur.count,cur.excluded_source_ids.length],["P196_CURRENT_ORIGINAL1146_CONSUMPTION_V1","ROOT_ADOPTED_CURRENT_EXACT1146",1146,1146],"Exact unchanged source ledger");
 exact(new Set(cur.excluded_source_ids).size,1146,"Original source identities unique");exact(cur.native38_adoption,D.prior_adoption.pin,"Consumption Native38 adoption link");
 exact([pa.schema,pa.status],["P196_FINITE196_NATIVE38_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE38_PARTITION"],"Prior actual complete adoption");
 exact([pa.original_provider_count,pa.provider_count_after_admission,pa.source_and_type_admissions.map(x=>x.index),pa.held_source_objects.map(x=>x.index)],[198,203,[2,3,5,6,7],[0,1]],"Original five admitted and two held disposition");
 exact(prior.providers.slice(198),pa.source_and_type_admissions,"Exact five prior admissions already qualified");
 exact([rat.schema,rat.status],["P196_NATIVE38_ROOT_RATIFICATION_V1","ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS"],"Actual prior Root ratification");
 exact(rat.actual_authority,{adoption:D.prior_adoption.pin,current:D.prior_consumption.pin,providers:D.prior_providers.pin},"Exact prior Root ratified authority tuple");
 exact(rat.admitted,pa.source_and_type_admissions,"Prior admitted rows retained");exact(rat.held_source_objects,pa.held_source_objects,"Prior held rows retained");
 exact(rat.execution,{publisher:1,native:1,source:9,imported_type:7,original_job_log:1,observer_invocations:1,observer_completions:1,valid_observations:1,data_adopter:1},"Original38 execution retained literally");
 exact(prior.binary_full_readback.native38,m.original_authority.complete_member_readback,"Original held-object whole binary custody");
 exact(m.original_authority.adoption,D.prior_adoption.pin,"Original held authority is current38 adoption");
 exact([m.subjects.length,m.counts.new_sources,m.counts.source_consumption_delta,m.counts.public_types,m.counts.ordered_audits],[2,0,0,2,2],"Exact two held corrected-type scope");


 const entry=docs.observer_entry,receipt=docs.observer_receipt,peer=docs.observer_peer,oi=docs.observer_input;
 exact(p.status,"BOUND_ORIGINAL_TYPE_ONLY_EVIDENCE_PENDING_REVIEWED_OBSERVATION","Observer genuinely bound");
 exact(p.manifest,m,"Observer complete manifest");exact(p.frozen.manifest,D.manifest.pin,"Frozen manifest identity");
 exact(p.expected_inventory,D.inventory.pin,"Exact current inventory");exact(p.complete_member_readback,D.member_readback.pin,"Whole member readback identity");
 exact(entry.source,D.observer_source.pin,"Actual observer source");exact(entry.plan,D.observer_plan.pin,"Actual observer plan");exact(entry.input,D.observer_input.pin,"Actual observer input");
 exact(entry.peer,D.observer_peer.pin,"Actual distinct observer peer");exact(entry.readback,D.member_readback.pin,"Entry whole readback");exact(entry.custody,D.custody.pin,"Entry exact custody");
 exact([entry.schema,entry.status,entry.observer_invocations_authorized,entry.source_compiler_invocations,entry.type_compiler_invocations,entry.original_endpoints,entry.provider_union_authorized],["P196_ROOT_HELD_NATIVE38_TYPE1_OBSERVER_ENTRY_V1","ROOT_RELEASED_SOLE_ORIGINAL_OBSERVATION",1,0,0,0,false],"Actual read-only entry boundary");
 exact([peer.schema,peer.status],B.observer_peer_schema_status,"Exact actual distinct peer schema/status");exact(peer.source,D.observer_source.pin,"Peer source");exact(peer.plan,D.observer_plan.pin,"Peer plan");exact(peer.input,D.observer_input.pin,"Peer input");exact(peer.findings,[],"Peer no findings");
 exact(receipt.entry,D.observer_entry.pin,"Receipt actual entry");exact(receipt.peer,D.observer_peer.pin,"Receipt distinct peer");exact(receipt.result,D.observation.pin,"Receipt actual observation");
 exact([receipt.schema,receipt.status,receipt.observer_invocations,receipt.read_member_count,receipt.comparisons,receipt.findings],["P196_ROOT_HELD_NATIVE38_TYPE1_OBSERVER_RECEIPT_V1","VERIFIED_COMPLETE_TYPE_ONLY_PARTITION_WITH_ADMISSION_CANDIDATES",1,27,448,[]],"One complete actual observation");
 exact([receipt.source_consumption_delta,receipt.provider_union_performed,receipt.native_invocations,receipt.original_endpoint_requests],[0,false,0,0],"Receipt no mutation or replay");
 exact([o.schema,o.status,o.comparisons,o.findings,o.all_current_members_read,o.current_member_count,o.complete_partition],["P196_HELD_NATIVE38_TYPE1_OBSERVATION_V1","VERIFIED_COMPLETE_TYPE_ONLY_PARTITION_WITH_ADMISSION_CANDIDATES",448,[],true,27,true],"Exact complete actual partition");
 require(o.checks.length===448&&o.checks.every(x=>x.pass===true),"Every actual observer comparison passed");
 exact(o.plan,D.observer_plan.pin,"Observation plan");exact(o.current_authority,m.current_authority,"Observation current authority");exact(o.original_source_authority,m.original_authority,"Separate original source authority");
 exact(o.type_origin,B.type_origin,"Actual distinct corrected-type origin");exact([o.run_id,o.job_id,o.head],[B.type_origin.run_id,B.type_origin.job_id,B.type_origin.head],"Observed run/job/head");
 exact(o.counts,{selected_held_sources:2,actual_source_entries:0,actual_type_entries:2,complete_type_receipts:2,admission_candidates:2,full_public_types:2,ordered_audits:2,rejected:0,uninvoked:0,unresolved:0,source_consumption_delta:0,current_excluded_source_count:1146},"Exact measured two-pass partition");
 exact([o.uninvoked,o.rejected,o.unresolved,o.completed_candidate_evidence],[[],[],[],[]],"No incomplete or unentered candidate");
 exact([o.source_consumption_delta,o.provider_union_performed],[0,false],"Observer did not adopt or consume");
 exact(o.execution,{actual_native_or_provider_execution_by_verifier:0,original_endpoint_requests:0,refs:0},"Pure observation execution");
 exact(o.type_dispositions.map(x=>[x.index,x.status,x.type_invocations,x.admission_candidate,x.source_consumption_delta]),[[0,"HELD_SOURCE_AND_CORRECTED_TYPE_PASS_CANDIDATE",1,true,0],[1,"HELD_SOURCE_AND_CORRECTED_TYPE_PASS_CANDIDATE",1,true,0]],"Both final type dispositions");
 exact(receipt.qualification_candidates,o.qualification_candidates.map(({index,module,source,object,driver})=>({index,module,source,object,driver})),"Actual receipt candidate identities");
 exact(oi.schema,"P196_HELD_NATIVE38_TYPE1_OBSERVER_INPUT_V1","Current observer input schema");
 exact(Object.keys(oi.documents).sort(),["activation","custody","inventory","jobs","member_readback","result","run"],"Exact seven input documents");
 for(const k of Object.keys(oi.documents)){exact(oi.documents[k],{raw:D[k].raw,pin:D[k].pin},"Whole original observer input wrapper "+k);exact(o.documents[k],D[k].pin,"Observation document "+k);exact(p.actual_origin_binding.documents[k],D[k].pin,"Bound original document "+k);}


 const rb=docs.member_readback,inv=docs.inventory,cust=docs.custody,pathRB=docs.physical_path_readback;
 exact([rb.schema,rb.status,rb.file_count,rb.unique_blob_count,rb.total_bytes,rb.text_file_count,rb.binary_file_count,rb.original_endpoint_replays],["P196_HELD_NATIVE38_TYPE1_COMPLETE_CURRENT_MEMBER_READBACK_V1","ALL_CURRENT_MEMBERS_BYTE_EXACT",27,26,418366,25,2,0],"Complete original27 whole-byte custody");
 exact(rb.inventory,D.inventory.pin,"Readback inventory");exact(rb.physical_commit,B.physical_checkpoint.commit,"Readback physical commit");exact(rb.physical_path_readback,D.physical_path_readback.pin,"Readback physical paths");
 exact(rb.files.map(({path,pin})=>({path,pin})),inv.files,"Every original member inventory row");
 require(rb.files.every(x=>equal(x.actual,x.pin)),"Every complete text/binary member matched bytes");
 exact([inv.file_count,inv.unique_blob_count,inv.total_bytes],[27,26,418366],"Inventory counts");
 exact(new Set(inv.files.map(x=>x.path)).size,27,"All original member paths unique");
 exact(inv.files.reduce((n,x)=>n+x.pin.bytes,0),418366,"Original member byte total");
 exact([pathRB.status,pathRB.mismatches],["ALL_PATHS_MATCH",0],"Physical checkpoint all paths exact");
 exact([cust.schema,cust.status,cust.complete_current_member_access,cust.original_log_requests,cust.source_compiler_invocations,cust.type_compiler_invocations,cust.prior_provider_compiler_invocations,cust.source_consumption_delta,cust.observer_invocations,cust.adopter_invocations],["P196_HELD_NATIVE38_TYPE1_ROOT_CUSTODY_V1","ROOT_AUTHENTICATED_CURRENT_TYPE_ONLY_EVIDENCE",true,1,0,2,0,0,0,0],"Pre-observation original custody counts retained");
 exact(cust.physical_checkpoint,B.physical_checkpoint,"Exact physical checkpoint");exact(cust.physical_readback,D.physical_path_readback.pin,"Custody physical readback");exact(cust.member_readback,D.member_readback.pin,"Custody whole member readback");
 exact(Object.keys(cust.documents).sort(),["activation","inventory","jobs","result","run"],"Exact original five-document custody schema");
 for(const k of Object.keys(cust.documents))exact(cust.documents[k],D[k].pin,"Original custody document "+k);
 exact(cust.result_record,{pin:D.result.pin,result:docs.result},"Whole original result record");
 exact(cust.original_job_log,p.actual_origin_binding.original_log,"Sole saved original log");exact(cust.original_job_log_receipt,p.actual_origin_binding.original_log_receipt,"Sole original log receipt");
 exact([cust.run_id,cust.job_id,cust.head,cust.stage],[B.type_origin.run_id,B.type_origin.job_id,B.type_origin.head,B.type_origin.stage],"Custody actual origin");
 exact([docs.result.schema,docs.result.status,docs.result.native_exit_code,docs.result.members],["P196_HELD_NATIVE38_TYPE1_RESULT_V1","PASS",0,27],"Original actual type-only result");
 exact(docs.result.inventory,D.inventory.pin,"Original result inventory");exact(docs.result.manifest,D.manifest.pin,"Result manifest");exact(docs.result.controller,p.frozen.controller,"Result controller");exact(docs.result.raw_tree,inv.raw_tree,"Result original raw tree");
 exact([docs.run.id,docs.run.head_sha,docs.run.run_attempt,docs.run.run_number,docs.run.status,docs.run.conclusion],[B.type_origin.run_id,B.type_origin.head,1,1,"completed","success"],"Complete original run identity and outcome");
 const jobs=docs.jobs.jobs.filter(x=>x.id===B.type_origin.job_id);exact(jobs.length,1,"One exact original job");
 exact([jobs[0].name,jobs[0].status,jobs[0].conclusion],["preserve-original-bytes","completed","success"],"Exact terminal type-only job");
 exact(docs.activation,p.original_activation,"Whole published activation");
 exact(docs.contract.subjects,m.subjects,"Full reviewed held subject contract");exact(docs.contract.current_authority,m.current_authority,"Contract current authority");exact(docs.contract.original_authority,m.original_authority,"Contract source provenance");
 exact(m.contract,D.contract.pin,"Exact contract pin");exact(m.dependencies,D.dependencies.pin,"Exact dependency pin");
 exact([docs.dependencies.count,docs.dependencies.object_bytes,docs.dependencies.providers.length],[42,38886464,42],"Exact copied dependency cone");
 for(const x of docs.dependencies.providers){const old=prior.providers.find(y=>y.module===x.module);require(!!old,"Every dependency already qualified "+x.module);exact(x.original_qualification,old,"Whole copied dependency scope "+x.module);exact(prior.providers[x.provider_index],old,"Exact qualified dependency index "+x.module);exact([x.module,x.source,x.object,x.imports],[old.module,old.source,old.object,old.imports],"Exact copied dependency projection "+x.module);}
 const memberPin=path=>{const x=inv.files.find(x=>x.path===path);require(!!x,"Original member exists "+path);return x.pin;};


 const candidates=o.qualification_candidates;
 exact(candidates.length,2,"Exactly two complete candidates");
 for(let i=0;i<2;i++){
  const s=m.subjects[i],c=candidates[i],held=pa.held_source_objects.find(x=>x.index===i),tr=docs["type_receipt_"+i],q=docs["qualified_type_receipt_"+i],mount=docs["held_mount_"+i];
  exact(c.index,i,"Candidate ordered index "+i);exact(c.module,s.module,"Candidate module "+i);exact(c.source,s.source,"Literal original source "+i);exact(c.object,s.held_object,"Literal held source object "+i);
  exact(c.driver,s.corrected_driver,"Corrected complete driver "+i);exact(c.original_source_API,s.original_source_API,"Original source API retained "+i);exact(c.original_source_peer,s.original_source_peer,"Original full source peer retained "+i);
  exact(c.status,"ACTUAL_ORIGINAL_SOURCE_AND_SEPARATE_CORRECTED_TYPES_PASS","Dual provenance status "+i);
  exact(c.original_run,m.original_authority.origin,"Original source origin "+i);exact(c.imported_type_original_run,B.type_origin,"New type origin "+i);
  exact(c.source_authority,m.original_authority,"Separate full source authority "+i);exact(c.current_authority,m.current_authority,"Current prior provider authority "+i);
  exact(c.corrected_type_contract,{contract:D.contract.pin,manifest:D.manifest.pin,subject_index:i,driver_repair_peer:s.driver_repair_peer,driver_inverse:s.driver_inverse,complete_public_type:s.complete_public_type},"Exact distinct corrected type contract "+i);
  exact([c.public_types,c.structure_fields,c.source_consumption_delta,c.source_recompilations,c.provider_recompilations,c.old_failed_driver_credit],[1,0,0,0,0,0],"Full type and zero replay limits "+i);
  exact(c.current_member_readback,D.member_readback.pin,"Candidate full type-object readback "+i);
  exact([c.ordered_source_audits,c.ordered_type_audits],[s.original_target.audits,s.corrected_type_descriptor.audits],"Exact full ordered audits "+i);
  exact(c.printed_source_axioms,held.printed_source_axioms,"Actual original source axiom audit "+i);
  for(const [name,rows] of [["source",c.printed_source_axioms],["type",c.printed_type_axioms]]){
   exact(rows.map(x=>x.declaration),c.ordered_type_audits,"Complete "+name+" audit names "+i);
   require(rows.every(x=>Array.isArray(x.axioms)&&x.axioms.every(a=>m.proof_gate.allowed_axioms.includes(a))),"Only permitted "+name+" axioms "+i);
  }
  exact([held.source,held.object,held.driver,held.admitted,held.source_consumed,held.source_replay_authorized],[s.source,s.held_object,s.original_driver,false,true,false],"Original held failure history retained "+i);
  exact(held,s.complete_held_record,"Complete original held record "+i);exact(pa.selected_source_evidence.find(x=>x.index===i),s.complete_subject_evidence,"Whole original subject evidence "+i);
  exact([c.original_source_receipt,c.original_failed_type_receipt,c.original_qualified_rejection],[held.source_receipt,held.type_receipt,held.qualified_receipt],"Original source and failed-type receipt pins "+i);
  exact(c.original_object_member,s.complete_subject_evidence.original_object,"Literal historical unadmitted object marker "+i);
  require(!prior.providers.some(x=>x.module===c.module||x.source.git_blob===c.source.git_blob),"Held module outside prior203 "+i);
  require(cur.excluded_source_ids.includes(c.source.git_blob),"Original source already consumed; do not append ledger "+i);
  exact(c.imports,s.original_target.imports,"Literal source imports "+i);
  for(const dep of c.imports)require(prior.providers.some(x=>x.module===dep),"Every direct parent already qualified "+dep);
  exact(D["driver_"+i].pin,s.corrected_driver,"Whole corrected driver bytes "+i);exact(D["old_driver_"+i].pin,s.original_driver,"Whole historical rejected driver "+i);
  exact(docs["driver_"+i],docs["old_driver_"+i].replace("open Agent107.FoldedTransducer\n","open Agent107.FoldedTransducer\nopen P196.OriginalForwardImage\n"),"Only reviewed namespace opening "+i);
  require(docs["driver_"+i].includes(s.complete_public_type.complete_imported_example),"Full public type example remains present "+i);
  exact([tr.schema,tr.status,tr.exit_code,tr.public_type_count,tr.structure_field_count,tr.original_subject_proof_recompilations,tr.accepted_provider_source_invocations,tr.separate_official_object_checker],["P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1","PASS",0,1,0,0,0,false],"Actual corrected full type PASS "+i);
  exact(tr.source,s.corrected_driver,"Actual compiled driver "+i);exact(tr.printed_axioms,c.printed_type_axioms,"Actual imported type axiom result "+i);exact(tr.limits,m.limits,"Literal resource limits "+i);
  exact(tr.command,["/home/runner/work/_temp/native311-runtime-"+B.type_origin.run_id+"/lean-4.19.0-linux/bin/lean","-j","1","-o","/home/runner/work/_temp/p196-held-native38-type1-"+B.type_origin.run_id+"/held_"+i+"_public_types/Audit.olean",s.corrected_type_descriptor.relative_source],"Exact official type command and numeric runtime "+i);


  exact(c.corrected_type_receipt,D["type_receipt_"+i].pin,"Actual corrected type receipt pin "+i);exact(c.qualified_type_receipt,D["qualified_type_receipt_"+i].pin,"Actual final qualification receipt pin "+i);exact(c.held_mount,D["held_mount_"+i].pin,"Actual isolated mount pin "+i);
  exact([q.schema,q.status,q.admission_candidate,q.admitted_by_runner,q.held_source_object_unchanged,q.qualified_dependency_objects_unchanged,q.source_compiler_invocations,q.imported_type_compiler_invocations,q.provider_compiler_invocations,q.source_consumption_delta,q.automatic_retry_allowed,q.old_original_endpoint_requests],["P196_HELD_NATIVE38_TYPE1_QUALIFIED_RECEIPT_V1","HELD_SOURCE_AND_CORRECTED_TYPE_PASS_CANDIDATE",true,false,true,true,0,1,0,0,false,0],"Original final unchanged-object qualification "+i);
  exact(q.subject,s,"Whole reviewed subject retained in final receipt "+i);exact(q.manifest,D.manifest.pin,"Qualified manifest "+i);exact(q.imported_type_audit,tr,"Whole actual corrected type receipt in final qualification "+i);
  exact(q.original_authority,m.original_authority,"Qualified original source authority "+i);exact(q.source_provenance,m.original_authority.origin,"Qualified original source run "+i);
  const {job_id,...typeWithoutJob}=B.type_origin;exact(q.fresh_type_provenance,typeWithoutJob,"Native type provenance exact schema "+i);
  exact(q.type_object,c.corrected_type_object_member.pin,"Actual complete type object "+i);require(q.type_object.bytes>0,"Nonempty actual type object "+i);
  exact([mount.index,mount.module,mount.source,mount.object,mount.corrected_driver,mount.qualified_provider,mount.exposed_to_unrelated_fresh_sources,mount.source_compiler_invocations,mount.source_consumption_delta],[i,s.module,s.source,s.held_object,s.corrected_driver,false,false,0,0],"Original isolated held mount "+i);
  exact(mount.original_authority,m.original_authority,"Isolated original source authority "+i);
  for(const [path,pin] of [["held_"+i+"/HELD_SOURCE.lean.txt",c.source],["held_"+i+"/MOUNTED_HELD.json",c.held_mount],["held_"+i+"/QUALIFIED_TYPE_RECEIPT.json",c.qualified_type_receipt],["held_"+i+"_public_types/AUDIT.lean.txt",c.driver],["held_"+i+"_public_types/AUDIT_ENTRY.json",c.corrected_type_entry],["held_"+i+"_public_types/RECEIPT.json",c.corrected_type_receipt],["held_"+i+"_public_types/STDOUT.txt",c.corrected_type_stdout],["held_"+i+"_public_types/STDERR.txt",c.corrected_type_stderr],[c.corrected_type_object_member.path,c.corrected_type_object_member.pin]])exact(memberPin(path),pin,"Whole original inventory provenance "+path);
  exact([tr.stdout,tr.stderr],[c.corrected_type_stdout,c.corrected_type_stderr],"Actual complete type streams "+i);
 }
 exact(candidates.map(x=>x.object.bytes).reduce((a,b)=>a+b,0),2528296,"Exactly two previously held object bytes");
 require(new Set([...prior.providers,...candidates].map(x=>x.module)).size===205,"Disjoint original203 and two held modules");
 exact([B.expected.provider_count,B.expected.source_consumption_count,B.expected.new_source_consumptions,B.expected.total_object_bytes],[205,1146,0,116076432],"Measured output count contract");
 return{schema:"P196_HELD_NATIVE38_TYPE1_ADOPTION_PREFLIGHT_V1",status:"ALL_BOUND_ACTUAL_INPUTS_VALIDATED_NO_ADOPTION",comparisons:checks.length,findings:[],checks,documents:docs,bindings:B};
}

/* Root alone invokes this pure data builder after distinct source review.
   The validation function above is separately callable without constructing adoption documents. */
function buildHeldNative38Type1Adoption(input){
 const verified=checkHeldNative38Type1AdoptionInputs(input),d=verified.documents,D=input.documents,B=verified.bindings;
 const clone=x=>JSON.parse(JSON.stringify(x));
 const pack=x=>{const raw=JSON.stringify(x,null,2)+"\n";return{raw,pin:textPin(raw)};};
 const must=(x,label)=>{if(!x)throw Error(label);};
 const prior=d.prior_providers,current=d.prior_consumption,o=d.observation;
 const admitted=clone(o.qualification_candidates);
 const rows=clone(prior.providers).concat(admitted);
 must(equal(rows.slice(0,203),prior.providers),"First203 complete provider rows remain literal");
 must(equal(rows.slice(203),o.qualification_candidates),"Only the two complete actual observer candidates are appended");
 must(rows.length===205&&new Set(rows.map(x=>x.module)).size===205,"Exact disjoint205 provider union");
 must(rows.reduce((n,x)=>n+x.object.bytes,0)===116076432,"Exact existing source-object byte total");
 const histories={};
 for(const [key,value]of Object.entries(d.prior_adoption))if(key.endsWith("_history"))histories[key]=clone(value);
 const dualProvenance=admitted.map(x=>({module:x.module,source:x.source,object:x.object,
   original_source_API:x.original_source_API,original_source_peer:x.original_source_peer,
   original_source_run:x.original_run,original_source_receipt:x.original_source_receipt,
   original_failed_type_receipt:x.original_failed_type_receipt,
   corrected_driver:x.driver,corrected_type_contract:x.corrected_type_contract,
   corrected_type_run:x.imported_type_original_run,corrected_type_receipt:x.corrected_type_receipt,
   source_consumption_delta:0,source_recompilations:0,old_failed_driver_credit:0}));
 const adoption={
   schema:"P196_HELD_NATIVE38_TYPE1_ROOT_ADOPTION_V1",
   status:"VERIFIED_COMPLETE_HELD_SOURCE_AND_CORRECTED_TYPE_UNION",
   prior_actual203:D.prior_providers.pin,prior_current1146:D.prior_consumption.pin,
   prior_adoption:D.prior_adoption.pin,prior_ratification:D.prior_ratification.pin,
   manifest:D.manifest.pin,contract:D.contract.pin,dependencies:D.dependencies.pin,
   observer:D.observer_source.pin,observer_plan:D.observer_plan.pin,observer_input:D.observer_input.pin,
   observation:D.observation.pin,observer_entry:D.observer_entry.pin,
   observer_receipt:D.observer_receipt.pin,observer_peer:D.observer_peer.pin,
   original_source_authority:clone(d.manifest.original_authority),
   corrected_type_origin:clone(B.type_origin),
   original_provider_count:203,provider_count_after_admission:205,
   newly_qualified_existing_source_object_bytes:2528296,
   total_original_source_object_bytes:116076432,
   source_and_type_admissions:admitted,
   exact_observer_candidate_rows_retained:true,
   source_and_type_provenance:dualProvenance,
   source_type_API_policy:"The original whole source API and source peer remain under original_source_API/original_source_peer. The separate corrected_type_contract binds the exact complete type, repaired driver, driver inverse and peer. No fabricated replacement source API or credit for the old failed driver is introduced.",
   type_dispositions:clone(o.type_dispositions),
   rejected:clone(o.rejected),uninvoked:clone(o.uninvoked),unresolved:clone(o.unresolved),
   complete_batch:true,complete_partition:true,
   comparisons:verified.comparisons,findings:[],
   current_source_consumption:{before:D.prior_consumption.pin,after:D.prior_consumption.pin,count:1146,delta:0,raw_bytes_unchanged:true},
   original_held_records_retained:clone(d.prior_adoption.held_source_objects),
   retained_prior_histories:histories,
   retained_native38_execution:clone(d.prior_ratification.execution),
   current_type_original_documents:{run:D.run.pin,jobs:D.jobs.pin,result:D.result.pin,
     inventory:D.inventory.pin,activation:D.activation.pin,custody:D.custody.pin,
     whole_member_readback:D.member_readback.pin,physical_path_readback:D.physical_path_readback.pin,
     checkpoint:clone(B.physical_checkpoint)},
   binary_full_readback:{prior203:clone(prior.binary_full_readback),held_native38_type1:D.member_readback.pin},
   original196:d.prior_ratification.original196,
   unrestricted_all_N_DFA:d.prior_ratification.unrestricted_all_N_DFA,
   prior_provider_scopes_unchanged:true,source_recompilations:0,provider_recompilations:0,
   imported_driver_reexecutions_by_builder:0,original_endpoint_requests:0,
   original_failed_driver_credit:0,
   actual_observer_history:{entry:D.observer_entry.pin,result:D.observation.pin,
     receipt:D.observer_receipt.pin,peer:D.observer_peer.pin,
     invocations:d.observer_receipt.observer_invocations,complete_results:1,valid_results:1},
   original_type_execution:{source_invocations:d.custody.source_compiler_invocations,
     corrected_type_invocations:d.custody.type_compiler_invocations,
     accepted_provider_invocations:d.custody.prior_provider_compiler_invocations,
     original_job_log_requests:d.custody.original_log_requests,
     additional_source_consumptions:d.custody.source_consumption_delta},
   qualification:"Exact original Native38 source proofs and held source objects plus the distinct actual corrected complete imported-type run. Both historical failed type receipts remain literal. First203 whole rows and current1146 raw bytes are unchanged. This data-only result requires separate Root ratification; it does not enlarge any prior source, type or mathematical scope."
 };
 const adoptionDocument=pack(adoption);
 const providerTable={
   schema:"P196_ACTUAL205_QUALIFIED_PROVIDER_TABLE_V1",
   status:"ACTUAL_COMPLETE_HELD_NATIVE38_TYPE1_PARTITION_ADOPTED",
   retained_actual203:D.prior_providers.pin,
   retained_native38_adoption:D.prior_adoption.pin,
   adoption:adoptionDocument.pin,current1146:D.prior_consumption.pin,
   providers:rows,
   counts:{prior_qualified:203,new_held_source_and_corrected_type_admissions:2,
     providers:205,total_object_bytes:116076432,newly_qualified_existing_object_bytes:2528296,
     new_source_objects:0,new_public_types:2,new_ordered_audits:2,new_source_consumptions:0},
   binary_full_readback:clone(adoption.binary_full_readback),
   qualification:"First203 full provider rows are literal. The two appended full observer candidate rows preserve original source/object/API/failure history and the distinct corrected type contract. No source replay, new source consumption, or speculative source API replacement occurs."
 };
 const providersDocument=pack(providerTable);
 const currentDocument={raw:D.prior_consumption.raw,pin:clone(D.prior_consumption.pin)};
 must(equal(textPin(currentDocument.raw),D.prior_consumption.pin),"Current1146 bytes and pin remain unchanged");
 must(equal(JSON.parse(currentDocument.raw),current),"No source ledger mutation");
 must(equal(providerTable.providers.slice(0,203),prior.providers),"Serialized provider prefix stays literal");
 must(equal(providerTable.providers.slice(203),o.qualification_candidates),"Serialized appended rows are exactly measured candidates");
 must(equal(adoption.original_held_records_retained,d.prior_adoption.held_source_objects),"Original held/failure records remain literal");
 for(const [key,value]of Object.entries(histories))must(equal(value,d.prior_adoption[key]),"Literal retained history "+key);
 return{
   schema:"P196_HELD_NATIVE38_TYPE1_ADOPTION_DOCUMENT_RESULT_V1",
   status:"COMPLETE_DATA_ONLY_HELD_TYPE_ADOPTION_DOCUMENTS_BUILT",
   documents:{adoption:adoptionDocument,current:currentDocument,providers:providersDocument},
   counts:{prior_providers:203,admitted:2,providers:205,consumed:0,exclusions:1146,
     source_entries:0,corrected_type_entries:2,public_types:2,ordered_audits:2,
     newly_qualified_existing_object_bytes:2528296,total_object_bytes:116076432,
     rejected:0,uninvoked:0,unresolved:0},
   complete_batch:true,
   execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},
   root_action_required:"Root must independently review this data-only builder, invoke it once, verify the exact documents and unchanged current1146, then ratify/publish. Its return does not perform external adoption or mutate refs."
 };
}
