
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}

const ORIGINAL_READY_GUARD = "    require(bound.get('source_candidate')=='4745e0a6c18319c934634f1482749f4b6c4d6b89'\n            and bound.get('carrier')=='b58f695bf45521ae0d488f3d48eeaf3f8440b993'\n            and str(bound.get('workflow_run'))=='51901177548'\n            and bound.get('original_job')==160464767267 and bound.get('original_attempt')==1,\n            'Exact accepted original run and custody carrier required')\n    require(bound.get('original_batch_index')==3 and bound.get('original_batch_modules')==ORIGINAL_MODULES\n            and bound.get('original_endpoint_counts')==ORIGINAL_COUNTS\n            and bound.get('original_batch_native_processes')==15\n            and len(bound.get('original_accepted_prefix',[]))==3,\n            'Complete original five-module context and selected prefix required')";
const ROOT_BATCH_APPROVAL = "    require(approval['schema']=='p196-r129-generic-five-root-original-acceptance-v1'\n            and approval['status']=='PASS_EXACT_ORIGINAL_FULL5_EIGHT_ENDPOINTS'\n            and approval['owned_groups_after']==approval['owned_groups_before']+5\n            and approval['source_candidate']==bound['source_candidate']\n            and str(approval['workflow_run'])==str(bound['workflow_run'])\n            and approval['job']==bound['original_job'] and approval['attempt']==1\n            and approval['original_custody_commit']==bound['carrier']\n            and approval['native_processes_executed_by_review']==approval['proof_reruns']==0,\n            'Published Root decision is not this exact original full-five acceptance')\n    accepted=approval['accepted']\n    entries=sorted(accepted.values(),key=lambda entry:entry['original_index'])\n    require(len(entries)==5 and [entry['module'] for entry in entries]==ORIGINAL_MODULES\n            and [entry['original_index'] for entry in entries]==list(range(5)),\n            'Published original acceptance order differs')\n    for index,(entry,row,item) in enumerate(zip(entries,control['modules'],root['accepted_modules'])):\n        require(entry['status']=='ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT'\n                and entry['module']==row['module'] and entry['source_candidate']==bound['source_candidate']\n                and str(entry['run'])==str(bound['workflow_run']) and entry['job']==bound['original_job']\n                and entry['attempt']==1 and entry['native_reruns']==entry['proof_reruns']==0,\n                'Published original module decision differs')\n        require(entry['source']['bytes']==row['source_bytes']\n                and entry['source']['sha256']==row['source_sha256']\n                and entry['audit']['bytes']==row['audit_bytes']\n                and entry['audit']['sha256']==row['audit_sha256']\n                and entry['full_types']==row['type_examples'] and entry['endpoints']==row['endpoints']\n                and entry['imports']==row['imports'], 'Published full source/type metadata differs')\n        require(item['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS'\n                and item['module']==entry['module'] and item['source_sha256']==entry['source']['sha256']\n                and item['audit_sha256']==entry['audit']['sha256']\n                and item['object_sha256']==entry['object']['sha256']\n                and item['object_bytes']==entry['object']['bytes']\n                and item['result_sha256']==entry['result']['sha256']\n                and item['records']==entry['records'] and item['axioms']==entry['axioms']\n                and item['endpoints']==entry['endpoints'] and item['explicit_type_examples']==entry['full_types']\n                and item['control_sha256']==REPEAT_ZERO_CONTROL_SHA\n                and item['driver_sha256']==REPEAT_ZERO_DRIVER_SHA\n                and item['native_processes']==3 and item['dependency_compilations']==item['dependency_replays']==0\n                and item['source_commit']==bound['source_candidate']\n                and str(item['workflow_run'])==str(bound['workflow_run'])\n                and item['result_path']=='modules/%02d-' % index+row['module'].split('.')[-1]+'/result.json',\n                'Whole original accepted-prefix/result binding differs')\n        expected_prefix=[{'module':prior['module'],'source_sha256':prior['source']['sha256'],\n                          'object_sha256':prior['object']['sha256'],'result_sha256':prior['result']['sha256']}\n                         for prior in entries[:index]]\n        require(entry['prior_accepted_original_targets']==expected_prefix,\n                'Published original module prefix differs')\n    entry=accepted[ORIGINAL_GROUP]\n    require(entry is entries[ORIGINAL_INDEX] and entry==bound['original_accepted_import']\n            and entry['imports']==[FOUNDATION]\n            and entry['prior_accepted_original_targets']==reuse['accepted_prior_targets']\n            and entry['original_dependency_reuse']==pin(material['dependency_reuse'])\n            and entry['records']==records and entry['axioms']==axioms,\n            'Selected original full2 context or independent acceptance differs')\n    for key,raw in (('source',source),('object',obj),('audit',audit),('result',material['module_result'])):\n        require(entry[key]==pin(raw),'Selected Root original byte identity differs: '+key)\n";

function deriveRepeatZeroAdapter(base,f) {
 const recipes=[]; let out=base;
 function replace(label,before,after,n=1){
  const count=out.split(before).length-1;if(count!==n)throw Error(label+" count "+count+" != "+n);
  const offsets=[];let at=out.indexOf(before);while(at>=0){offsets.push(at);at=out.indexOf(before,at+before.length);}
  out=out.split(before).join(after);recipes.push({label,occurrences:n,before,after,match_offsets_before:offsets,match_offsets_after:offsets.map((x,i)=>x+i*(after.length-before.length))});
 }
 function all(label,before,after){const n=out.split(before).length-1;if(!n)throw Error(label+" absent");replace(label,before,after,n);}
 all("module identifier","INLET","REPEAT_ZERO");
 all("binding input key","accepted_inlet","accepted_repeat_zero");
 all("validator function","validate_inlet","validate_repeat_zero");
 all("source module full name","P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore",f.repeat_zero);
 all("receipt title","InletCore","RepeatZero");
 replace("header",out.slice(0,out.indexOf("import hashlib")),
 '"""Pure-data validation and copy-only restoration of accepted RepeatZero.\n\nThe selected object is original index 3 of the accepted five-module run. Its\ncomplete original Foundation context and three accepted-prefix identities remain\nbound; only Foundation and RepeatZero are restored into the new native job.\nNo process, network or acceptance mutation occurs in this module.\n"""\n');
 replace("source identity","REPEAT_ZERO_SOURCE_SHA = 'db1c5a164ecd1182a227663e01001e26d5844847ba1fc7e149358e6374a58a86'","REPEAT_ZERO_SOURCE_SHA = '"+f.original.selected.source.sha256+"'");
 replace("audit identity","REPEAT_ZERO_AUDIT_SHA = 'd5af7127971f69d87244b6b61e7132461b33e1b812e33a7168c9456b36b6cdd3'","REPEAT_ZERO_AUDIT_SHA = '"+f.original.selected.audit.sha256+"'");
 replace("original full control identity","REPEAT_ZERO_CONTROL_SHA = 'd3b55d66df8dc57182777186493ebdba59fd3c508b78f347f27d1b9a4b76e7c7'","REPEAT_ZERO_CONTROL_SHA = '"+f.original.complete_control_pin.sha256+"'");
 replace("original driver identity","REPEAT_ZERO_DRIVER_SHA = '565660ad3e3da33b700db69a528ccade3af9b5bb7d96aeee54d5c8eb4aa83cd9'","REPEAT_ZERO_DRIVER_SHA = '4e94a5203b01edbeab698e7280cb6be75c7ad77452f0a68f54378099704c61cd'");
 replace("Root approval identity","REPEAT_ZERO_APPROVAL_SHA = '9b11ca61e0fbaad8a19be541f264e2b3661f2fdc65a2bb6f65bb63d29885c0a2'","REPEAT_ZERO_APPROVAL_SHA = '"+f.original.acceptance.sha256+"'\nORIGINAL_MODULES = "+JSON.stringify(f.original.original_modules)+"\nORIGINAL_COUNTS = [1, 1, 2, 2, 2]\nORIGINAL_INDEX = 3\nORIGINAL_GROUP = 'five_four_five_repeat_zero2'");
 all("ready status","READY_WITH_GENUINE_REPEAT_ZERO_R1","READY_WITH_GENUINE_REPEAT_ZERO_FULL2");
 all("accepted status","ROOT_ACCEPTED_ORIGINAL_REPEAT_ZERO_R1_FULL2","ROOT_ACCEPTED_ORIGINAL_REPEAT_ZERO_FULL2");
 replace("actual original source length","len(source)==11180","len(source)==10983");
 replace("actual original audit length","len(audit)==3062","len(audit)==3039");
 replace("original module vector",
 "require(control['modules']==[expected_row]\n            and control['dependencies']=={FOUNDATION:spec['dependencies'][FOUNDATION]}",
 "require([r['module'] for r in control['modules']]==ORIGINAL_MODULES\n            and [len(r['endpoints']) for r in control['modules']]==ORIGINAL_COUNTS\n            and control['modules'][ORIGINAL_INDEX]==expected_row\n            and control['dependencies']=={FOUNDATION:spec['dependencies'][FOUNDATION]}");
 replace("original full-five driver name","control['files']['mirrored_inlet_core_gate.py']","control['files']['mirrored_generic_five_gate.py']");
 replace("original accepted prefix",
 "and reuse['accepted_prior_targets']==[]",
 "and reuse['accepted_prior_targets']==bound['original_accepted_prefix']\n            and len(reuse['accepted_prior_targets'])==3");
 replace("original actual work","/r91-mirrored-inlet-run/work","/r91-mirrored-generic-five-run/work");
 replace("original selected module index","modules/00-ElevenFiveFourMirroredRepeatZero/ImportedAudit.lean","modules/03-ElevenFiveFourFiveRepeatZero/ImportedAudit.lean");
 replace("actual original source packet","377e30c65a956d64fcc6db3d93454d0e8b3a7d91","07c30409b9e0c658643645cca7d9a8386204ba0a");
 replace("actual original source review","7f52d3624c9c85e3f84ca5c0182809b433afc97d","7b7cf96b0ccc96171cdf96831d0c1d976e5faabc");
 replace("original full-five root result",
 "require(root['status']=='ONE_MODULE_TWO_ENDPOINTS_PASS' and root['native_processes']==3",
 "require(root['status']=='FIVE_MODULES_EIGHT_ENDPOINTS_PASS' and root['native_processes']==15");
 replace("original full-eight endpoint vector",
 "and root['endpoints']==expected_row['endpoints'] and len(root['accepted_modules'])==1,",
 "and root['endpoints']==[e for row in control['modules'] for e in row['endpoints']]\n            and len(root['endpoints'])==8 and len(root['accepted_modules'])==5,");
 replace("selected original index","selected=root['accepted_modules'][0]","selected=root['accepted_modules'][ORIGINAL_INDEX]");
 replace("selected original result path","modules/00-ElevenFiveFourMirroredRepeatZero/result.json","modules/03-ElevenFiveFourFiveRepeatZero/result.json");
 const start=out.indexOf("    entry=approval['entry']; root_binding=approval['root_binding']");
 const end=out.indexOf("    return {'status':",start);
 if(start<0||end<0)throw Error("Root approval block missing");
 replace("five-module Root approval and original prefix binding",out.slice(start,end),ROOT_BATCH_APPROVAL);
 replace("readiness full context", "    for key in ('source_candidate','carrier'):\n", ORIGINAL_READY_GUARD+"\n    for key in ('source_candidate','carrier'):\n");
 replace("copy-only receipt status","EXACT_ORIGINAL_REPEAT_ZERO_R1_FULL2_VALIDATED_COPY_ONLY","EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY");
 replace("copy-only receipt context",
 "'workflow_run':str(bound['workflow_run']),'original_files':{k:pin(v) for k,v in material.items()},",
 "'workflow_run':str(bound['workflow_run']),'original_batch_index':ORIGINAL_INDEX,\n            'original_batch_modules':ORIGINAL_MODULES,'original_endpoint_counts':ORIGINAL_COUNTS,\n            'original_accepted_prefix':bound['original_accepted_prefix'],\n            'restored_modules':[FOUNDATION,REPEAT_ZERO],\n            'original_files':{k:pin(v) for k,v in material.items()},");
 replace("source message revision title","Original accepted R1 source differs","Original accepted RepeatZero source differs");
 all("message revision title","RepeatZero R1","RepeatZero");
 all("message accepted source title","repaired RepeatZero","accepted RepeatZero");
 return {content:out,recipes};
}

function buildTargetRows(inputs,f) {
 const rows=[],files={},reviews=[],notes=[];
 function body(x){return typeof x==="string"?x:x.content;}
 function p(s){const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}
 function add(path,content){if(files[path])throw Error("duplicate "+path);files[path]={content,...p(content)};}
 for(let index=0;index<inputs.length;index++){
  const it=inputs[index],packet=it.packet.object,review=it.review?.object;
  if(!review)throw Error("Independent source review missing for "+packet.module);
  const name=packet.module,short=name.split(".").pop();
  if(name!==f.modules[index])throw Error("Module order");
  const source=body(packet.files[short+".lean.txt"]),audit=body(packet.files["ImportedAudit.lean.txt"]);
  const originalMeta=JSON.parse(body(packet.files["ENDPOINTS.json"]));
  const meta={module:name,endpoints:packet.endpoints,
    audit_header:packet.audit_header??originalMeta.audit_header,
    type_examples:packet.type_examples??originalMeta.type_examples??originalMeta.full_examples,
    audit_layout:"batched",audit_print_names:packet.endpoints};
  if(!meta.audit_header||!Array.isArray(meta.type_examples)||meta.type_examples.length!==f.counts[index])throw Error("Full audit metadata");
  const literalHeader=audit.slice(0,audit.indexOf("example\n"));
  const metadataHeaderNote=literalHeader===meta.audit_header?"UNCHANGED_LITERAL_HEADER":
   index===1&&literalHeader===meta.audit_header+"\n"?"CURRENT_METADATA_ADDS_ONE_LF_TO_MATCH_UNCHANGED_RAW_AUDIT":null;
  if(metadataHeaderNote===null)throw Error("Unexpected literal audit header delta");
  meta.audit_header=literalHeader;
  if(audit!==meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.endpoints.map(n=>"#print axioms "+n+"\n").join(""))throw Error("Literal audit renderer "+name);
  const ps=p(source),pa=p(audit);
  for(const [k,v]of Object.entries(ps))if(packet.source[k]!==v||review.source[k]!==v)throw Error("Source byte pin "+name);
  for(const [k,v]of Object.entries(pa))if(packet.audit[k]!==v||review.audit[k]!==v)throw Error("Audit byte pin "+name);
  if(JSON.stringify(review.endpoints)!==JSON.stringify(packet.endpoints))throw Error("Review endpoint names "+name);
  if(!review.status.startsWith("PASS")||review.correction_requested===true||review.changes_requested===true)throw Error("Review not passed");
  const imports=source.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
  const expectedImports=index===1?[f.repeat_zero]:[f.foundation];
  if(JSON.stringify(imports)!==JSON.stringify(expectedImports))throw Error("Literal project imports "+name+": "+imports);
  const origin={kind:"EXACT_NEW_SOURCE_PACKET_WITH_INDEPENDENT_FULL_TYPE_REVIEW",
   packet_blob:it.packet.pin.git_blob,packet_bytes:it.packet.pin.bytes,packet_sha256:it.packet.pin.sha256,
   review_blob:it.review.pin.git_blob,review_bytes:it.review.pin.bytes,review_sha256:it.review.pin.sha256,
   source_blob:ps.git_blob,audit_blob:pa.git_blob,source_owner_commit:null};
  const row={module:name,source_sha256:ps.sha256,source_bytes:ps.bytes,original_source_commit:null,
   source_origin:origin,imports,endpoints:meta.endpoints,audit_print_names:meta.endpoints,
   audit_path:"audits/"+short+".lean.txt",type_examples:meta.type_examples,audit_header:meta.audit_header,
   audit_layout:meta.audit_layout,audit_bytes:pa.bytes,audit_sha256:pa.sha256};
  rows.push(row);reviews.push({module:name,status:review.status,check_count:review.check_count,
    mathematical_finding_count:review.mathematical_finding_count,packet:it.packet.pin,review:it.review.pin});
  add("sources/"+short+".lean.txt",source);add(row.audit_path,audit);
  add("targets/"+short+"/SOURCE_PACKET.json",it.packet.raw);
  add("targets/"+short+"/ORIGINAL_ENDPOINTS.json",body(packet.files["ENDPOINTS.json"]));
  add("targets/"+short+"/ENDPOINTS.json",JSON.stringify(meta,null,2)+"\n");
  add("targets/"+short+"/support_source_review.json",it.review.raw);
  notes.push({module:name,source:ps,audit:pa,imports,endpoints:meta.endpoints,source_author:review.source_author,
   metadata_normalization:metadataHeaderNote,original_metadata_retained_verbatim:true,
   status:"INDEPENDENT_SOURCE_REVIEW_PASS_NATIVE_NOT_EXECUTED_BY_AUTHOR"});
 }
 return {rows,files,reviews,notes};
}

function deriveZeroFollowingControls(base,f,targets) {
 const results={},recipes={};
 function edit(name,mutate){
  let out=base.files[name].content,log=[];
  const rep=(label,before,after,n=1)=>{const count=out.split(before).length-1;if(count!==n)throw Error(name+" "+label+" count "+count+"/"+n);const offsets=[];let at=out.indexOf(before);while(at>=0){offsets.push(at);at=out.indexOf(before,at+before.length);}out=out.split(before).join(after);log.push({label,occurrences:n,before,after,match_offsets_before:offsets,match_offsets_after:offsets.map((x,i)=>x+i*(after.length-before.length))});};
  const all=(label,before,after)=>{const n=out.split(before).length-1;if(!n)throw Error(name+" "+label+" absent");rep(label,before,after,n);};
  const line=(label,prefix,value)=>{const matches=out.split("\n").filter(x=>x.startsWith(prefix));if(matches.length!==1)throw Error(name+" "+label+" line");rep(label,matches[0],prefix+value);};
  mutate(rep,all,line);results[name]=out;recipes[name]=log;
 }
 const authorities=Object.fromEntries(targets.rows.map(r=>[r.module,{packet_blob:r.source_origin.packet_blob,review_blob:r.source_origin.review_blob}]));
 edit("prepare_cohort.py",(rep,all,line)=>{
  line("new owned directory","DIRECTORY=",JSON.stringify(f.directory));
  line("new owned branch","BRANCH=",JSON.stringify(f.branch));
  all("accepted module symbol","INLET","REPEAT_ZERO");
  line("accepted module name","REPEAT_ZERO=",JSON.stringify(f.repeat_zero));
  line("three exact targets","MODULES=",JSON.stringify(f.modules));
  line("three source authorities","AUTHORITIES=",JSON.stringify(Object.fromEntries(targets.rows.map(r=>[r.module,[r.source_origin.packet_blob,r.source_origin.review_blob]])))+
   "\nREVIEW_EXPECTATIONS = "+JSON.stringify(targets.reviews.map(r=>[r.status,r.check_count])));
  rep("authority pair representation","(pin(raw_packet)['git_blob'],pin(raw_review)['git_blob'])","[pin(raw_packet)['git_blob'],pin(raw_review)['git_blob']]");
  all("manifest schema","p196-q5-nine-cohort-payload-v1","p196-zero-following-three-payload-v1");
  all("input schema","p196-r91-q5-nine-cohort-input-v1","p196-r91-zero-following-three-input-v1");
  all("control schema","p196-r91-q5-nine-cohort-control-v1","p196-r91-zero-following-three-control-v1");
  all("adapter filename","cohort_binding.py",f.adapter);
  all("driver filename","q5_nine_cohort_gate.py",f.driver);
  all("adapter validator","validate_inlet","validate_repeat_zero");
  all("selected row variable","expected_inlet","expected_repeat_zero");
  all("copy receipt variable","inlet_receipt","repeat_zero_receipt");
  all("accepted binding key","accepted_inlet","accepted_repeat_zero");
  all("provenance directory","provenance/inlet","provenance/repeat-zero");
  all("expected old row file","inlet/EXPECTED_ROW.json","repeat-zero/EXPECTED_ROW.json");
  rep("exact source review schema and count",
   "review['status'] in ('PASS_STATIC_FULL1_R1_CENTER_ARGUMENT_CONDITIONAL_ONLY','PASS_SOURCE_API_MATH_NATIVE_PENDING') and review['check_count']==[58,85,91][index]",
   "[review['status'],review['check_count']]==REVIEW_EXPECTATIONS[index]");
  rep("full endpoint counts","len(row['endpoints'])==len(row['type_examples'])==1",
   "len(row['endpoints'])==len(row['type_examples'])==[1,2,1][index]");
  rep("full endpoint diagnostic","Each target requires full1 audit","Exact target full1/full2/full1 audits required");
 });
 edit("q5_nine_cohort_gate.py",(rep,all,line)=>{
  rep("driver description",'"""Verify one new physical core with exact accepted Foundation and no old proof execution."""',
   '"""Verify three new reviewed modules with exact accepted Foundation and RepeatZero; no old native."""');
  line("three exact targets","MODULES = ",JSON.stringify(f.modules));
  line("full endpoint vector","COUNTS = ","[1, 2, 1]");
  line("owned branch","BRANCH = ",JSON.stringify(f.branch));
  all("accepted module symbol","INLET","REPEAT_ZERO");
  line("accepted original module","REPEAT_ZERO = ",JSON.stringify(f.repeat_zero));
  line("new source authorities","SOURCE_AUTHORITIES = ",JSON.stringify(authorities));
  line("new mathematical groups","GROUPS = ",JSON.stringify(f.groups));
  line("new source scope descriptions","SCOPES = ",JSON.stringify([
   "New physical RepeatZero center gap full1; exact old Foundation and RepeatZero copied with zero old native.",
   "New RepeatZero incoming full2; exact accepted original RepeatZero object, complete original five-module context and prefix validated; zero old native.",
   "New actual Q-S-Z-W column filter full1; exact actual carry premises, zero old native."
  ]));
  all("driver filename","q5_nine_cohort_gate.py",f.driver);
  all("adapter filename","cohort_binding.py",f.adapter);
  all("adapter validator","validate_inlet","validate_repeat_zero");
  all("selected row variable","expected_inlet","expected_repeat_zero");
  all("provenance directory","provenance/inlet","provenance/repeat-zero");
  all("control schema","p196-r91-q5-nine-cohort-control-v1","p196-r91-zero-following-three-control-v1");
  all("accepted module descriptions","InletCore","RepeatZero");
  rep("four distinct endpoints","len(endpoints) == len(set(endpoints)) == 3","len(endpoints) == len(set(endpoints)) == 4");
  rep("four endpoint diagnostic","Exactly three distinct endpoints required","Exactly four distinct endpoints required");
  all("full4 result status","THREE_MODULES_THREE_ENDPOINTS_PASS","THREE_MODULES_FOUR_ENDPOINTS_PASS");
  rep("full4 result description","three complete endpoint audits and nine new stages","four complete endpoint audits and nine new stages");
 });
 edit("workflow.template.yml",(rep,all,line)=>{
  all("new owned directory","research/checkpoints/serotine91-q5-nine-reviewed-cohort-verification-20261224",f.directory);
  all("new owned branch","research/serotine91-q5-nine-reviewed-cohort-verify-20261224",f.branch);
  all("new workflow filename",".github/workflows/serotine91-q5-nine-reviewed-cohort.yml",f.workflow_path);
  all("new concurrency and artifact name","serotine91-q5-nine-reviewed-cohort","serotine91-zero-following-three");
  all("new temporary paths","r91-q5-nine-cohort",f.temp_prefix);
  all("new preparer","prepare_cohort.py",f.prepare);
  all("new driver","q5_nine_cohort_gate.py",f.driver);
  rep("workflow title","Serotine91 Q5 and Nine Reviewed Cohort","Serotine91 Zero Following Three Reviewed Modules");
  rep("old dependency and full4 title","Validate and copy genuine Foundation and Inlet receipts then prepare three new full1 targets",
    "Validate exact Foundation and RepeatZero receipts then prepare three new targets with four full endpoints");
 });
 edit("export_console_evidence.py",(rep,all,line)=>{
  all("new framing prefix","P196_R91_Q5_NINE_COHORT_BYTES_V1","P196_R91_ZERO_FOLLOWING_THREE_BYTES_V1");
  all("new temporary prefix","r91-q5-nine-cohort",f.temp_prefix);
  for(let i=0;i<3;i++)all("target "+i,["ElevenFiveFourFiveIncomingCore","ElevenFiveFourFiveCenterGap","ElevenFiveFourMirroredNineAdvance"][i],f.modules[i].split(".").pop());
  all("selected copy receipt","INLET_COPY_RECEIPT.json","REPEAT_ZERO_COPY_RECEIPT.json");
 });
 edit("save_job_outcomes.py",(rep,all,line)=>{all("outcome schema","p196-q5-nine-cohort-original-job-outcomes-v1","p196-zero-following-three-original-job-outcomes-v1");});
 return {files:results,recipes};
}

function reproduceZeroFollowingPreparation(payload,spec,options) {
 function P(raw){const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}
 const B=x=>typeof x==="string"?x:x.content;
 const clone=x=>JSON.parse(JSON.stringify(x));const staged={};
 const stage=(path,rawOrPin)=>{
  if(staged[path])throw Error("Duplicate staged path "+path);
  const p=typeof rawOrPin==="string"?P(rawOrPin):rawOrPin;
  staged[path]={bytes:p.bytes,sha256:p.sha256};
 };
 const save=v=>JSON.stringify(v,null,2)+"\n";
 const binding=spec[options.bindingKey],module=binding.module;
 for(const name of [options.driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py",options.adapter])stage(name,B(payload[name]));
 for(const row of spec.modules){
  const short=row.module.split(".").pop();
  stage("work/"+row.module.replaceAll(".","/")+".lean",B(payload["sources/"+short+".lean.txt"]));
  stage(row.audit_path,B(payload[row.audit_path]));
  for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]){
   const relative="targets/"+short+"/"+name;stage("provenance/"+relative,B(payload[relative]));
  }
 }
 const origin=JSON.parse(B(payload["FOUNDATION_ORIGIN.json"])),copied=[];
 for(const suffix of [".lean",".olean",".trace"]){
  const d=origin.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,d);
  copied.push({suffix,bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 }
 for(const [role,suffix]of [["source",".lean"],["object",".olean"]])stage("work/"+module.replaceAll(".","/")+suffix,binding.files[role]);
 for(const [role,d]of Object.entries(binding.files))if(!["source","object"].includes(role))stage("provenance/"+options.oldFolder+"/"+role,d);
 for(const name of ["input.json","FOUNDATION_ORIGIN.json",options.oldFolder+"/EXPECTED_ROW.json"])stage("provenance/"+name,B(payload[name]));
 let receipt;
 const originalPins=Object.fromEntries(Object.entries(binding.files).map(([k,d])=>[k,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}]));
 if(options.kind==="baseline"){
  receipt={status:"EXACT_ORIGINAL_INLET_R1_FULL2_VALIDATED_COPY_ONLY",module,
   identity:binding.identity,source_candidate:binding.source_candidate,workflow_run:String(binding.workflow_run),
   original_files:originalPins,native_processes:0,dependency_compilations:0,dependency_replays:0};
 } else {
  receipt={status:"EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY",module,
   identity:binding.identity,source_candidate:binding.source_candidate,workflow_run:String(binding.workflow_run),
   original_batch_index:3,original_batch_modules:binding.original_batch_modules,
   original_endpoint_counts:binding.original_endpoint_counts,original_accepted_prefix:binding.original_accepted_prefix,
   restored_modules:["P196.Foundations.LychrelDigitSums",module],original_files:originalPins,
   native_processes:0,dependency_compilations:0,dependency_replays:0};
 }
 const receiptRaw=save(receipt);stage("provenance/"+options.receiptName,receiptRaw);
 const foundationReceipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,
  native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 const foundationReceiptRaw=save(foundationReceipt);stage("provenance/FOUNDATION_COPY_RECEIPT.json",foundationReceiptRaw);
 const fileMap=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]));
 const control={schema:options.controlSchema,status:spec.status,modules:spec.modules,dependencies:spec.dependencies,
  [options.bindingKey]:binding,toolchain:spec.toolchain,checker_commit:spec.checker_commit,runtime:spec.runtime,
  source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files:fileMap};
 const raw=save(control);return {control,raw,pin:P(raw),files:fileMap,
  selectedReceipt:{raw:receiptRaw,pin:P(receiptRaw),value:receipt},
  foundationReceipt:{raw:foundationReceiptRaw,pin:P(foundationReceiptRaw),value:foundationReceipt}};
}

function validateOriginalRepeatZeroTexts(f,material,pins,accepted,originalControl) {
 const checks=[];const check=(n,v)=>{if(!v)throw Error(n);checks.push(n);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const identity=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 check("Exactly fifteen original text/approval members, object retained by immutable Root descriptor",Object.keys(material).length===15&&!Object.hasOwn(material,"object")&&Object.keys(pins).length===16);
 for(const [role,raw]of Object.entries(material))check("Exact original raw text "+role,equal(pin(raw),identity(pins[role])));
 const row=originalControl.modules[3],a=JSON.parse(material.root_acceptance),selected=a.accepted.five_four_five_repeat_zero2;
 check("Exact Root full-five approval",equal(pin(material.root_acceptance),f.original.acceptance)&&a.status==="PASS_EXACT_ORIGINAL_FULL5_EIGHT_ENDPOINTS"&&a.owned_groups_after===a.owned_groups_before+5);
 check("Root original candidate/run/job/custody",a.source_candidate===f.original.candidate&&String(a.workflow_run)===String(f.original.run)&&a.job===f.original.job&&a.attempt===1&&a.original_custody_commit===f.original.carrier);
 check("Root acceptance is an exact immutable blob authority",pins.root_acceptance.commit===null&&pins.root_acceptance.kind==="EXACT_IMMUTABLE_ROOT_APPROVAL_GIT_BLOB");
 check("Selected Root descriptor retained verbatim",equal(selected,accepted.original_accepted_import)&&equal(selected,f.original.selected));
 check("Selected object authority exact",equal(selected.object,identity(pins.object))&&selected.object.bytes===1785360&&selected.object.sha256==="be644010455589310e111534861f293489e3584df374855b45a3cc286ce1eddb");
 check("Complete original five-module vector",equal(originalControl.modules.map(r=>r.module),f.original.original_modules)&&equal(originalControl.modules.map(r=>r.endpoints.length),[1,1,2,2,2]));
 check("Complete original control raw pin",equal(pin(material.prepared_control),f.original.complete_control_pin));
 check("Original old Foundation context exact",equal(originalControl.dependencies,{[f.foundation]:f.foundation_identity})&&originalControl.dependency_compilations===0&&originalControl.dependency_replays===0);
 check("Selected full module row exact",equal(JSON.parse(material.module_control),row));
 const audit=row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(n=>"#print axioms "+n+"\n").join("");
 check("Both literal intended endpoint types exact",material.audit===audit&&row.endpoints.length===2&&equal(selected.full_types,row.type_examples)&&equal(selected.endpoints,row.endpoints));
 check("Selected source bytes and only Foundation import",equal(pin(material.source),selected.source)&&equal(material.source.split("\n").filter(x=>x.startsWith("import ")),["import "+f.foundation]));
 const reuse=JSON.parse(material.dependency_reuse);
 check("Whole original dependency receipt",equal(reuse.original_dependencies,originalControl.dependencies)&&equal(reuse.accepted_prior_targets,selected.prior_accepted_original_targets)&&reuse.accepted_prior_targets.length===3&&reuse.dependency_compilations===0&&reuse.dependency_replays===0);
 check("Original selected dependency receipt pin",equal(selected.original_dependency_reuse,pin(material.dependency_reuse)));
 const result=JSON.parse(material.module_result),root=JSON.parse(material.root_result);
 check("Selected full result raw pin",equal(pin(material.module_result),selected.result));
 check("Original full-five result and count",root.status==="FIVE_MODULES_EIGHT_ENDPOINTS_PASS"&&root.native_processes===15&&root.accepted_modules.length===5&&root.endpoints.length===8&&root.dependency_compilations===0&&root.dependency_replays===0);
 check("Original root result candidate/run",root.source_commit===f.original.candidate&&String(root.workflow_run)===String(f.original.run));
 const records=["compile","replay","audit_record"].map(k=>JSON.parse(material[k]));
 const work="/home/runner/work/_temp/r91-mirrored-generic-five-run/work";
 const rel=f.repeat_zero.replaceAll(".","/"),src=work+"/"+rel+".lean",obj=work+"/"+rel+".olean";
 const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean";
 const checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
 const commands=[[compiler,"-DwarningAsError=true","-j1","-o",obj,src],[checker,"-v",f.repeat_zero],[compiler,"-DwarningAsError=true","-j1","/home/runner/work/_temp/r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/ImportedAudit.lean"]];
 for(let i=0;i<3;i++){
  const stage=["compile","replay","audit"][i],record=records[i],log=material[["compile_log","replay_log","audit_log"][i]];
  check(stage+" original successful receipt",record.stage===stage&&record.status==="PASS"&&record.exit_code===0&&Number.isFinite(record.seconds)&&record.seconds>=0);
  check(stage+" original command/thread/cwd/limits",equal(record.command,commands[i])&&record.cwd===work&&record.LEAN_PATH===work&&record.LEAN_NUM_THREADS==="1"&&equal(record.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}));
  check(stage+" exact original source/audit/object",record.source_sha256===selected.source.sha256&&record.audit_source_sha256===selected.audit.sha256&&record.object_sha256===selected.object.sha256&&record.object_bytes===selected.object.bytes);
  check(stage+" exact raw log and original dependency receipt",record.log_sha256===pin(log).sha256&&record.dependency_reuse_sha256===pin(material.dependency_reuse).sha256);
  check(stage+" fresh compile or same-object input",i===0?!Object.hasOwn(record,"input_object_sha256"):record.input_object_sha256===selected.object.sha256);
 }
 check("Result original complete three records",equal(result.records,records)&&equal(selected.records,records)&&result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&result.native_processes===3&&result.dependency_compilations===0&&result.dependency_replays===0);
 for(const [key,value]of Object.entries({module:f.repeat_zero,source_commit:f.original.candidate,source_sha256:selected.source.sha256,object_sha256:selected.object.sha256,object_bytes:selected.object.bytes,audit_sha256:selected.audit.sha256,control_sha256:f.original.complete_control_pin.sha256,driver_sha256:originalControl.files["mirrored_generic_five_gate.py"].sha256,full_type_examples:2}))
  check("Selected original result "+key,result[key]===value);
 check("Selected original full types/axioms",equal(result.explicit_type_examples,row.type_examples)&&equal(result.endpoints,row.endpoints)&&equal(result.axioms,selected.axioms));
 check("Selected original source/review authority",result.original_source_packet_blob==="07c30409b9e0c658643645cca7d9a8386204ba0a"&&result.independent_source_review_blob==="7b7cf96b0ccc96171cdf96831d0c1d976e5faabc");
 const printed=[...material.audit_log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)];
 const parsed=Object.fromEntries(printed.map(x=>[x[1],x[2].split(",").map(a=>a.trim()).filter(Boolean)]));
 check("Original exact full2 printed logical axioms",printed.length===2&&equal(parsed,result.axioms)&&!material.audit_log.replace(/'([^']+)' depends on axioms: \[([^\]]*)\]/g,"").trim()&&Object.values(parsed).flat().every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 const entries=Object.values(a.accepted).sort((x,y)=>x.original_index-y.original_index);
 for(let i=0;i<5;i++){
  const e=entries[i],r=originalControl.modules[i],item=root.accepted_modules[i];
  check("Original Root module/index "+i,e.original_index===i&&e.module===r.module&&e.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT"&&e.native_reruns===0&&e.proof_reruns===0);
  check("Original Root source/full-types "+i,e.source.sha256===r.source_sha256&&e.source.bytes===r.source_bytes&&e.audit.sha256===r.audit_sha256&&e.audit.bytes===r.audit_bytes&&equal(e.endpoints,r.endpoints)&&equal(e.full_types,r.type_examples)&&equal(e.imports,r.imports));
  check("Original accepted result bindings "+i,item.module===e.module&&item.source_sha256===e.source.sha256&&item.object_sha256===e.object.sha256&&item.object_bytes===e.object.bytes&&item.audit_sha256===e.audit.sha256&&item.result_sha256===e.result.sha256&&equal(item.records,e.records)&&equal(item.explicit_type_examples,e.full_types)&&equal(item.axioms,e.axioms));
  const prefix=entries.slice(0,i).map(x=>({module:x.module,source_sha256:x.source.sha256,object_sha256:x.object.sha256,result_sha256:x.result.sha256}));
  check("Original accepted prefix "+i,equal(e.prior_accepted_original_targets,prefix));
 }
 const rt=JSON.parse(material.runtime_receipt);
 check("Original exact hydrated runtime",rt.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&rt.artifact_id===17786433755&&rt.manifest_sha256===originalControl.runtime.manifest_sha256&&rt.export_receipt_sha256===originalControl.runtime.export_receipt_sha256&&rt.native_processes_launched===0&&rt.runtime_builds===0&&rt.p196_compilations===0&&rt.p196_replays===0);
 check("Only two selected modules will be restored",equal(accepted.restoration_scope.restored_modules,[f.foundation,f.repeat_zero])&&accepted.restoration_scope.original_prefix_objects_restored===false);
 return {schema:"p196-zero-following-three-original-copy-binding-author-checks-v1",
  status:"PASS_EXACT_15_ORIGINAL_TEXT_BINDINGS_AND_ROOT_ACCEPTED_OBJECT_DESCRIPTOR",
  check_count:checks.length,checks,source:selected.source,object:selected.object,audit:selected.audit,
  selected_index:3,original_context_modules:f.original.original_modules,original_accepted_prefix:selected.prior_accepted_original_targets,
  restored_modules:[f.foundation,f.repeat_zero],source_candidate:f.original.candidate,carrier:f.original.carrier,
  original_text_readbacks:15,original_object_body_read_by_author:false,
  actual_object_bytes_checked_by_original_root_approval:true,
  runtime_adapter_requires_full_source_and_object_raw_pin_checks:true,
  native_executions:0,provider_archive_acquisitions:0,provider_log_acquisitions:0};
}

function computePayloadTree(files) {
 const dirs={"":{}},nodes={};
 for(const [path,file]of Object.entries(files)){
  if(!path||path.startsWith("/")||path.includes("\\")||path.split("/").some(x=>!x||x==="."||x===".."))throw Error("Unsafe tree path");
  const parts=path.split("/");let parent="";
  for(let i=0;i<parts.length-1;i++){
   const child=parent?parent+"/"+parts[i]:parts[i];
   dirs[parent][parts[i]]={type:"tree",path:child};dirs[child]??={};parent=child;
  }
  const name=parts.at(-1);if(dirs[parent][name])throw Error("Duplicate tree entry");
  dirs[parent][name]={type:"blob",sha:file.git_blob};
 }
 function build(path){
  const records=Object.entries(dirs[path]).map(([name,x])=>({name,type:x.type,sha:x.type==="tree"?build(x.path):x.sha}));
  records.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
  let content=[];
  for(const x of records){
   if(!/^[0-9a-f]{40}$/.test(x.sha))throw Error("Invalid Git identity");
   content.push(...utf8((x.type==="tree"?"40000":"100644")+" "+x.name+"\0"));
   for(let i=0;i<40;i+=2)content.push(parseInt(x.sha.slice(i,i+2),16));
  }
  const sha=sha1([...utf8("tree "+content.length+"\0"),...content]);nodes[path]={sha,entries:records};return sha;
 }
 return {root:build(""),nodes};
}

function verifyZeroFollowingProposal(proposal) {
 const checks=[];const check=(n,v)=>{if(!v)throw Error(n);checks.push(n);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const P=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const B=path=>{check("Required payload member "+path,typeof proposal.files[path]?.content==="string");return proposal.files[path].content;};
 const J=path=>JSON.parse(B(path));
 const pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const files=proposal.files,f=J("BUILD_FACTS.json"),spec=J("input.json");
 for(const [path,record]of Object.entries(files))check("Exact payload identity "+path,eq(P(record.content),pin3(record)));
 check("Assigned branch",proposal.branch===f.branch&&f.branch==="research/serotine91-zero-following-three-verify-20261224");
 check("Exact 3/4/9/2/0/5 scope",eq(proposal.scope,{new_module_count:3,new_endpoint_count:4,new_native_processes:9,old_module_count:2,old_native_processes:0,project_import_closure_count:5}));
 check("No candidate or author execution",proposal.candidate===null&&proposal.branch_created===false&&proposal.activated===false&&proposal.native_executions===0&&proposal.old_native_executions===0&&proposal.provider_proof_archives_acquired===0&&proposal.provider_log_acquisitions===0);
 check("Real custody commit as primary",proposal.proposed_primary_parent==="b58f695bf45521ae0d488f3d48eeaf3f8440b993");
 const bp=J("history/BASELINE_FILE_PINS.json"),authority=J("history/BASELINE_AUTHORITY.json");
 check("Baseline packet authority",authority.packet.git_blob==="36ab2d65d1f5eda45e2e468e807c2b36adf03d9e"&&authority.candidate==="81154427969a0acc8748fa99bc3351c10ca050a4");
 const bt=computePayloadTree(bp);
 check("Whole accepted baseline 52-leaf tree",Object.keys(bp).length===52&&bt.root==="e3a5ef79304ecb82ec6272544d80da6200983f83"&&bt.root===authority.complete_payload_tree);
 const base={files:{}};
 for(const name of ["prepare_cohort.py","cohort_binding.py","q5_nine_cohort_gate.py","workflow.template.yml","save_job_outcomes.py","export_console_evidence.py"]){
  const content=B("history/baseline-controls/"+name);
  check("Exact baseline control body "+name,eq(P(content),pin3(bp[name])));
  base.files[name]={content,...P(content)};
 }
 for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json"]){
  check("Whole inherited core "+name,eq(P(B(name)),pin3(bp[name])));
  base.files[name]=files[name];
 }
 const sourceInputs=f.modules.map(module=>{
  const short=module.split(".").pop();
  const rawPacket=B("targets/"+short+"/SOURCE_PACKET.json"),rawReview=B("targets/"+short+"/support_source_review.json");
  return {packet:{raw:rawPacket,pin:P(rawPacket),object:JSON.parse(rawPacket)},review:{raw:rawReview,pin:P(rawReview),object:JSON.parse(rawReview)}};
 });
 const targets=buildTargetRows(sourceInputs,f);
 check("Three concrete independent source reviews",eq(targets.reviews.map(x=>x.check_count),[64,112,75])&&eq(targets.reviews.map(x=>x.review.git_blob),["c0c4eb87052ffc809e3e6ff887677f6dee7a7462","845dd9e8616efeecf3ba0b68aec35cc82e45fa26","eb15cba6db1dad9babc0250268c32d5c738ad98e"]));
 for(const [path,record]of Object.entries(targets.files))check("Reconstructed exact source/audit/type/review "+path,B(path)===record.content);
 check("Exact full1/full2/full1 vector",eq(spec.modules,targets.rows)&&eq(spec.modules.map(r=>r.endpoints.length),[1,2,1]));
 check("Exact literal semantic import edges",eq(spec.modules.map(r=>r.imports),[[f.foundation],[f.repeat_zero],[f.foundation]]));
 check("Two original dependencies only",eq(Object.keys(spec.dependencies),[f.foundation,f.repeat_zero])&&eq(spec.dependencies[f.foundation],f.foundation_identity));
 check("Every source authority bound",eq(spec.source_origins,Object.fromEntries(targets.rows.map(r=>[r.module,r.source_origin]))));
 const current=deriveZeroFollowingControls(base,f,targets),derived=J("CONTROLLER_DERIVATION.json");
 const renames={"prepare_cohort.py":f.prepare,"q5_nine_cohort_gate.py":f.driver,"workflow.template.yml":"workflow.template.yml","export_console_evidence.py":"export_console_evidence.py","save_job_outcomes.py":"save_job_outcomes.py"};
 for(const [oldName,path]of Object.entries(renames)){
  check("Reconstructed executable/template "+path,B(path)===current.files[oldName]);
  check("Complete recipe record "+path,eq(current.recipes[oldName],derived.control_recipes[oldName]));
  let inverse=B(path);
  for(const step of [...current.recipes[oldName]].reverse()){
   check("Exact inverse recipe "+path+" / "+step.label,step.match_offsets_after.length===step.occurrences&&step.match_offsets_after.every(at=>inverse.slice(at,at+step.after.length)===step.after));
   for(const at of [...step.match_offsets_after].reverse())inverse=inverse.slice(0,at)+step.before+inverse.slice(at+step.after.length);
  }
  check("Full inverse original body "+path,inverse===base.files[oldName].content);
 }
 const adapter=deriveRepeatZeroAdapter(base.files["cohort_binding.py"].content,f);
 check("Exact adapted copy-only receipt validator",adapter.content===B(f.adapter));
 check("All original-validator edits recorded",eq(adapter.recipes,derived.original_adapter_recipes));
 let inverse=adapter.content;
 for(const step of [...adapter.recipes].reverse()){
  check("Adapter inverse "+step.label,step.match_offsets_after.length===step.occurrences&&step.match_offsets_after.every(at=>inverse.slice(at,at+step.after.length)===step.after));
  for(const at of [...step.match_offsets_after].reverse())inverse=inverse.slice(0,at)+step.before+inverse.slice(at+step.after.length);
 }
 check("Adapter full exact inverse",inverse===base.files["cohort_binding.py"].content);
 function spans(code){
  const found=[...code.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};
  for(let i=0;i<found.length;i++){let end=i+1<found.length?found[i+1].index:code.indexOf("\nif __name__",found[i].index);if(end<0)end=code.length;out[found[i][1]]=code.slice(found[i].index,end);}
  return out;
 }
 const spanPairs=[["prepare_cohort.py",f.prepare,["main"]],["q5_nine_cohort_gate.py",f.driver,["main"]],["export_console_evidence.py","export_console_evidence.py",[]],["cohort_binding.py",f.adapter,["require_ready","validate_inlet"]]];
 let unchangedFunctions=0;
 for(const [oldName,path,except]of spanPairs){
  const a=spans(base.files[oldName].content),b=spans(B(path));
  for(const name of Object.keys(a).filter(n=>!except.includes(n))){check("Inherited exact function "+path+"::"+name,b[name]===a[name]);unchangedFunctions++;}
 }
 const driver=B(f.driver),oldDriver=base.files["q5_nine_cohort_gate.py"].content;
 const start='            records.append(h.run_stage("compile",',end='            axioms = h.parse_axioms';
 const block=s=>s.slice(s.indexOf(start),s.indexOf(end));
 check("Same compile/replay/full-audit native call block",block(driver)===block(oldDriver)&&block(driver).length>0&&(block(driver).match(/h\.run_stage\(/g)||[]).length===3);
 check("Actual inherited complete native engine",P(B("successor_gate.py")).bytes===29007&&P(B("successor_gate.py")).sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6");
 check("Whole inherited runtime hydrator",P(B("consumer_runtime_hydrate.py")).sha256==="801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867");
 check("Whole source/command policy",P(B("lean_source.py")).sha256==="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764");
 check("Literal full4 guard and nine-stage final guard",driver.includes('len(endpoints) == len(set(endpoints)) == 4')&&driver.includes('h.NATIVE_PROCESSES == 9')&&driver.includes("THREE_MODULES_FOUR_ENDPOINTS_PASS"));
 check("No old proof stage relaxation",driver.includes('control["dependency_compilations"] == control["dependency_replays"] == 0')&&driver.includes('and len(closure) == 5'));
 check("Native remains branch-gated",driver.includes('os.environ.get("GITHUB_ACTIONS") == "true"')&&driver.includes('os.environ.get("GITHUB_REF_NAME") == BRANCH'));
 check("Strict payload member equality remains",B(f.prepare).includes("set(manifest['files'])|{'payload_manifest.json'}"));
 check("No unresolved executable binding",!JSON.stringify(spec).includes("PENDING")&&spec.status==="READY_WITH_GENUINE_REPEAT_ZERO_FULL2"&&spec.expected_branch===f.branch);
 const bound=J("original-repeat-zero/COPY_DESCRIPTOR.json");
 check("Exact selected original binding retained",eq(spec.accepted_repeat_zero,bound)&&eq(spec.dependencies[f.repeat_zero],bound.identity));
 const material={};
 for(const role of Object.keys(bound.files))if(role!=="object"){
  const suffix=["source","audit"].includes(role)?".lean.txt":role.endsWith("_log")?".log":".json";
  material[role]=B("original-repeat-zero/"+role+suffix);
 }
 const originalControl=JSON.parse(material.prepared_control);
 const original=validateOriginalRepeatZeroTexts(f,material,bound.files,bound,originalControl);
 check("Actual original receipt checks reproduced",eq(original,J("ORIGINAL_REPEAT_ZERO_BINDING_CHECKS.json"))&&original.check_count===82);
 check("Whole original public row retained",eq(J("repeat-zero/EXPECTED_ROW.json"),originalControl.modules[3]));
 check("Old runtime version and checker unchanged",spec.toolchain===originalControl.toolchain&&spec.checker_commit===originalControl.checker_commit&&eq(spec.runtime,originalControl.runtime));
 const prep=reproduceZeroFollowingPreparation(files,spec,{kind:"current",driver:f.driver,adapter:f.adapter,oldFolder:"repeat-zero",bindingKey:"accepted_repeat_zero",receiptName:"REPEAT_ZERO_COPY_RECEIPT.json",controlSchema:"p196-r91-zero-following-three-control-v1"});
 check("Exact data-only prepared control",prep.raw===B("PREPARED_CONTROL_REPRODUCED.json")&&eq(prep.pin,proposal.expected_prepared_control));
 check("Exact data-only staged file map",eq(prep.files,J("PREPARATION_FILE_MAP.json").files));
 check("Exact original copy receipt model",eq(prep.selectedReceipt,J("PREPARATION_FILE_MAP.json").selected_receipt));
 check("Exact unchanged Foundation receipt",prep.foundationReceipt.pin.sha256==="ebb7eb2d63778dde327894a322eab5d7daea7a1cf4ef1a38ec37f9a37e3c6b14");
 for(const row of spec.modules){
  check("No target object before native "+row.module,!Object.hasOwn(prep.files,"work/"+row.module.replaceAll(".","/")+".olean"));
  check("Literal expanded audit "+row.module,B(row.audit_path)===row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
 }
 check("Exact old object copy set",eq(Object.keys(prep.files).filter(p=>p.endsWith(".olean")).sort(),[f.foundation,f.repeat_zero].map(m=>"work/"+m.replaceAll(".","/")+".olean").sort()));
 const template=B("workflow.template.yml");
 check("Permissions and Bash guard unchanged",template.includes("permissions:\n  contents: read\n  actions: read\ndefaults:\n  run:\n    shell: bash\n"));
 check("Same exact narrow runtime directory setup",template.includes('sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883'));
 check("Same runtime artifact",template.includes("/actions/artifacts/17786433755/zip"));
 check("No workflow acceptance or ref writes",!template.includes("contents: write")&&!template.includes("workflow_dispatch:")&&!template.includes("git push"));
 check("Original outputs uploaded on all outcomes",template.includes("if: always()")&&template.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 const exporter=B("export_console_evidence.py");
 check("Bounded exporter budgets preserved",exporter.includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&exporter.includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024"));
 check("No old source/object console-export path",!exporter.includes("ElevenFiveFourFiveRepeatZero.olean")&&!exporter.includes("LychrelDigitSums.olean")&&!exporter.includes("ElevenFiveFourFiveRepeatZero.lean"));
 if(proposal.manifest){
  const manifest=J("payload_manifest.json"),inventory=Object.fromEntries(Object.entries(files).filter(([p])=>p!=="payload_manifest.json").sort(([a],[b])=>a<b?-1:a>b?1:0).map(([p,x])=>[p,{bytes:x.bytes,sha256:x.sha256}]));
  check("Strict manifest exact complete inventory",eq(manifest.files,inventory)&&manifest.schema==="p196-zero-following-three-payload-v1");
  check("Manifest pin exact",eq(P(B("payload_manifest.json")),proposal.manifest));
  check("Exact rendered workflow",proposal.workflow.content===template.replaceAll("__PAYLOAD_MANIFEST_SHA256__",proposal.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",prep.pin.sha256));
  check("Workflow pin exact",eq(P(proposal.workflow.content),pin3(proposal.workflow)));
 }
 const tree=computePayloadTree(files);
 if(proposal.computed_payload_tree)check("Complete binary Git tree",tree.root===proposal.computed_payload_tree);
 return {schema:"p196-zero-following-three-author-validation-v1",status:"PASS_EXACT_NEW_THREE_MODULE_CONTROLLER_DATA_ONLY",
  check_count:checks.length,checks,unchanged_function_count:unchangedFunctions,source_review_counts:[64,112,75],
  original_binding_checks:original.check_count,expected_prepared_control:prep.pin,scope:proposal.scope,
  source_audit_changes:0,native_executions:0,old_native_executions:0,provider_acquisitions:0,ref_mutations:0,
  limitations:["No Python AST or generated Python program execution during the host outage.",
   "Accepted RepeatZero object body not reacquired by author; exact Root-approved pin retained and runtime adapter verifies full fetched bytes.",
   "No candidate, workflow activation, native outcome or new acceptance is claimed."]};
}
