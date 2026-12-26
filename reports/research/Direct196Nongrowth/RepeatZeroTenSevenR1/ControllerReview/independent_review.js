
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


function reviewTenSeven(input) {
  const checks=[], findings=[], memo=new Map();
  function check(id, ok, detail) { const r={id,pass:Boolean(ok)}; if(detail!==undefined)r.detail=detail; checks.push(r); if(!ok)throw new Error("REVIEW_CHECK_FAILED "+id); }
  function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
  const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const keys=x=>Object.keys(x).sort();
  const pickPin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  function pin(s){if(memo.has(s))return memo.get(s);const b=utf8(s),v={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(s,v);return v;}
  const json=s=>JSON.parse(s);
  const at=(v,p)=>p.reduce((x,k)=>x[k],v);
  const render=x=>JSON.stringify(x,null,2)+"\n";
  const safe=n=>typeof n==="string"&&n.length>0&&!n.startsWith("/")&&!n.includes("\\")&&n.split("/").every(x=>x&&x!=="."&&x!=="..");
  function byteJoin(parts){const n=parts.reduce((s,x)=>s+x.length,0),b=new Uint8Array(n);let k=0;for(const v of parts){b.set(v,k);k+=v.length;}return b;}
  function trees(pins){
    const root={children:{}};for(const [path,d]of Object.entries(pins)){const parts=path.split("/");let n=root;for(const part of parts.slice(0,-1)){n.children[part]??={children:{}};n=n.children[part];}n.children[parts.at(-1)]={blob:d};}
    const out={};
    function go(n,path){const entries=Object.entries(n.children).map(([name,v])=>v.blob?{name,type:"blob",mode:"100644",sha:v.blob.git_blob,size:v.blob.bytes}:{name,type:"tree",mode:"040000",sha:go(v,path?path+"/"+name:name).sha});
      entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
      const body=byteJoin(entries.map(e=>byteJoin([utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"),new Uint8Array(e.sha.match(/../g).map(h=>parseInt(h,16)))])));
      const sha=sha1(byteJoin([utf8("tree "+body.length+"\0"),body]));return out[path]={sha,bytes:body.length,entries};
    }const r=go(root,"");return {root:r.sha,trees:out};
  }
  const p=json(input.proposal_raw),f=p.files,ext=input.external_raw;
  const pins=p.file_pins,original=p.original_payload_authority.files;
  check("whole_proposal_exact_pin",same(pin(input.proposal_raw),{bytes:6976690,sha256:"68436153c202fb458538703a1457df57fdc415d5fd2f8dc1d2a5320ee36d9dee",git_blob:"d20d180b6190d6ad157ce5e37d2d2635926d714a"}));
  check("computed_only_whole_git_not_fetched",input.whole_blob_was_fetched===false);
  check("six_transfer_parts_exact_reconstruction",same(input.transfer_reconstruction,pin(input.proposal_raw))&&input.transfer_part_count===6);
  check("repository",p.repository==="taco-jpg/p196-algorithm");
  const scope={new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:57,old_native_processes:0,project_import_closure_count:58};
  check("exact_scope",same(p.scope,scope));
  check("author_actions_zero",p.native_processes===0&&p.provider_original_acquisitions===0&&p.ref_mutations===0);
  check("715_paths_175_inline_540_references",Object.keys(pins).length===715&&Object.keys(f).length===175&&Object.keys(p.reused_files).length===540);
  check("inline_reference_disjoint_union",!Object.keys(f).some(k=>k in p.reused_files)&&same(keys(pins),[...Object.keys(f),...Object.keys(p.reused_files)].sort()));
  for(const [name,body]of Object.entries(f)){check("inline_raw:"+name,typeof body==="string"&&safe(name)&&same(pin(body),pins[name]));}
  for(const [name,d]of Object.entries(p.reused_files)){check("exact_reused_reference:"+name,safe(name)&&same(d,pins[name])&&Object.values(p.retained_original_payload).some(x=>x.path===name&&same(x.pin,d)));}
  const tree=trees(pins);
  check("computed_payload_root",tree.root==="dcc4329adfe8f542a3e7f0caaf509813f09b4d7e"&&tree.root===p.payload_tree.root);
  check("payload_tree_path_set",same(keys(tree.trees),keys(p.payload_tree.trees)));
  for(const [path,t]of Object.entries(tree.trees)){const q=p.payload_tree.trees[path];check("payload_tree:"+path,t.sha===q.sha&&t.bytes===q.bytes&&same(t.entries.map(e=>[e.name,e.type,e.sha]),q.entries.map(e=>[e.name,e.type,e.sha])));}
  check("publication_plan_715_unique",p.publication_plan.length===715&&new Set(p.publication_plan.map(x=>x.path)).size===715);
  for(const row of p.publication_plan){check("publication_leaf:"+row.path,row.mode==="100644"&&row.type==="blob"&&(row.inline_body_key?row.inline_body_key===row.path&&row.path in f:row.sha===pins[row.path].git_blob&&row.path in p.reused_files));}
  const actualTree=json(ext.originalTree),actualLeaves=Object.fromEntries(actualTree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  check("baseline_actual_tree_complete",actualTree.truncated===false&&actualTree.sha==="2155c216aa8cc9d44c3f7bc0b876183ef1189017"&&Object.keys(actualLeaves).length===548);
  check("original548_members",same(keys(actualLeaves),keys(original))&&Object.keys(p.retained_original_payload).length===548);
  const originalManifestRaw=f[p.original_payload_authority.manifest_history_path],originalManifest=json(originalManifestRaw);
  check("baseline_manifest_full_raw",same(pin(originalManifestRaw),original["payload_manifest.json"]));
  for(const [name,d]of Object.entries(original)){
    const leaf=actualLeaves[name],ret=p.retained_original_payload[name];
    check("original_git_leaf:"+name,leaf.mode==="100644"&&leaf.size===d.bytes&&leaf.sha===d.git_blob);
    check("original_preserved:"+name,ret&&safe(ret.path)&&same(ret.pin,d)&&same(pins[ret.path],d));
    if(name!=="payload_manifest.json")check("original_manifest_identity:"+name,originalManifest.files[name].bytes===d.bytes&&originalManifest.files[name].sha256===d.sha256);
  }
  const oldTrees=trees(original);
  check("original548_root_reconstructed",oldTrees.root===actualTree.sha);
  const dir=json(ext.baselineDirectory);
  check("baseline_directory_is_direct_current_snapshot",Array.isArray(dir)&&same(dir.map(x=>[x.name,x.type==="dir"?"tree":"blob",x.sha]).sort(),oldTrees.trees[""].entries.map(x=>[x.name,x.type,x.sha]).sort()));
  const mods=Object.keys(original).filter(k=>pins[k]&&pins[k].git_blob!==original[k].git_blob),adds=Object.keys(pins).filter(k=>!(k in original));
  check("payload_internal_delta_9_modified_167_added_no_deletions",mods.length===9&&adds.length===167&&Object.keys(original).every(k=>k in pins));
  check("all9_modified_originals_retained_in_history",mods.every(k=>p.retained_original_payload[k].path==="history/original-native15-payload/"+k));
  const manifest=json(f["payload_manifest.json"]);
  check("manifest_full_pin",same(pin(f["payload_manifest.json"]),p.manifest_pin));
  check("manifest_membership_without_self",same(keys(manifest.files),keys(pins).filter(k=>k!=="payload_manifest.json")));
  for(const [name,d]of Object.entries(manifest.files))check("manifest_entry:"+name,same(d,pins[name]));
  check("manifest_scope_and_branch",same(manifest.scope,scope)&&manifest.branch===p.cfg.branch);
  check("fresh_branch_and_directory_names",p.cfg.branch==="research/serotine91-native15-ten-seven-r1-verify-20261224"&&p.cfg.directory==="research/checkpoints/serotine91-native15-ten-seven-r1-verification-20261224");
  const primary=json(ext.primary);
  check("genuine_primary_custody_commit",primary.sha===p.required_primary_parent&&primary.sha==="8389b8bc733380cf35d3370f4a40a9b23a554e86"&&primary.parents[0].sha===p.original_failed_candidate&&p.original_failed_candidate==="5f4d64d5b56c921a2e21beba0ed86e087d231f70");


  const spec=json(f["input.json"]),base=json(f["ACCEPTED_CONTEXTS.json"]),pref=json(f["ACCEPTED_PREFIX.json"]),ss=json(f["SOURCE_AUTHORITIES.json"]);
  const row=spec.modules[0],target=row.module,oldControl=json(f[pref.original_control_file]),runControl=json(f[pref.original_run_control_file]),originalResult=json(f[pref.original_root_result_file]),runtime=json(f[pref.original_runtime_file]);
  const root=json(ext.rootAcceptance),sourcePacket=json(ext.sourcePacket),sourceReview=json(ext.sourceReview);
  check("external_root_acceptance_raw_bound",f[pref.root_admission.file]===ext.rootAcceptance&&same(pin(ext.rootAcceptance),p.original_prefix_root_acceptance));
  check("external_current_source_packet_and_review_bound",f[ss.modules[0].packet_file]===ext.sourcePacket&&f[ss.modules[0].reviews[1].file]===ext.sourceReview&&same(pin(ext.sourceReview),p.source_independent_review));
  check("original15_full19_record",oldControl.modules.length===15&&oldControl.modules.reduce((n,r)=>n+r.endpoints.length,0)===19&&same(oldControl.modules.map(r=>r.module),pref.original_module_order)&&same(oldControl.modules.map(r=>r.endpoints.length),pref.original_endpoint_counts));
  check("actual_original_control_raw_identity",pin(f[pref.original_control_file]).sha256==="642a68d9b3d20c2406a5a1bfd597053e9aafdf1308ea6f65b5a46e165ccde627");
  check("run_control_ascii_distinction_retained",same(oldControl,runControl)&&pin(f[pref.original_run_control_file]).sha256==="d87b05b3b5e95c1962895f6d2f1e136ad691ca633a6ac55f4ae04cbed65d6b04"&&f[pref.original_run_control_file]!==f[pref.original_control_file]);
  const asciiControl=render(oldControl).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  check("original_two_control_serializations_reconstruct",render(oldControl)===f[pref.original_control_file]&&asciiControl===f[pref.original_run_control_file]);
  const originalInput=json(f[pref.original_input_file]);
  check("original_input_rows_dependencies_exact",same(oldControl.modules,originalInput.modules)&&same(oldControl.dependencies,originalInput.dependencies));
  check("original_status_failed_after14",originalResult.status==="FAILED"&&originalResult.failed_module===oldControl.modules[14].module&&originalResult.native_processes===43&&originalResult.accepted_modules.length===14&&originalResult.source_commit===p.original_failed_candidate&&originalResult.workflow_run==="51948832002");
  check("genuine_root_admits14_full18",root.schema==="p196-root-native15-original-prefix14-acceptance-v1"&&root.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"&&root.accepted_module_count===14&&root.accepted_full_endpoint_count===18&&root.accepted_original_stage_count===42&&root.completed_import_closure===57);
  check("root_identity_original15_context",root.original_identity.run===51948832002&&root.original_identity.job===160615882341&&root.original_identity.attempt===1&&root.original_controller_commit===p.original_failed_candidate&&root.original_plan.module_count===15&&root.original_plan.full_endpoints===19&&root.original_plan.actual_native_stages===43);
  check("root_admission_not_parent_or_collector",pref.root_admission.role==="ACTUAL_ROOT_ACCEPTANCE_NOT_COLLECTOR_OR_REVIEW_PROPOSAL"&&p.required_primary_parent!==p.original_prefix_root_acceptance.git_blob&&root.preservation.old_native_reruns===0);
  const custodyTree=json(ext.custodyTree),custodyLeaves=Object.fromEntries(custodyTree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  const custodyDir=json(ext.custodyDirectory);
  check("actual_custody_tree_bound",custodyTree.truncated===false&&custodyTree.sha===custodyDir.find(x=>x.name==="original").sha&&Object.keys(custodyLeaves).length===222);
  check("151_original_evidence_texts",Object.keys(pref.evidence).length===151);
  for(const [path,d]of Object.entries(pref.evidence)){
    check("original_text_pin:"+path,typeof f[path]==="string"&&same(pin(f[path]),d));
    if(path.startsWith("native15-prefix/original/")){const leaf=custodyLeaves[path.slice("native15-prefix/original/".length)];check("original_text_custody_leaf:"+path,leaf&&leaf.mode==="100644"&&leaf.size===d.bytes&&leaf.sha===d.git_blob);}
  }
  check("base_old43_exact_original_metadata",base.semantic_order.length===43&&Object.keys(base.dependencies).length===43&&same(base.dependencies,oldControl.dependencies)&&same(base.runtime,oldControl.runtime)&&base.toolchain===oldControl.toolchain&&base.checker_commit===oldControl.checker_commit);
  check("old_context_raw_unchanged",same(pin(f["ACCEPTED_CONTEXTS.json"]),original["ACCEPTED_CONTEXTS.json"]));
  check("original_context_copy_receipts_match_current_model",same(json(f[pref.original_context_receipt_file]),p.author_model_receipts["provenance/ACCEPTED_CONTEXT_VALIDATION.json"])&&same(json(f[pref.original_copy_receipt_file]),p.author_model_receipts["provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json"]));
  check("seven_historical_validation_only_modules_excluded",base.validation_only_source_modules.length===7&&base.validation_only_source_modules.every(n=>!(n in spec.dependencies)));
  check("old_evidence216_preserved_pins",Object.keys(base.evidence).length===216&&Object.entries(base.evidence).every(([n,d])=>same(d,pins[n])&&same(d,original[n])));
  check("old43_context_base_native_zero",p.author_model_receipts["provenance/ACCEPTED_CONTEXT_VALIDATION.json"].semantic_old_count===43&&p.author_model_receipts["provenance/ACCEPTED_CONTEXT_VALIDATION.json"].native_processes===0);
  check("new57_dependency_union_disjoint",Object.keys(pref.dependencies).length===14&&Object.keys(base.dependencies).every(n=>!(n in pref.dependencies))&&same(spec.dependencies,{...base.dependencies,...pref.dependencies})&&Object.keys(spec.dependencies).length===57&&!(target in spec.dependencies));
  check("input_scope_exact",same(spec.scope,scope)&&spec.modules.length===1&&spec.expected_branch===p.cfg.branch&&spec.status==="READY_WITH_REPAIRED_TEN_SEVEN_AND_57_EXACT_ACCEPTED_IMPORTS");
  const rootExpected={status:root.status,original_candidate:p.original_failed_candidate,original_workflow_run:51948832002,accepted_prefix_count:14,accepted_full_endpoint_count:18,old_native_processes:0,original_control_sha256:pin(f[pref.original_control_file]).sha256};
  const bindings=[],prefixCopies={};
  function parseAxioms(raw,names){const out={};let m;const re=/'([^']+)' (?:depends on axioms:\s*\[([\s\S]*?)\]|does not depend on any axioms)/g;while((m=re.exec(raw))){const a=(m[2]||"").split(",").map(s=>s.trim()).filter(Boolean);check("standard_axioms:"+m[1],names.includes(m[1])&&!(m[1]in out)&&a.every(x=>["propext","Quot.sound","Classical.choice"].includes(x)));out[m[1]]=a;}check("complete_axiom_names:"+names[0],same(keys(out),names.slice().sort()));return out;}
  for(let i=0;i<14;i++){
    const item=pref.modules[i],oldRow=oldControl.modules[i],name=oldRow.module,record=json(f[item.result_file]),agg={...originalResult.accepted_modules[i]},rootRow=root.accepted_modules[i],source=input.prefix_source_bodies[name];
    const resultPath=agg.result_path,resultHash=agg.result_sha256;delete agg.result_path;delete agg.result_sha256;
    check("prefix_order:"+i,item.index===i&&item.module===name&&pref.prefix_order[i]===name&&rootRow.module===name&&rootRow.index===i);
    check("prefix_result_exact_aggregate:"+i,same(record,agg)&&resultPath===item.aggregate_result_path&&resultHash===pin(f[item.result_file]).sha256&&record.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS");
    check("prefix_source_full_body:"+i,typeof source==="string"&&same(pin(source),item.source)&&oldRow.source_sha256===item.source.sha256&&oldRow.source_bytes===item.source.bytes&&same(rootRow.source,item.source));
    check("prefix_object_identity_bound_no_binary_read:"+i,same(pickPin(rootRow.object),item.object)&&record.object_sha256===item.object.sha256&&record.object_bytes===item.object.bytes);
    check("prefix_original_row_control:"+i,same(json(f[item.control_file]),oldRow)&&record.module===name&&record.source_commit===p.original_failed_candidate&&record.workflow_run==="51948832002"&&record.control_sha256===pin(f[pref.original_control_file]).sha256&&record.driver_sha256===oldControl.files["whole_parent_fifteen_gate.py"].sha256);
    check("prefix_full_public_types:"+i,same(record.endpoints,oldRow.endpoints)&&same(record.explicit_type_examples,oldRow.type_examples)&&record.full_type_examples===oldRow.endpoints.length&&record.audit_sha256===oldRow.audit_sha256&&record.source_sha256===oldRow.source_sha256);
    const audit=oldRow.audit_header+oldRow.type_examples.join("\n")+"\n"+oldRow.endpoints.map(x=>"#print axioms "+x+"\n").join("");
    check("prefix_complete_literal_audit:"+i,f[item.audit_file]===audit&&same(pin(audit),item.audit)&&oldRow.audit_layout==="batched"&&oldRow.audit_query_order==="examples_then_queries"&&same(rootRow.audit,item.audit));
    check("prefix_root_full_type_acceptance:"+i,rootRow.status==="ACCEPTED_ORIGINAL_THREE_STAGE_FULL_AUDIT"&&same(rootRow.endpoints,oldRow.endpoints)&&same(root.full_endpoint_table.filter(x=>x.module_index===i).map(x=>[x.endpoint,x.full_type_example]),oldRow.endpoints.map((e,j)=>[e,oldRow.type_examples[j]])));
    check("prefix_review_authority:"+i,record.original_source_commit===oldRow.original_source_commit&&record.original_source_packet_blob===oldRow.source_origin.packet_blob&&record.independent_source_review_blob===oldRow.source_origin.review_blob&&same(record.independent_source_review_blobs,oldRow.source_origin.review_blobs));
    check("prefix_trace_absence_no_synthesis:"+i,item.trace_status==="ABSENT_FROM_ORIGINAL_ARCHIVE"&&same(keys(item.material),[".lean",".olean"]));
    for(const [suffix,role]of [[".lean","source"],[".olean","object"]]){
      const d=item.material[suffix],marker=pref.original_custody_prefix+"/original/",rel=d.path.slice(marker.length),leaf=custodyLeaves[rel];
      check("prefix_material_actual_custody:"+i+suffix,d.commit===p.required_primary_parent&&d.path.startsWith(marker)&&leaf&&leaf.sha===d.git_blob&&leaf.size===d.bytes&&same(pickPin(d),item[role]));
      prefixCopies["work/"+name.replace(/\./g,"/")+suffix]={module:name,suffix,...item[role],commit:d.commit,path:d.path};
    }
    const expectedReuse={original_dependencies:oldControl.dependencies,accepted_prior_targets:originalResult.accepted_modules.slice(0,i).map(x=>({module:x.module,source_sha256:x.source_sha256,object_sha256:x.object_sha256,result_sha256:x.result_sha256})),dependency_compilations:0,dependency_replays:0};
    check("prefix_original_context_before_index:"+i,same(json(f[item.dependency_file]),expectedReuse));
    check("prefix_three_stages_zero_old_native:"+i,record.native_processes===3&&record.dependency_compilations===0&&record.dependency_replays===0&&record.records.length===3&&same(rootRow.records.map(x=>x.record),record.records));
    const work="/home/runner/work/_temp/r91-q5-whole-parent-fifteen-run/work",sourcePath=work+"/"+name.replace(/\./g,"/")+".lean",objectPath=work+"/"+name.replace(/\./g,"/")+".olean",auditPath="/home/runner/work/_temp/"+item.original_audit_path;
    const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
    const commands={compile:[compiler,"-DwarningAsError=true","-j1","-o",objectPath,sourcePath],replay:[checker,"-v",name],audit:[compiler,"-DwarningAsError=true","-j1",auditPath]};
    for(const [j,stage]of ["compile","replay","audit"].entries()){
      const st=record.records[j],sf=item.stages[stage];
      check("prefix_raw_stage:"+i+":"+stage,same(json(f[sf.receipt]),st)&&st.stage===stage&&st.status==="PASS"&&st.exit_code===0);
      check("prefix_stage_command_limits:"+i+":"+stage,same(st.command,commands[stage])&&st.cwd===work&&st.LEAN_PATH===work&&st.LEAN_NUM_THREADS==="1"&&same(st.limits,{cpu_seconds:1200,memory_bytes:8589934592,wall_seconds:1200}));
      check("prefix_stage_exact_source_audit_context_log_object:"+i+":"+stage,st.source_sha256===item.source.sha256&&st.audit_source_sha256===item.audit.sha256&&st.dependency_reuse_sha256===pin(f[item.dependency_file]).sha256&&st.log_sha256===pin(f[sf.log]).sha256&&st.object_sha256===item.object.sha256&&st.object_bytes===item.object.bytes&&typeof st.seconds==="number"&&st.seconds>=0);
      check("prefix_same_object_stage:"+i+":"+stage,stage==="compile"?!("input_object_sha256"in st):st.input_object_sha256===item.object.sha256);
    }
    const axioms=parseAxioms(f[item.stages.audit.log],oldRow.endpoints);
    check("prefix_axioms_exact:"+i,same(axioms,record.axioms));
    const dep={status:"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",source_sha256:item.source.sha256,object_sha256:item.object.sha256,acceptance_source_commit:p.original_failed_candidate,acceptance_workflow_run:"51948832002",acceptance_result_sha256:resultHash,acceptance_audit_sha256:item.audit.sha256,root_acceptance_sha256:pin(ext.rootAcceptance).sha256,original_batch_index:i,original_batch_module_count:15,original_batch_full_endpoint_count:19,original_accepted_prefix_count:14,dependency_compilations:0,dependency_replays:0};
    check("current_prefix_dependency:"+i,same(pref.dependencies[name],dep));
    const stem="module_"+String(i).padStart(2,"0")+"_";Object.assign(rootExpected,{[stem+"name"]:name,[stem+"source_sha256"]:oldRow.source_sha256,[stem+"audit_sha256"]:oldRow.audit_sha256,[stem+"object_sha256"]:record.object_sha256,[stem+"object_bytes"]:record.object_bytes,[stem+"full_endpoint_count"]:oldRow.endpoints.length});
    bindings.push({index:i,module:name,source:item.source,object:item.object,audit:item.audit,result:pin(f[item.result_file]),full_endpoint_count:oldRow.endpoints.length,original_context_count:43+i,original_source_packet:oldRow.source_origin.packet_blob,original_source_reviews:oldRow.source_origin.review_blobs,original_result_status:record.status,original_native_stages:3,reused_native_stages:0,trace:null,axioms});
  }
  check("root_role_mapping_complete",same(keys(rootExpected),keys(pref.root_admission.role_pointers)));
  for(const [name,value]of Object.entries(rootExpected))check("actual_root_role:"+name,same(at(root,pref.root_admission.role_pointers[name]),value));
  const fail=pref.preserved_failure,failed=json(f[fail.result_file]),failedCompile=json(f[fail.compile_receipt_file]);
  check("original_failed15_excluded",failed.status==="FAILED"&&failed.module===target&&failed.native_processes_total===43&&failed.completed_records.length===0&&failed.source_commit===p.original_failed_candidate&&failed.workflow_run==="51948832002");
  check("original_failed_compile_and_no_object",failedCompile.status==="FAIL"&&failedCompile.exit_code===1&&failedCompile.stage==="compile"&&failedCompile.source_sha256===oldControl.modules[14].source_sha256&&failedCompile.audit_source_sha256===oldControl.modules[14].audit_sha256&&failedCompile.log_sha256===pin(f[fail.compile_log_file]).sha256&&!["object_sha256","object_bytes","input_object_sha256"].some(k=>k in failedCompile));
  check("original_missing_stages_explicit",["object_status","replay_status","audit_status"].every(k=>fail[k]==="ABSENT_FROM_ORIGINAL_ARCHIVE"));
  check("original_runtime_zero_native_and_exact_identity",runtime.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&runtime.artifact_id===17786433755&&["manifest_sha256","export_receipt_sha256"].every(k=>runtime[k]===oldControl.runtime[k])&&["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"].every(k=>runtime[k]===0)&&runtime.source_workflow_catalogue_failure_preserved===true);
  const prefixValidation={schema:"p196-native15-original-prefix14-validation-v1",status:"EXACT_ROOT_ADMITTED_ORIGINAL_PREFIX14_VALIDATED_NO_NATIVE",original_candidate:p.original_failed_candidate,original_workflow_run:"51948832002",original_workflow_job:160615882341,original_attempt:1,original_module_count:15,original_full_endpoint_count:19,original_control_sha256:pin(f[pref.original_control_file]).sha256,original_aggregate_status:"FAILED",original_attempted_stages:43,semantic_prefix_count:14,full_endpoint_count:18,original_successful_stage_count:42,root_admission:pin(ext.rootAcceptance),semantic_prefix_modules:pref.prefix_order,bindings,base_old_context:{count:43,native_processes:0},failed_module_excluded:target,dependency_compilations:0,dependency_replays:0,native_processes:0,provider_proof_archives_downloaded:0};
  const prefixCopy={schema:"p196-native15-original-prefix14-copy-receipt-v1",status:"EXACT_ORIGINAL_PREFIX_SOURCE_OBJECT_BYTES_COPIED",root_admission:pin(ext.rootAcceptance),original_candidate:p.original_failed_candidate,original_workflow_run:"51948832002",semantic_old_module_count:14,copied_file_count:28,trace_file_count:0,files:prefixCopies,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  check("independent_prefix_validation_model_exact",render(prefixValidation)===render(p.author_model_receipts["provenance/NATIVE15_PREFIX_VALIDATION.json"]));
  check("independent_prefix_copy_model_exact",render(prefixCopy)===render(p.author_model_receipts["provenance/NATIVE15_PREFIX_COPY_RECEIPT.json"]));


  const sourceItem=ss.modules[0],source=f[sourceItem.source_file],audit=f[sourceItem.audit_file],metadata=json(f[sourceItem.metadata_file]);
  check("current_source_only_one_repaired_target",ss.modules.length===1&&row.module===sourceItem.module&&row.module===oldControl.modules[14].module&&same(ss.module_order,[target])&&same(ss.endpoint_counts,[1]));
  check("current_source_audit_packet_meta_full_pins",same(pin(source),sourceItem.source)&&same(pin(audit),sourceItem.audit)&&same(pin(f[sourceItem.metadata_file]),sourceItem.metadata)&&same(pin(ext.sourcePacket),sourceItem.packet));
  check("current_source_repair_pin_fixed",sourceItem.source.bytes===12296&&sourceItem.source.sha256==="c967b5b6712776673a87108d88f392a1af81ec72ae099425881bd6ba8338befa"&&sourceItem.audit.bytes===15797&&sourceItem.audit.sha256==="cbac1a088e680ae2a1640460924426ddfecdaf084c252095cbfa122ea9c9d316");
  for(const ptr of sourceItem.source_packet_body_pointers)check("current_source_packet_body:"+ptr.join("/"),at(sourcePacket,ptr)===source);
  for(const ptr of sourceItem.audit_packet_body_pointers)check("current_audit_packet_body:"+ptr.join("/"),at(sourcePacket,ptr)===audit);
  check("canonical_row_exact",same(sourceItem.canonical_row,row)&&same(row.source_origin,spec.source_origins[target])&&row.original_source_commit===null);
  for(const k of ["module","imports","endpoints","audit_header","type_examples","audit_layout","audit_query_order"])check("current_metadata_contract:"+k,same(metadata[k],row[k]));
  check("canonical_current_metadata_pins",same(metadata.source,sourceItem.source)&&same(metadata.audit,sourceItem.audit)&&same(metadata.source_packet,sourceItem.packet));
  check("row_source_audit_lengths_hashes",row.source_bytes===pin(source).bytes&&row.source_sha256===pin(source).sha256&&row.audit_bytes===pin(audit).bytes&&row.audit_sha256===pin(audit).sha256);
  const currentAudit=row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(n=>"#print axioms "+n+"\n").join("");
  check("current_full1_audit_complete_literal",audit===currentAudit&&row.endpoints.length===1&&row.type_examples.length===1&&audit===oldControl.modules[14].audit_header+oldControl.modules[14].type_examples.join("\n")+"\n"+oldControl.modules[14].endpoints.map(n=>"#print axioms "+n+"\n").join(""));
  check("all_original_public_contract_fields_retained",["module","imports","endpoints","type_examples","audit_header","audit_layout","audit_query_order","audit_path","audit_bytes","audit_sha256"].every(k=>same(row[k],oldControl.modules[14][k])));
  check("two_source_reviews_historical_current_separated",sourceItem.reviews.length===2&&sourceItem.reviews[0].pin.git_blob==="117d6c384434d66b1f6f3405819d7d821e8887ac"&&sourceItem.reviews[0].source_pin_pointers.length===0&&sourceItem.reviews[1].pin.git_blob==="4ecc2085f82c2c880a43e1ef476429dd4607fb05"&&sourceItem.reviews[1].source_pin_pointers.length>0);
  const reviewIds=[];
  for(const [i,rr]of sourceItem.reviews.entries()){
    const rv=json(f[rr.file]);
    check("source_review_raw:"+i,same(pin(f[rr.file]),rr.pin)&&at(rv,rr.status_pointer)===rr.expected_status);
    check("source_review_identity:"+i,Object.entries(rr.identity_fields).every(([k,v])=>same(rv[k],v)));
    const cr=at(rv,rr.checks_pointer),fr=at(rv,rr.findings_pointer);
    check("source_review_complete_checks_findings:"+i,cr.length===rr.declared_check_count&&fr.length===rr.declared_finding_count&&(rr.checks_format.kind==="passing_check_name_strings"?cr.every(v=>typeof v==="string"&&v.length):cr.every(v=>v[rr.checks_format.field]===rr.checks_format.value)));
    check("source_review_applicable_pins:"+i,rr.source_pin_pointers.every(ptr=>at(rv,ptr)===sourceItem.source.sha256)&&rr.audit_pin_pointers.every(ptr=>at(rv,ptr)===sourceItem.audit.sha256));
    reviewIds.push(rr.pin.git_blob);
  }
  const origin=spec.source_origins[target];
  check("current_origin_packet_source_audit_reviews",origin.packet_blob===sourceItem.packet.git_blob&&origin.packet_bytes===sourceItem.packet.bytes&&origin.packet_sha256===sourceItem.packet.sha256&&origin.source_blob===sourceItem.source.git_blob&&origin.audit_blob===sourceItem.audit.git_blob&&same(origin.review_blobs,reviewIds)&&origin.review_blob===sourceItem.reviews[1].pin.git_blob&&origin.review_bytes===sourceItem.reviews[1].pin.bytes&&origin.review_sha256===sourceItem.reviews[1].pin.sha256);
  check("historical_q4_review_gap_honest",ss.historical_review_gap.historical_307_plus_24_raw_recovered===false&&ss.historical_review_gap.current_fresh_review_blob==="00451b247b10efbb4ee48a53311369960f7c7669"&&ss.historical_review_gap.current_review_replaces_missing_historical_raw_authority===true);
  const sourceValidation={schema:"p196-r91-ten-seven-retry-current-source-review-bindings-v1",status:"ONE_REPAIRED_SOURCE_FULL1_AND_TWO_REVIEW_RECORDS_VALIDATED_NO_NATIVE",module_count:1,full_endpoint_count:1,independent_review_record_count:2,modules:[{module:target,source:sourceItem.source,audit:sourceItem.audit,packet:sourceItem.packet,review_blobs:reviewIds,full_endpoint_count:1}],native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  check("independent_source_receipt_model_exact",render(sourceValidation)===render(p.author_model_receipts["provenance/SOURCE_VALIDATION.json"]));
  const recipeBase={"ten_seven_retry_gate.py":"whole_parent_fifteen_gate.py","prepare_ten_seven_retry.py":"prepare_whole_parent_fifteen.py","workflow.template.yml":"workflow.template.yml","export_console_evidence.py":"export_console_evidence.py","save_job_outcomes.py":"save_job_outcomes.py"};
  let recipeCount=0;const inverseFiles={};
  for(const [name,rs]of Object.entries(p.recipes)){
    const baseName=recipeBase[name],oldRaw=p.derivation_baseline_files[baseName];check("recipe_original_bound:"+name,typeof oldRaw==="string"&&same(pin(oldRaw),original[baseName]));
    let forward=oldRaw;for(const [i,r]of rs.entries()){check("recipe_forward_count:"+name+":"+i,forward.split(r.before).length-1===r.count);forward=forward.split(r.before).join(r.after);recipeCount++;}
    check("recipe_forward_complete:"+name,forward===f[name]);
    let inverse=f[name];for(const [i,r]of rs.slice().reverse().entries()){check("recipe_inverse_count:"+name+":"+i,inverse.split(r.after).length-1===r.count);inverse=inverse.split(r.after).join(r.before);}
    check("recipe_inverse_complete:"+name,inverse===oldRaw);inverseFiles[name]=oldRaw;
  }
  check("exact65_controller_recipes",recipeCount===65);
  let oldAdapter=f["source_authority_binding.py"];
  for(const [i,r]of p.source_adapter_recipes.slice().reverse().entries()){check("source_adapter_inverse_count:"+i,oldAdapter.split(r.new).length-1===r.count);oldAdapter=oldAdapter.split(r.new).join(r.old);}
  check("source_adapter12_exact_inverse",p.source_adapter_recipes.length===12&&same(pin(oldAdapter),p.source_adapter_original_pin)&&same(p.source_adapter_original_pin,original["source_authority_binding.py"]));
  check("source_adapter_current_pin",same(pin(f["source_authority_binding.py"]),p.source_adapter_current_pin));
  for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py"])check("protected_whole_file_exact:"+name,f[name]===p.derivation_baseline_files[name]&&same(pin(f[name]),original[name]));
  const driver=f["ten_seven_retry_gate.py"],oldDriver=p.derivation_baseline_files["whole_parent_fifteen_gate.py"],helper=f["successor_gate.py"],preparer=f["prepare_ten_seven_retry.py"];
  const nativeStart='            records.append(h.run_stage("compile",',nativeEnd='            axioms = h.parse_axioms';
  const nativeSpan=driver.slice(driver.indexOf(nativeStart),driver.indexOf(nativeEnd));
  check("native_three_stage_span_byte_exact",nativeSpan===oldDriver.slice(oldDriver.indexOf(nativeStart),oldDriver.indexOf(nativeEnd))&&nativeSpan.includes('records.append(h.run_stage("replay"')&&nativeSpan.includes('records.append(h.run_stage("audit"'));
  check("no_old_native_loops",driver.includes("for index, row in enumerate(rows):")&&spec.modules.length===1&&driver.includes('h.NATIVE_PROCESSES == 3')&&driver.includes('len(control["dependencies"]) == 57'));
  check("preflight_data_validation_before_native",driver.indexOf('if args.prepare_only:')<driver.indexOf(nativeStart)&&driver.includes('h.require(h.NATIVE_PROCESSES == 0, "Data validation cannot execute native proofs")'));
  check("prefix_before_native_and_current_source_guard",driver.indexOf("prefix_adapter.validate_prefix")<driver.indexOf(nativeStart)&&driver.indexOf("source_adapter.validate_sources")<driver.indexOf(nativeStart)&&driver.includes('not (packet / rel).with_suffix(".olean").exists()'));
  check("preparer_component_sort_not_full_path_sort",preparer.includes("for p in sorted(packet.rglob('*')) if p.is_file()")&&preparer.includes("json.dumps(control,ensure_ascii=False,indent=2)"));
  check("preparer_new_prefix_material_exact_fetch",preparer.includes("for suffix in ('.lean','.olean'):")&&preparer.includes("raw=fetch(item['material'][suffix])")&&preparer.includes("prefix_adapter.validate_prefix(")&&preparer.includes("prefix_adapter.make_copy_receipt("));
  check("fixed_native_limits_and_strict_stage_commands",helper.includes("8589934592")||helper.includes("8 * 1024**3")||helper.includes("8 * 1024 ** 3")||helper.includes("8 * 1024 * 1024 * 1024"));
  check("all_new_dependency_bytes_guarded",driver.includes('digest((packet / rel).with_suffix(suffix)) == pin[key]')&&preparer.includes("pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')}"));
  check("fresh_output_atomic_membership_no_symlink",preparer.includes("'xb'")&&preparer.includes("if p.is_file()}==set(manifest['files'])|{'payload_manifest.json'}")&&driver.includes('actual != set(control["files"]) | {"control.json"}')&&driver.includes("f.is_symlink()"));
  check("new_adapters_data_only_syntax_guard",!/\b(?:subprocess|urllib|requests|socket|os\.system|eval|exec)\b/.test(f["native15_prefix_binding.py"].replace(/^"""[\s\S]*?"""/,""))&&!/\b(?:subprocess|urllib|requests|socket|os\.system|eval|exec)\b/.test(f["source_authority_binding.py"].replace(/^"""[\s\S]*?"""/,"")));
  check("prefix_object_pinning_is_real_hashlib",f["native15_prefix_binding.py"].includes('hashlib.sha256(raw).hexdigest()')&&!f["native15_prefix_binding.py"].includes("BoundOriginalObjectIdentity")&&f["native15_prefix_binding.py"].includes('pin(material[".olean"]) == item["object"]'));


  function stripLean(src){let out="",i=0,depth=0;while(i<src.length){if(depth){if(src.startsWith("/-",i)){depth++;i+=2;}else if(src.startsWith("-/",i)){depth--;i+=2;}else{if(src[i]==="\n")out+="\n";i++;}}else if(src.startsWith("/-",i)){depth=1;i+=2;}else if(src.startsWith("--",i)){const j=src.indexOf("\n",i);i=j<0?src.length:j;}else if(src[i]==='"'){out+='""';i++;while(i<src.length){if(src[i]==="\\"){i+=2;continue;}if(src[i++]==='"')break;}}else out+=src[i++];}return out;}
  const leanImports=src=>Array.from(stripLean(src).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)).flatMap(m=>m[1].trim().split(/\s+/));
  const sources={...input.old_source_bodies,...input.prefix_source_bodies,[target]:source};
  check("all58_actual_source_bodies_available",Object.keys(input.old_source_bodies).length===43&&Object.keys(input.prefix_source_bodies).length===14&&Object.keys(sources).length===58);
  for(const [name,body]of Object.entries(input.old_source_bodies)){check("independent_old_source_raw:"+name,same(pin(body),pickPin(base.materials[name].material[".lean"]))&&pin(body).sha256===spec.dependencies[name].source_sha256);}
  check("current_source_imports_exact",same(leanImports(source),row.imports)&&same(leanImports(audit),[target]));
  check("current_source_and_audit_lexical_no_admission",!/(^|\W)(sorry|admit|native_decide)(?![\w'])|^\s*(?:private\s+|protected\s+)?axiom\s/m.test(stripLean(source)+"\n"+stripLean(audit)));
  const closure=new Set(),todo=[target];
  while(todo.length){const name=todo.pop();if(closure.has(name))continue;check("closure_source_exists:"+name,name in sources);closure.add(name);todo.push(...leanImports(sources[name]).filter(n=>n.startsWith("P196.")));}
  check("full_reachable58_exact_57old1new",same(Array.from(closure).sort(),keys(sources))&&same(keys(spec.dependencies),keys(sources).filter(n=>n!==target)));
  for(const item of pref.modules){const available=new Set([...base.semantic_order,...pref.prefix_order.slice(0,item.index)]);check("prefix_original_import_order:"+item.index,leanImports(sources[item.module]).filter(n=>n.startsWith("P196.")).every(n=>available.has(n)));}
  const staged={},rawStaged={};
  function stage(path,identity,raw){check("staged_unique_safe:"+path,safe(path)&&!(path in staged));staged[path]={bytes:identity.bytes,sha256:identity.sha256};if(raw!==undefined){check("staged_text_pin:"+path,pin(raw).bytes===identity.bytes&&pin(raw).sha256===identity.sha256);rawStaged[path]=raw;}}
  for(const name of ["ten_seven_retry_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py","native15_prefix_binding.py"])stage(name,pin(f[name]),f[name]);
  let copiedOld=0;
  for(const name of base.semantic_order){for(const [suffix,d]of Object.entries(base.materials[name].material)){stage("work/"+name.replace(/\./g,"/")+suffix,d,suffix===".lean"?sources[name]:undefined);copiedOld++;}}
  check("old43_exact91_materials",copiedOld===91);
  for(const item of pref.modules){for(const suffix of [".lean",".olean"]){stage("work/"+item.module.replace(/\./g,"/")+suffix,item.material[suffix],suffix===".lean"?sources[item.module]:undefined);copiedOld++;}}
  check("total57_exact119_materials",copiedOld===119);
  stage("work/"+target.replace(/\./g,"/")+".lean",sourceItem.source,source);
  stage(row.audit_path,sourceItem.audit,audit);
  const requiredSource=new Set(["SOURCE_AUTHORITIES.json"]);
  for(const item of ss.modules){for(const name of [item.packet_file,item.source_file,item.audit_file,item.metadata_file,...item.reviews.map(r=>r.file)])requiredSource.add(name);}
  for(const name of Array.from(requiredSource).sort())if(!name.startsWith("sources/")&&!name.startsWith("audits/"))stage("provenance/"+name,pins[name],f[name]);
  for(const name of Object.keys(base.evidence).sort())stage("provenance/"+name,base.evidence[name],f[name]);
  for(const name of Array.from(new Set([...Object.keys(pref.evidence),pref.root_admission.file])).sort())stage("provenance/"+name,pins[name],f[name]);
  for(const name of ["input.json","ACCEPTED_CONTEXTS.json","ACCEPTED_PREFIX.json"])stage("provenance/"+name,pins[name],f[name]);
  const receipts={
    "provenance/ACCEPTED_CONTEXT_VALIDATION.json":json(f[pref.original_context_receipt_file]),
    "provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json":json(f[pref.original_copy_receipt_file]),
    "provenance/SOURCE_VALIDATION.json":sourceValidation,
    "provenance/NATIVE15_PREFIX_VALIDATION.json":prefixValidation,
    "provenance/NATIVE15_PREFIX_COPY_RECEIPT.json":prefixCopy
  };
  for(const [name,value]of Object.entries(receipts)){const raw=render(value);stage(name,pin(raw),raw);check("model_receipt:"+name,same(value,p.author_model_receipts[name]));}
  function pathOrder(a,b){const x=a.split("/"),y=b.split("/");for(let i=0;i<Math.min(x.length,y.length);i++){if(x[i]!==y[i])return x[i]<y[i]?-1:1;}return x.length-y.length;}
  const ordered=Object.fromEntries(Object.keys(staged).sort(pathOrder).map(k=>[k,staged[k]]));
  check("independent508_staged_members",Object.keys(ordered).length===508&&same(ordered,p.prepared_staged_files));
  const control={schema:"p196-r91-native15-ten-seven-r1-control-v1",status:spec.status,modules:spec.modules,dependencies:spec.dependencies,accepted_imports:spec.accepted_imports,source_authorities:spec.source_authorities,accepted_prefix:spec.accepted_prefix,toolchain:spec.toolchain,checker_commit:spec.checker_commit,runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files:ordered};
  const controlRaw=render(control);
  check("independent_prepared_control_byte_identity",controlRaw===p.prepared_control_raw&&same(pin(controlRaw),p.prepared_control_pin)&&pin(controlRaw).bytes===173828&&pin(controlRaw).sha256==="842d0d4db5f0753a90c5dea3f86c73722c1ff5e86c34a4be372641437ff902e8");
  check("manifest_prepared_control_binding",same(manifest.prepared_control,p.prepared_control_pin));
  check("staged_only_one_new_source_no_new_object",!("work/"+target.replace(/\./g,"/")+".olean"in staged)&&Object.keys(staged).filter(n=>n.startsWith("work/")&&n.endsWith(".olean")).length===57);
  const workflow=f["workflow.template.yml"].split("__PAYLOAD_MANIFEST_SHA256__").join(p.manifest_pin.sha256).split("__PREPARED_CONTROL_SHA256__").join(p.prepared_control_pin.sha256);
  check("whole_rendered_workflow_exact",workflow===p.workflow.content&&same(pin(workflow),pickPin(p.workflow))&&p.workflow.path===p.cfg.workflow);
  check("workflow_exact_scope_branch_serialization_pins",workflow.includes("branches: ["+p.cfg.branch+"]")&&workflow.includes("shell: bash")&&workflow.includes("cancel-in-progress: false")&&workflow.split(p.prepared_control_pin.sha256).length-1===3&&workflow.split(p.manifest_pin.sha256).length-1===1&&!workflow.includes("__PAYLOAD_"));
  check("workflow_readonly_no_ref_publishing",workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write")&&!workflow.includes("git push")&&!workflow.includes("gh api"));
  check("workflow_runtime_same_accepted_archive_only",workflow.includes("/actions/artifacts/17786433755/zip")&&(workflow.match(/\/actions\/artifacts\//g)||[]).length===1&&workflow.includes("if: always()"));
  check("current_python_author_qualification_explicit",p.actual_python_report.python_executed===true&&p.actual_python_report.native_processes===0&&p.actual_python_report.qualification.includes("test-only opaque binary identity")&&p.actual_python_report.qualification.includes("no fake binary")&&p.actual_python_report.qualification.includes("unmodified hashlib pin()"));
  check("current_python_author26_checks",p.actual_python_report.check_count===26&&p.actual_python_report.checks.length===26&&p.actual_python_report.checks.every(x=>x.pass===true));
  const reconstruction=new Function(p.programs.reconstruct_actual_python_data_input+";return reconstructPythonDataInput;")();
  const pythonDataRaw=reconstruction(p);
  check("executed_python_input_exact_reconstructed",same(pin(pythonDataRaw),p.actual_python_input_pin)&&same(pin(pythonDataRaw),pickPin(p.actual_python_input_reconstruction))&&pythonDataRaw.endsWith("\n\n"));
  check("root_scope_no_new_acceptance",p.status.includes("READY")||p.status.includes("FROZEN")||p.status.includes("PROPOSAL"));


  const independentAst=json(input.ast_report_raw);
  check("independent_python_ast_report_raw_pin",pin(input.ast_report_raw).git_blob==="fd190f22814e5a161729ee675c7417db2d34f06c"&&pin(input.ast_report_raw).sha256==="d1c29fcb7fe74153aacba482cbbc5d3e71d1602b2af0fabea6d207d5cfcc7c3c");
  check("independent_actual_python132_checks",independentAst.status==="PASS_AST_AND_SERIALIZATION_NO_PAYLOAD_EXECUTION"&&independentAst.check_count===132&&independentAst.checks.length===132&&independentAst.checks.every(x=>x.pass));
  check("independent_ast65_functions_and_zero_execution",independentAst.unchanged_function_count===65&&independentAst.payload_executions===0&&independentAst.native_processes===0&&independentAst.provider_original_acquisitions===0&&independentAst.ref_mutations===0);
  check("independent_actual_python_control_serialization",same(independentAst.prepared_control,p.prepared_control_pin));
  check("exact_native686_and_run_stage2118",pin(nativeSpan).bytes===686&&pin(nativeSpan).sha256==="dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5"&&independentAst.run_stage.bytes===2118&&independentAst.run_stage.sha256==="a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2");
  check("reviewer_harness_history_retained",input.harness_history.length===2&&input.harness_history.every(x=>x.controller_edited===false&&x.native_processes===0&&x.correction));
  const findingTexts=[
    "This is an inactive controller review. No candidate, branch mutation, Lean/checker run, provider-original acquisition, or theorem acceptance is performed by the reviewer.",
    "The whole proposal is reconstructed from six genuine transfer parts. Its d20d Git identity is computed only; no existing full blob is asserted.",
    "All 715 payload identities and the complete nested tree are reconstructed. The 175 inline bodies are independently hashed; 540 retained references are bound to the actual original Git tree and exact original manifest.",
    "All 548 original payload identities survive. The internal logical payload delta has nine modified paths including its manifest and 167 additions; this is not a claimed repository-wide candidate comparison.",
    "The actual original custody commit is the required primary parent. Root admission318c is a separately pinned semantic acceptance blob, not a substitute Git parent or a collector verdict.",
    "The Root acceptance binds exactly original prefix14/full18 and 42 successful native stages. The original fifteen-target/full19 aggregate remains failed after its forty-third attempted stage.",
    "The new original-prefix adapter checks all 151 evidence text identities, each original per-module row, exact source/audit contract, old43 plus ordered earlier-prefix context, strict stage commands, limits, raw logs, same objects, and standard axioms.",
    "All fourteen prefix source bodies are checked. Object identities are cross-bound to the committed object leaves, original stage receipts, Root admission, and copy descriptors. This review does not fetch or execute the binary object bodies.",
    "The accepted prefix has no original trace files. Only its exact .lean/.olean pairs are restored; no trace is synthesized.",
    "Original UTF-8 prepared control642a and ASCII-escaped run controld87b are distinct raw bodies with equal JSON values. Both encodings reconstruct exactly and retain separate pins.",
    "The original old43 adapter, all216 evidence identities, seven validation-only historical modules, source policy, runtime hydrator, native engine and caps remain unchanged. Validation-only modules are not newly staged as semantic imports.",
    "The one current TenSeven source12296/c967 is tied to actual repair packet449d and Direct80+12. The old177+24 full review supports the unchanged audit; it is not relabeled as a review of the repaired source.",
    "The canonical current metadata is freshly bound to c967 and the repaired packet. The stale original5eef metadata remains preserved as history.",
    "All65 controller replacement recipes and twelve source-adapter replacements reconstruct their exact current text and inverse baseline. The old executable/native implementation remains protected by whole-file or literal span equality.",
    "The driver repeats source, old43 and Root-prefix data validation before execution, requires the complete57-old/one-new import closure, forbids a preexisting new object, and invokes only three native stages for the repaired target.",
    "All43 old source texts were read from immutable Git blobs and hashed solely to reconstruct the complete58-module import graph. No accepted proof was rebuilt or replayed.",
    "The independent preparation model reconstructs508 staged members plus control, all119 accepted source/object/trace copies, five exact validation/copy receipts, and the173828-byte prepared control.",
    "Prepared-control member ordering follows Python path components. The actual Python serialization qualification and its two-terminal-LF executed input are retained rather than normalized away.",
    "The workflow renders to the exact5004-byte artifact, uses explicit bash, pins one manifest and all three control references, runs data preparation/preflight before native, and retains always-on outcome/export/upload steps.",
    "The sole workflow archive fetch hydrates the already accepted runtime17786433755. It is not a new acquisition of the failed original proof archive.",
    "The author's26 Python checks use opaque recorded binary identities only for a data fixture. Real hosted preparation retains hashlib verification of actual fetched binary bytes. The independent review does not promote that fixture into a binary readback.",
    "The original failed TenSeven compile, its diagnostics, absent object/replay/audit, Root original counter history, and author harness corrections remain preserved. No new native success or resource improvement is inferred."
  ];
  findingTexts.push("Independent actual Python AST and serialization checks passed132. All65 protected/inherited function bodies match their baselines, both new adapters have data-only top-level structure, and the complete control serialization matches. No supplied Python module or validator was executed by this reviewer.");
  findingTexts.push("Two independent-checker harness corrections are preserved: compare the Root object identity projection without discarding its extra CRC/path provenance, and recognize the original empty-axiom output form. Neither changes controller/source bytes or represents a native failure.");
  findingTexts.forEach((text,i)=>findings.push({id:i+1,text}));
  return {schema:"p196-support-independent-ten-seven-r1-controller-review-v1",status:"PASS_INDEPENDENT_INACTIVE_CONTROLLER_NATIVE_PENDING",reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",proposal:pin(input.proposal_raw),transfer:input.transfer_pin,source:sourceItem.source,audit:sourceItem.audit,module:target,endpoints:row.endpoints,source_review:sourceItem.reviews[1].pin,required_primary_parent:p.required_primary_parent,original_candidate:p.original_failed_candidate,root_prefix_acceptance:pin(ext.rootAcceptance),scope,checks,check_count:checks.length,findings,finding_count:findings.length,payload:{files:Object.keys(pins).length,inline:175,reused:540,trees:Object.keys(tree.trees).length,subtree:tree.root,internal_modified:mods,internal_added_count:adds.length},prepared_control:pin(controlRaw),manifest:p.manifest_pin,workflow:pickPin(p.workflow),independent_model:{staged_members:Object.keys(ordered).length,old_material_copies:119,closure:Array.from(closure).sort(),receipt_pins:Object.fromEntries(Object.entries(receipts).map(([k,v])=>[k,pin(render(v))]))},external_readbacks:Object.fromEntries(Object.entries(ext).map(([k,v])=>[k,pin(v)])),qualifications:{source_only_controller_review:true,actual_binary_bodies_read:0,old_native_processes:0,new_native_processes:0,provider_original_acquisitions:0,ref_mutations:0,full_proposal_blob_created:false},author_python_qualification:p.actual_python_report.qualification,independent_python:{report:pin(input.ast_report_raw),program:pin(input.ast_program_raw),checks:132,unchanged_functions:65,payload_executions:0},protected_native_spans:{native:pin(nativeSpan),run_stage:independentAst.run_stage},reviewer_harness_history:input.harness_history};
}
