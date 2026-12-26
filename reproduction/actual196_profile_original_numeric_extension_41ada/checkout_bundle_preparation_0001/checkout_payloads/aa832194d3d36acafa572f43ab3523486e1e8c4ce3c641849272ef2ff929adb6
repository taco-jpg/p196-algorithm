function sha256Bytes(input) {
  const bytes=Array.from(input);
  if(bytes.some(n=>!Number.isInteger(n)||n<0||n>255))throw Error('Invalid byte');
  const length=bytes.length;
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(n,b)=>(n>>>b)|(n<<(32-b));
  bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
  const hi=Math.floor(length/536870912),lo=(length*8)>>>0;
  bytes.push((hi>>>24)&255,(hi>>>16)&255,(hi>>>8)&255,hi&255,(lo>>>24)&255,(lo>>>16)&255,(lo>>>8)&255,lo&255);
  for(let off=0;off<bytes.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((bytes[off+4*i]<<24)|(bytes[off+4*i+1]<<16)|(bytes[off+4*i+2]<<8)|bytes[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const x=w[i-15],y=w[i-2],s0=ro(x,7)^ro(x,18)^(x>>>3),s1=ro(y,17)^ro(y,19)^(y>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let [a,b,c,d,e,f,g,z]=h;
    for(let i=0;i<64;i++){
      const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^((~e)&g))+K[i]+w[i])>>>0;
      const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
      z=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    const v=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])>>>0;
  }
  return {sha256:h.map(n=>n.toString(16).padStart(8,"0")).join(""),bytes:length};
}
function utf8Bytes(text){const out=[];for(const ch of text){const c=ch.codePointAt(0);if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function sha256Text(text){return sha256Bytes(utf8Bytes(text));}

function inspectNativeWitnessEvidenceLimits(V) {
 const checks=[],need=(name,v)=>{checks.push({name,pass:v===true});if(v!==true)throw Error(name);};
 const H=sha256Text,plan=JSON.parse(V.plan),contract=JSON.parse(V.decoderContract),old=JSON.parse(V.failureManifest);
 need("exact producer digest",H(V.producer).sha256===plan.stdout_diagnostic.sha256&&H(V.producer).sha256===contract.producer_sha256);
 need("fixed 23-role producer",contract.fixed_roles.length===23&&plan.stdout_diagnostic.fixed_paths===23);
 need("unchanged bounded stdout",contract.maximum_file_bytes===2097152&&contract.maximum_total_bytes===8388608&&contract.chunk_bytes===3072);
 need("producer overflow explicitly retained in artifact",V.producer.includes("'RETAINED_IN_ARTIFACT_ONLY_SIZE_BOUND'")&&V.producer.includes("'authoritative_full_bytes_remain_in_the_always_retained_original_artifact': True"));
 need("artifact uploader always runs",V.workflow.includes("      - name: Preserve original stage, receipts, and genuine new object\n        if: always()\n        uses: actions/upload-artifact@v4"));
 const pathPart=V.workflow.split("          path: |\n")[1];need("unique upload path block",typeof pathPart==="string");
 const patterns=pathPart.trimEnd().split("\n").map(x=>x.trim()).filter(Boolean);
 const repo="/home/runner/work/p196-algorithm/p196-algorithm/";
 function covers(pattern,path){
   const p=path.startsWith(repo)?path.slice(repo.length):path;
   if(!pattern.includes("*"))return p===pattern||p.startsWith(pattern+"/");
   const re="^"+pattern.split("*").map(x=>x.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")).join("[^/]*")+"$";
   return new RegExp(re).test(p);
 }
 const coverage=contract.fixed_roles.map(row=>{const matched=patterns.filter(p=>covers(p,row.path));need("always retained role "+row.role,matched.length>0);return {...row,upload_patterns:matched};});
 const bodies=old.exact_original_bodies;
 const sum=bodies.reduce((n,x)=>n+x.bytes,0),max=Math.max(...bodies.map(x=>x.bytes));
 need("only already published original descriptors",old.source_commit==="c86ac5e2ae59c251577b719d028f08e7eb75089a"&&old.run_id===51866189308&&bodies.length===19);
 need("earlier observed exact byte total",sum===5747460);
 need("earlier original body bounds",sum<=8388608&&max<=2097152);
 const D="/workspace/scratch/41adaf5a294f/profile_compact_native_witness/compile_repair_0001",G=D+"/official_gate",S=G+"/transport_kernel_verification/ProfileCompactNativeWitness/attempt_0001";
 const mandatory=[
 ["original_strict_receipt",null,"Reuse genuine strict-stage raw bytes and independent compiled-only acceptance; source-level placeholders are insufficient."],
 ["original_strict_log",null,"Preserve raw ordered original compiler output."],
 ["original_strict_source_snapshot",null,"Preserve original repaired source snapshot."],
 ["original_compiled_object",null,"Reuse exact genuine object; never rebuild for export."],
 ["official_plan",G+"/plan.json","Freeze actual strict input maps and closure before activation."],
 ["official_wrapper",G+"/run_first_replay.py","Preserve actual generated wrapper bytes."],
 ["official_execution_review",G+"/independent_replay_review.json","Bind genuine independent execution review."],
 ["official_invocation",G+"/invocations/ProfileCompactNativeWitness.json","Preserve all original before/after protection keys."],
 ["official_receipt",S+"/receipt.json","Preserve original kernel and audit steps."],
 ["official_kernel_log",S+"/official_kernel_replay.log","Preserve exact one target replay output."],
 ["official_audit_query",S+"/AxiomAudit.lean","Preserve original query bytes; do not reconstruct."],
 ["official_audit_log",S+"/imported_axiom_audit.log","Preserve exact ordered one-endpoint output."],
 ["official_hosted_report",null,"Use actual final coordinator path; future source not yet bound."],
 ["original_repaired_runtime_READY",D+"/hosted_runtime/NATIVE_RUNTIME_READY.json","Preserve canonical successful strict runtime evidence separately from historical failed READY."],
 ["fresh_official_runtime_records",D+"/hosted_official_runtime","Retain READY and FAILED records for the new isolated runtime."]
 ].map(([role,path,requirement])=>({role,path,requirement,actual_descriptor:null}));
 return {schema:"p196-native-witness-repaired-official-evidence-export-contract-v1",status:"SOURCE_ONLY_RETENTION_VERIFIED_ACTUAL_SIZES_PENDING",strict_compile_source_commit:V.compileCommit,strict_producer_sha256:H(V.producer).sha256,strict_workflow_sha256:H(V.workflow).sha256,strict_decoder_source_commit:V.decoderCommit,strict_decoder_sha256:contract.decoder_sha256,strict_decoder_review:V.decoderReview,current_stdout:{maximum_file_bytes:2097152,maximum_total_bytes:8388608,chunk_bytes:3072,fixed_roles:23},strict_archive_coverage:coverage,earlier_original_observed_size_baseline:{source_commit:old.source_commit,run_id:old.run_id,manifest_sha256:H(V.failureManifest).sha256,emitted_bodies:19,total_raw_bytes:sum,largest_body_bytes:max,unused_stdout_total_bytes:8388608-sum,only_metadata_read:true,actual_repaired_success_sizes_inferred:false},future_official_required_roles:mandatory,final_official_source_requirements:["Pin a concrete producer and matching independently reviewed decoder before original intake.","Use actual strict object/receipt sizes plus actual strict-plan protection map to assess all required output bodies and duplicate copies before activation.","Every mandatory body must be covered by always-retained artifact paths, including bodies refused by stdout size limits.","Keep future stdout bounds explicit; do not silently lift them or equate provider success with proof acceptance.","If necessary evidence is absent from the sole original stdout intake, prepare a separately reviewed current-artifact evidence-only recovery; do not repeat any proof, decoder, old log or original archive intake."],future_official_producer:null,future_official_decoder:null,actual_full_export_budget:null,all_required_actual_bodies_available:null,checks,check_count:checks.length,source_only:true,subject_calls:0,decoder_calls:0,original_log_reads:0,archive_reads:0,proof_calls:0};
}
