
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}


function verifyTenthR3OriginalEvidence(input) {
 const {run,projection,accepted,approved,source,audit,activePins}=input;
 const checks=[]; const check=(label,ok)=>{checks.push({label,passed:!!ok});if(!ok)throw Error(label);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const module="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport";
 const endpoint=module+".actual196_0001000_ten_eight_eighteen_tenth_support";
 const stem="r64-eight18-tenth-native/";
 const objectPath="P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenTenthSupport.olean";
 const object=projection.files[stem+"objects/"+objectPath];
 check("original run passed at exact reviewed source head",run.status==="passed"&&run.source_commit==="c6de548c2a708b6396e4b6ad13a557afb29feaf6");
 check("active config exact identity",run.pins_sha256===fingerprint(activePins).sha256);
 check("scope exactly 44 accepted inputs, 1 module, 1 endpoint, 3 stages",eq(run.scope,{accepted_inputs:44,new_modules:1,new_endpoints:1,native_stages:3}));
 for(const k of ["old_source_compilations","old_replays","canonical_key_updates","version_probes"])check(k+" remains zero",run[k]===0);
 check("canonical activation absent",run.canonical_activation===false);
 check("three actual native processes only",run.native_processes_started===3&&run.native_launch_attempts===3);
 check("all console byte-projection checks pass",projection.checks.every(c=>c.passed)&&projection.checks.length===491);
 check("nine projected members complete",Object.keys(projection.files).length===9&&projection.terminal.all_expected_members_present&&projection.terminal.missing_files.length===0);
 const sourceCopy=projection.files[stem+"lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenTenthSupport.lean"];
 const auditCopy=projection.files[stem+"lean/Audits/OuterElevenTenEightEighteenTenthSupport.lean"];
 check("whole compiled source identical to independently approved source",sourceCopy.body===source&&fingerprint(source).sha256==="90df13a6de2a0190e8cff95acaef0c49ccae284e26ae318b1ae7b115e6e07c7d");
 check("whole literal audit identical to independently approved audit",auditCopy.body===audit&&fingerprint(audit).sha256==="c6b889bb36ffe82e1c16823c37cdf30dfa5f021b1f51c971940841930330c7ea");
 check("complete original 17 binder/14 premise/5 implication source type retained",approved.original_binders===17&&approved.original_premises===14&&approved.branch_conditions_as_implications===5&&source.includes(approved.full_type));
 check("complete literal endpoint audit retained",audit.includes(approved.full_literal_type));
 check("one exact target",run.targets.length===1&&run.targets[0].module===module&&run.targets[0].status==="passed");
 const target=run.targets[0];check("target source/audit/object identities exact",target.source_sha256===sourceCopy.identity.sha256&&target.audit_sha256===auditCopy.identity.sha256&&target.object_sha256===object.identity.sha256);
 check("original new object byte identity",object.identity.bytes===2828440&&object.identity.sha256==="ccc8fe55290b887ff464d02516c394dc522d755379d8bc5c6d1c409cc0b6638e"&&object.identity.git_blob_sha1==="898ec78c7ea88aa3a354d0004eb296a8a08e380d"&&object.identity.original_zip_mode===420);
 check("only exact three standard endpoint axioms",eq(target.endpoint_axioms,{[endpoint]:["propext","Classical.choice","Quot.sound"]}));
 check("no fabricated replay key or trace",target.trace_sha256===null&&target.canonical_replay_key===null);
 check("44 exact accepted dependency rows",accepted.imports.length===44&&Object.keys(run.accepted_import_snapshot).length===44&&run.accepted_import_count===44);
 for(const row of accepted.imports){const p=row.module.replaceAll(".","/")+".olean";check("accepted original object "+row.module,run.accepted_import_snapshot[p]===row.object.sha256);}
 const stages=["compile","official_replay","imported_audit"];
 check("exact three stage order",eq(run.stages.map(s=>s.stage),stages));
 for(const stage of run.stages){
   check(stage.stage+" exact target succeeded",stage.module===module&&stage.status==="passed"&&stage.returncode===0);
   check(stage.stage+" recorded actual command",Array.isArray(stage.command)&&stage.command.length>0&&stage.cwd=== "/home/runner/work/_temp/r64-eight18-tenth-native/lean");
   check(stage.stage+" exact saved log",projection.files[stem+"evidence/"+stage.log].identity.sha256===stage.log_sha256);
   const p=stage.postcheck;
   check(stage.stage+" all accepted originals unchanged",p.status==="passed"&&p.accepted_import_count===44&&p.actual_link_count===44&&p.restored_objects.status==="passed"&&p.restored_objects.count===44&&p.failures.length===0&&p.mode_failures.length===0);
   check(stage.stage+" original new object unchanged",eq(p.new_object_hashes,{[objectPath]:object.identity.sha256}));
   const rt=p.runtime;
   check(stage.stage+" exact runtime preserved",rt.status==="passed"&&rt.declared_records===5145&&rt.actual_entries===5151&&rt.expected_records_sha256===rt.actual_records_sha256&&rt.missing.length===0&&rt.extra.length===0&&rt.changed.length===0);
 }
 check("source compilation hardening flags retained",["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false","-o"].every(x=>run.stages[0].command.includes(x)));
 check("official checker uses same exact module",run.stages[1].command[0].endsWith("/lean4checker")&&run.stages[1].command[1]===module);
 check("unknown original compiler metadata preserved",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true);
 return {status:"PASS_ORIGINAL_TENTH_R3_CONSOLE_BYTES_AND_NATIVE_RECORDS",checks,total_checks:checks.length,endpoint,original_log_count:1,original_artifact_count:0,archive_custody_still_pending:true,independent_native_execution_here:false,complete_source_type:approved.full_type,complete_literal_audit_type:approved.full_literal_type};
}
