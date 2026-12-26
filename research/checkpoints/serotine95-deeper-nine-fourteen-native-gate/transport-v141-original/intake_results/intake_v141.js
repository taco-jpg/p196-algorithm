function intakeV141(I,chunkArrays,U,Pako,gitBlob){
 const checks=[],ok=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const R=I.transport,C=I.chunkMap,M=I.members,F=I.fileManifest,orig=I.original;
 ok("exact frozen original identity",eq(R.original,orig)&&eq(C.original,orig)&&eq(M.original,orig)&&eq(F.original,orig));
 ok("first acquisition counts retained",eq(R.original_artifact_acquisitions,{prior:0,current:1,total:1})&&R.artifact_download_attempts===1);
 ok("archival head run and parent bound",R.archival_activation_head===I.activation&&R.archival_run_id===51930015829&&R.archival_run_attempt===1&&R.expected_activation_parent===I.activationParent);
 ok("actual carrier single parent and expected-head ref",I.carrierCommit.parents.length===1&&I.carrierCommit.parents[0].sha===I.activation&&I.carrierRef.object.sha===I.carrier);
 ok("no new proof command and no whole-ZIP storage",R.proof_native_commands===0&&R.mathematical_acceptance===null&&R.original_zip_git_blob===null&&R.original_zip_path===null&&R.computed_original_zip_git_blob_status==="COMPUTED_ONLY"&&!F.files["original-artifact.zip"]);
 ok("fixed four consecutive chunks",C.chunk_count===4&&C.chunks.length===4&&chunkArrays.length===4&&C.bytes===orig.artifact_bytes&&C.sha256===orig.artifact_sha256);
 let offset=0;const archive=new Uint8Array(orig.artifact_bytes);
 for(let i=0;i<4;i++){const ch=C.chunks[i],b=Uint8Array.from(chunkArrays[i]);ok("actual chunk "+i,ch.index===i&&ch.offset===offset&&b.length===ch.bytes&&U.sha256(b)===ch.sha256&&gitBlob(b)===ch.git_blob);archive.set(b,offset);offset+=b.length;}
 const zipSha=U.sha256(archive),zipGit=gitBlob(archive);
 ok("actual concatenated original ZIP identity",offset===8069557&&archive.length===8069557&&zipSha===orig.artifact_sha256&&zipGit===C.computed_original_zip_git_blob&&zipGit===R.computed_original_zip_git_blob);
 const idx=U.indexZip(archive);
 ok("safe bounded original ZIP index",idx.count===98&&idx.count<=133&&idx.uncompressed_bytes===15373106&&idx.uncompressed_bytes<=268435456&&archive.length<=67108864);
 ok("original member and manifest cardinality",M.member_count===98&&M.manifest_pin_count===97&&Object.keys(M.members).length===98);
 const decoded={},pins=[];let expanded=0;
 for(const en of idx.entries){
   if(en.bytes>67108864)throw Error("Member limit "+en.path);
   const raw=archive.subarray(en.data_offset,en.data_offset+en.compressed_bytes);let b;
   if(en.method===0)b=raw.slice();
   else{
     const chunks=[];let count=0;const inf=new Pako.Inflate({raw:true,chunkSize:65536});
     inf.onData=part=>{count+=part.length;if(count>en.bytes||count>67108864)throw Error("Expansion limit "+en.path);chunks.push(part);};
     inf.push(raw,true);if(inf.err)throw Error("Raw deflate failure "+en.path+":"+inf.msg);
     b=new Uint8Array(count);let at=0;for(const part of chunks){b.set(part,at);at+=part.length;}
   }
   expanded+=b.length;if(expanded>268435456)throw Error("Aggregate expansion limit");
   const pin={path:en.path,bytes:b.length,sha256:U.sha256(b),git_blob:gitBlob(b),crc32:U.crc32(b).toString(16).padStart(8,"0"),compression:en.method,compressed_bytes:en.compressed_bytes};
   const m=M.members[en.path],f=F.files["members/"+en.path];
   ok("actual original member "+en.path,!!m&&!!f&&pin.bytes===en.bytes&&pin.crc32===en.crc32&&m.bytes===pin.bytes&&m.sha256===pin.sha256&&m.git_blob===pin.git_blob&&m.crc32===pin.crc32&&m.compressed_bytes===en.compressed_bytes&&m.compression===en.method&&m.carrier_path==="members/"+en.path&&f.bytes===pin.bytes&&f.sha256===pin.sha256&&f.git_blob===pin.git_blob);
   pins.push(pin);decoded[en.path]=b;
 }
 ok("all original expanded bytes counted",expanded===idx.uncompressed_bytes&&expanded===M.uncompressed_bytes);
 const text=p=>{if(!decoded[p])throw Error("Missing original member "+p);return U.utf8decode(decoded[p]);},json=p=>JSON.parse(text(p));
 const bindings=json("artifact-bindings.json");
 ok("original artifact manifest native identity",bindings.head===orig.head_sha&&Object.keys(bindings.files).length===97);
 for(const pin of pins){if(pin.path==="artifact-bindings.json")continue;const b=bindings.files[pin.path];ok("original manifest pin "+pin.path,!!b&&b.bytes===pin.bytes&&b.sha256===pin.sha256);}

 const actual=json("actual-run-identity.json"),native=json("native-attempt-result.json"),accepted=json("accepted-targets.json");
 const modules=I.targets.map(t=>t.module);
 ok("original native run identity exact",String(actual.github_run_id)===String(orig.run_id)&&String(actual.github_run_attempt)==="1"&&actual.source_commit===orig.head_sha&&actual.full_cohort_acceptance_present===true);
 ok("accepted three-module full5 nine stages preserved",accepted.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&accepted.endpoint_count===5&&accepted.explicit_imported_types===5&&accepted.strict_compilations===3&&accepted.official_same_object_replays===3&&accepted.native_processes===9&&native.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&native.native_stage_count===9&&eq(native.completed_modules,modules)&&eq(Object.keys(accepted.modules).sort(),modules.slice().sort()));
 const acceptedModules=[];
 for(let mi=0;mi<I.targets.length;mi++){
  const t=I.targets[mi],module=t.module,full=I.fullTypes.find(x=>x.module===module),original=I.originalAcceptedModules.find(x=>x.module===module),mod=json("accepted-modules/"+module+".json");
  ok("original accepted module payload exact "+module,eq(accepted.modules[module],mod)&&eq(mod,original)&&mod.status==="STANDALONE_ACCEPTED_MODULE"&&mod.explicit_imported_types===full.endpoints.length&&eq(mod.endpoints,full.endpoints)&&mod.source_commit===orig.head_sha);
  const objectPath="actual-target-files/"+module.replaceAll(".","/")+".olean",sourcePath="actual-target-files/"+module.replaceAll(".","/")+".lean",objectPin=pins.find(x=>x.path===objectPath),sourcePin=pins.find(x=>x.path===sourcePath);
  ok("actual accepted original object bytes "+module,objectPin.bytes===original.object.bytes&&objectPin.sha256===original.object.sha256&&eq({bytes:objectPin.bytes,sha256:objectPin.sha256},mod.object));
  ok("actual accepted original source "+module,sourcePin.bytes===t.source_bytes&&sourcePin.sha256===t.source_sha256&&sourcePin.git_blob===t.source_git_blob&&mod.source_sha256===sourcePin.sha256);
  const auditPath="actual-imported-audits/ImportedAudit"+(mi+1)+".lean.txt",audit=text(auditPath),src=text(sourcePath),auditPin=pins.find(x=>x.path===auditPath);
  ok("paired original audit identity "+module,U.utf8encode(audit).length===t.audit_bytes&&U.sha256(U.utf8encode(audit))===t.audit_sha256&&gitBlob(U.utf8encode(audit))===t.audit_git_blob);
  ok("both original input copies unchanged "+module,text("original-target-inputs/"+module+"/source.lean.txt")===src&&text("original-target-inputs/"+module+"/audit.lean.txt")===audit);
  const examples=[...audit.matchAll(/^example\s*([\s\S]*?)\s*:=/gm)].map(m=>m[1].trim());
  ok("all complete imported types preserved "+module,examples.length===full.endpoints.length);
  for(let i=0;i<full.endpoints.length;i++){
   const e=full.endpoints[i],mark="theorem "+e.split(".").pop(),at=src.indexOf(mark),tail=src.slice(at+mark.length),type=tail.slice(0,tail.indexOf(":=")).trim();
   ok("full original source and audit contract "+e,at>=0&&type===full.full_public_types[e]&&examples[i]===type&&full.full_expanded_types[e]===type);
   const axioms=mod.observed_axioms[e];ok("standard original axioms "+e,Array.isArray(axioms)&&axioms.every(x=>["Classical.choice","Quot.sound","propext"].includes(x)));
  }
  const receipts=[];
  for(const saved of original.stage_receipts){
   const name=saved.name,kind=name.split("-").slice(1).join("-"),p="stages/"+name+".json",b=decoded[p],r=json(p);
   ok("original successful receipt "+name,U.sha256(b)===saved.sha256&&r.kind===kind&&r.status==="PASS"&&r.returncode===0&&!r.failure&&!r.interrupted&&!r.timed_out&&!r.warning_seen&&r.module===module);
   ok("original receipt serial resource scope "+name,r.address_space_limit_bytes===8589934592&&r.cpu_affinity.length===1&&r.environment.LEAN_NUM_THREADS==="1"&&r.environment.KERNEL_REPLAY_JOBS==="1");
   ok("original stage source and object binding "+name,r.source_hashes_after[module]===sourcePin.sha256&&r.object_hashes_after[module].sha256===objectPin.sha256&&r.object_hashes_after[module].bytes===objectPin.bytes);
   if(kind!=="compile")ok("original same object before "+name,r.object_hashes_before[module].sha256===objectPin.sha256&&r.object_hashes_before[module].bytes===objectPin.bytes);
   const lp="logs/"+name+".log";ok("original stage exact log "+name,U.sha256(decoded[lp])===r.log_sha256);
   receipts.push({name,sha256:saved.sha256,git_blob:pins.find(x=>x.path===p).git_blob,status:r.status});
  }
  ok("module null trace key and no old proof action "+module,mod.trace===null&&mod.canonical_replay_key===null&&!mod.ledger_written&&!mod.canonical_verifier_invoked&&mod.old_module_builds===0&&mod.old_module_replays===0);
  acceptedModules.push({module,original_source:sourcePin,original_object:objectPin,original_audit:auditPin,full_original_types:full,stage_receipts:receipts,restoration_dependencies:json("stages/"+String(mi+1).padStart(2,"0")+"-replay.json").direct_dependency_bindings});
 }
 ok("cohort trace ledger and prior proof boundary",!accepted.canonical_verifier_invoked&&!accepted.canonical_replay_ledger_used&&accepted.new_trace_files===0&&accepted.new_ledger_entries===0&&accepted.old_module_builds===0&&accepted.old_module_replays===0);
 ok("recovered archive success metadata exact",I.archiveRun.id===51930015829&&I.archiveRun.head_sha===I.activation&&I.archiveRun.run_attempt===1&&I.archiveRun.status==="completed"&&I.archiveRun.conclusion==="success"&&I.archiveJobs.jobs.some(j=>j.id===160556663158&&j.status==="completed"&&j.conclusion==="success"));
 for(const [path,expected] of Object.entries(I.expectedControls)){
   const got=I.controlBundle.files[path],b=U.b64decode(got.content);
   ok("executed control exact "+path,got.encoding==="base64"&&b.length===got.bytes&&U.sha256(b)===got.sha256&&gitBlob(b)===got.git_blob&&U.utf8decode(b)===expected);
 }

 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-v141-original-cached-byte-intake-v1",status:failures.length?"FAIL":"PASS",original196_status:"UNDECIDED",intake_invocations:1,scope:"Actual immutable Git chunks and original ZIP bytes; no original endpoint or Lean execution.",original:orig,carrier_commit:I.carrier,carrier_prefix:I.carrierPrefix,activation:I.activation,archive_run_id:51930015829,archive_job_id:160556663158,original_artifact_acquisitions:{prior:0,current:1,total:1},completed_recovery_git_chunk_reads:4,interrupted_prior_saved_git_reads:I.recovery.interrupted_saved_git_chunk_batch,additional_original_artifact_requests:0,additional_original_job_log_requests:0,archive_bytes:archive.length,archive_sha256:zipSha,computed_original_zip_git_blob:zipGit,whole_zip_git_blob_stored:false,member_count:idx.count,uncompressed_bytes:expanded,member_pins:pins,accepted_modules:acceptedModules,restore_ready:failures.length===0,original_native_status:"PREVIOUSLY_ACCEPTED_UNCHANGED",new_mathematical_credit:0,new_native_commands:0,new_tool_builds:0,trace:null,canonical_replay_key:null,checks,checks_passed:checks.length-failures.length,checks_failed:failures.length,blockers:failures.map(x=>x.name),recovery:I.recovery,receipt_phase_note:"The archived transport receipt was saved before ref update and truthfully says NOT_ATTEMPTED. Completed job metadata and the separately read exact carrier ref establish the later successful update.",qualification:"This preserves and authenticates the original accepted full5 bytes. It does not reprove them or resolve P196."};
}
