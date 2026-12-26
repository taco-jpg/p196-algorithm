function intakeStrongU0(I,chunkArrays,U,Pako,gitBlob){
 const checks=[],ok=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const R=I.transport,C=I.chunkMap,M=I.members,F=I.fileManifest,orig=I.original;
 ok("exact frozen original identity",eq(R.original,orig)&&eq(C.original,orig)&&eq(M.original,orig)&&eq(F.original,orig));
 ok("first acquisition counts retained",eq(R.original_artifact_acquisitions,{prior:0,current:1,total:1})&&R.artifact_download_attempts===1);
 ok("archival head run and parent bound",R.archival_activation_head===I.activation&&R.archival_run_id===51926616416&&R.archival_run_attempt===1&&R.expected_activation_parent===I.activationParent);
 ok("actual carrier single parent and expected-head ref",I.carrierCommit.parents.length===1&&I.carrierCommit.parents[0].sha===I.activation&&I.carrierRef.object.sha===I.carrier);
 ok("no new proof command and no whole-ZIP storage",R.proof_native_commands===0&&R.mathematical_acceptance===null&&R.original_zip_git_blob===null&&R.original_zip_path===null&&R.computed_original_zip_git_blob_status==="COMPUTED_ONLY"&&!F.files["original-artifact.zip"]);
 ok("fixed four consecutive chunks",C.chunk_count===4&&C.chunks.length===4&&chunkArrays.length===4&&C.bytes===orig.artifact_bytes&&C.sha256===orig.artifact_sha256);
 let offset=0;const archive=new Uint8Array(orig.artifact_bytes);
 for(let i=0;i<4;i++){const ch=C.chunks[i],b=Uint8Array.from(chunkArrays[i]);ok("actual chunk "+i,ch.index===i&&ch.offset===offset&&b.length===ch.bytes&&U.sha256(b)===ch.sha256&&gitBlob(b)===ch.git_blob);archive.set(b,offset);offset+=b.length;}
 const zipSha=U.sha256(archive),zipGit=gitBlob(archive);
 ok("actual concatenated original ZIP identity",offset===7240745&&archive.length===7240745&&zipSha===orig.artifact_sha256&&zipGit===C.computed_original_zip_git_blob&&zipGit===R.computed_original_zip_git_blob);
 const idx=U.indexZip(archive);
 ok("safe bounded original ZIP index",idx.count===78&&idx.count<=133&&idx.uncompressed_bytes===12960516&&idx.uncompressed_bytes<=268435456&&archive.length<=67108864);
 ok("original member and manifest cardinality",M.member_count===78&&M.manifest_pin_count===77&&Object.keys(M.members).length===78);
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
 ok("original artifact manifest native identity",bindings.head===orig.head_sha&&Object.keys(bindings.files).length===77);
 for(const pin of pins){if(pin.path==="artifact-bindings.json")continue;const b=bindings.files[pin.path];ok("original manifest pin "+pin.path,!!b&&b.bytes===pin.bytes&&b.sha256===pin.sha256);}
 const actual=json("actual-run-identity.json"),native=json("native-attempt-result.json"),accepted=json("accepted-targets.json"),mod=json("accepted-modules/"+I.module+".json");
 ok("original native run identity exact",String(actual.github_run_id)===String(orig.run_id)&&String(actual.github_run_attempt)==="1"&&actual.source_commit===orig.head_sha&&actual.full_cohort_acceptance_present===true);
 ok("accepted one-module full2 three stages preserved",accepted.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&accepted.endpoint_count===2&&accepted.explicit_imported_types===2&&accepted.strict_compilations===1&&accepted.official_same_object_replays===1&&accepted.native_processes===3&&native.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&native.native_stage_count===3&&eq(native.completed_modules,[I.module])&&eq(Object.keys(accepted.modules),[I.module]));
 ok("original module accepted payload exact",eq(accepted.modules[I.module],mod)&&mod.status==="STANDALONE_ACCEPTED_MODULE"&&mod.explicit_imported_types===2&&eq(mod.endpoints,I.fullTypes.endpoints)&&mod.source_commit===orig.head_sha);
 const objectPath="actual-target-files/"+I.module.replaceAll(".","/")+".olean";
 const sourcePath="actual-target-files/"+I.module.replaceAll(".","/")+".lean";
 const objectPin=pins.find(x=>x.path===objectPath),sourcePin=pins.find(x=>x.path===sourcePath);
 ok("actual accepted original object bytes",objectPin.bytes===1951856&&objectPin.sha256==="86f2c8cd493c31a9e3bb51db9bf5ae001b940cdbad32e78f2b95da13680dfcef"&&objectPin.git_blob==="ba03a6a3e46fc622598abec4c682f0f788df2c03"&&eq({bytes:objectPin.bytes,sha256:objectPin.sha256},mod.object));
 ok("actual accepted original source",sourcePin.bytes===24585&&sourcePin.sha256==="8c123237fed2ecca29cce500cd2f79db19cdf2cf5d3c9752f4e77fe1fb8912d8"&&sourcePin.git_blob==="bbfecc6da2ede3cf417e14aa123f05ce032381fa"&&mod.source_sha256===sourcePin.sha256);
 const audit=text("actual-imported-audits/ImportedAudit1.lean.txt"),source=text(sourcePath);
 ok("paired original audit identity",U.utf8encode(audit).length===1408&&U.sha256(U.utf8encode(audit))==="1bbef933615befcf744581fc461308114ace82950adce9631600e2abdd1c4559");
 ok("both original input copies unchanged",text("original-target-inputs/"+I.module+"/source.lean.txt")===source&&text("original-target-inputs/"+I.module+"/audit.lean.txt")===audit);
 const examples=[...audit.matchAll(/^example\s*([\s\S]*?)\s*:=/gm)].map(m=>m[1].trim());
 ok("two complete imported types preserved",examples.length===2);
 for(let i=0;i<I.fullTypes.endpoints.length;i++){
   const e=I.fullTypes.endpoints[i],mark="theorem "+e.split(".").pop(),at=source.indexOf(mark),tail=source.slice(at+mark.length),type=tail.slice(0,tail.indexOf(":=")).trim();
   ok("full original source and audit contract "+e,at>=0&&type===I.fullTypes.full_public_types[e]&&examples[i]===type&&I.fullTypes.full_expanded_types[e]===type);
   const axioms=mod.observed_axioms[e];ok("standard original axioms "+e,Array.isArray(axioms)&&axioms.every(x=>["Classical.choice","Quot.sound","propext"].includes(x)));
 }
 const receipts=[];
 for(const [kind,sha] of [["compile","4a9cb32c9b38906daac810ccb0b64aa856ff45abdd4c6fc1503f418cfd85daae"],["replay","0f5759bd93c6bf9606fe89c98255a9f241287e8a3c40663eed40d79aa12d57f9"],["audit","ce0114d1634b0fa05159155b2b8027a7ab4fd08086bc42f9df50e5534448f84b"]]){
   const name="01-"+kind,p="stages/"+name+".json",b=decoded[p],r=json(p);
   ok("original successful receipt "+name,U.sha256(b)===sha&&r.kind===kind&&r.status==="PASS"&&r.returncode===0&&!r.failure&&!r.interrupted&&!r.timed_out&&!r.warning_seen&&r.module===I.module);
   ok("original receipt serial resource scope "+name,r.address_space_limit_bytes===8589934592&&r.cpu_affinity.length===1&&r.environment.LEAN_NUM_THREADS==="1"&&r.environment.KERNEL_REPLAY_JOBS==="1");
   ok("original stage source and object binding "+name,r.source_hashes_after[I.module]===sourcePin.sha256&&r.object_hashes_after[I.module].sha256===objectPin.sha256&&r.object_hashes_after[I.module].bytes===objectPin.bytes);
   if(kind!=="compile")ok("original same object before "+name,r.object_hashes_before[I.module].sha256===objectPin.sha256&&r.object_hashes_before[I.module].bytes===objectPin.bytes);
   const lp="logs/"+name+".log";ok("original stage exact log "+name,U.sha256(decoded[lp])===r.log_sha256);
   receipts.push({name,sha256:sha,git_blob:pins.find(x=>x.path===p).git_blob,status:r.status});
 }
 ok("null trace ledger and canonical key preserved",mod.trace===null&&mod.canonical_replay_key===null&&!mod.ledger_written&&!mod.canonical_verifier_invoked&&!accepted.canonical_verifier_invoked&&!accepted.canonical_replay_ledger_used&&accepted.new_trace_files===0&&accepted.new_ledger_entries===0&&accepted.old_module_builds===0&&accepted.old_module_replays===0);
 for(const [path,expected] of Object.entries(I.expectedControls)){
   const got=I.controlBundle.files[path],b=U.b64decode(got.content);
   ok("executed control exact "+path,got.encoding==="base64"&&b.length===got.bytes&&U.sha256(b)===got.sha256&&gitBlob(b)===got.git_blob&&U.utf8decode(b)===expected);
 }
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-strong-u0-original-cached-byte-intake-v1",status:failures.length?"FAIL":"PASS",original196_status:"UNDECIDED",intake_invocations:1,scope:"Actual immutable Git chunks and original ZIP bytes; no original endpoint or Lean execution.",original:orig,carrier_commit:I.carrier,carrier_prefix:I.carrierPrefix,activation:I.activation,archive_run_id:51926616416,archive_job_id:160545940598,original_artifact_acquisitions:{prior:0,current:1,total:1},cached_git_chunk_reads:4,additional_original_artifact_requests:0,additional_original_job_log_requests:0,archive_bytes:archive.length,archive_sha256:zipSha,computed_original_zip_git_blob:zipGit,whole_zip_git_blob_stored:false,member_count:idx.count,uncompressed_bytes:expanded,member_pins:pins,accepted_module:I.module,original_source:sourcePin,original_object:objectPin,full_original_types:I.fullTypes,stage_receipts:receipts,restore_ready:failures.length===0,restoration_dependencies:json("stages/01-replay.json").direct_dependency_bindings,original_native_status:"PREVIOUSLY_ACCEPTED_UNCHANGED",new_mathematical_credit:0,new_native_commands:0,new_tool_builds:0,trace:null,canonical_replay_key:null,checks,checks_passed:checks.length-failures.length,checks_failed:failures.length,blockers:failures.map(x=>x.name),receipt_phase_note:"The archived transport receipt was saved before ref update and truthfully says NOT_ATTEMPTED. Completed job output and the separately read exact carrier ref establish the later successful update.",qualification:"This preserves and authenticates the original accepted full2 bytes. It does not reprove them or resolve P196."};
}