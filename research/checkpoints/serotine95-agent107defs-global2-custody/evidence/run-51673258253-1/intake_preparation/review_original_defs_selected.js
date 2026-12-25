function defsSha1(input) {
  const n=input.length,size=Math.ceil((n+9)/64)*64,b=new Uint8Array(size);b.set(input);b[n]=128;
  const dv=new DataView(b.buffer);dv.setUint32(size-8,Math.floor(n/0x20000000),false);dv.setUint32(size-4,(n*8)>>>0,false);
  const H=new Uint32Array([0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]),W=new Uint32Array(80),rol=(x,k)=>((x<<k)|(x>>>(32-k)))>>>0;
  for(let off=0;off<size;off+=64){
    for(let j=0;j<16;j++)W[j]=dv.getUint32(off+4*j,false);
    for(let j=16;j<80;j++)W[j]=rol(W[j-3]^W[j-8]^W[j-14]^W[j-16],1);
    let [a,c,d,e,f]=H;
    for(let j=0;j<80;j++){
      let fn,k;if(j<20){fn=(c&d)|((~c)&e);k=0x5a827999;}else if(j<40){fn=c^d^e;k=0x6ed9eba1;}else if(j<60){fn=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{fn=c^d^e;k=0xca62c1d6;}
      const t=(rol(a,5)+fn+f+k+W[j])>>>0;f=e;e=d;d=rol(c,30);c=a;a=t;
    }
    H[0]=(H[0]+a)>>>0;H[1]=(H[1]+c)>>>0;H[2]=(H[2]+d)>>>0;H[3]=(H[3]+e)>>>0;H[4]=(H[4]+f)>>>0;
  }
  return [...H].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function defsGitBlob(bytes,U) {
  const header=U.utf8encode("blob "+bytes.length+"\0"),whole=new Uint8Array(header.length+bytes.length);
  whole.set(header);whole.set(bytes,header.length);return defsSha1(whole);
}

function defsIntakeSpec() {
  return {
  "module": "P196.Agent107FoldedTransducer.Agent107TransducerDefs",
  "original": {
    "run_id": 51673258253,
    "run_attempt": 1,
    "job_id": 159730579168,
    "head_sha": "9ddcaaf16e5b8e665b999b9fb4e72a2efa34c44f",
    "conclusion": "success",
    "artifact_id": 17802723761,
    "artifact_bytes": 29647480,
    "artifact_sha256": "b00a6d9ba41f54c194b4cf50fff7f826062bace09ce021027a4f42842b7b48e6",
    "metadata_checkpoint": "86635387c58d23e34c701d1609c605626af6116c"
  },
  "selected_members": {
    "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean": {
      "bytes": 3209,
      "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
    },
    "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.olean": {
      "bytes": 360240,
      "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
    },
    "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.trace": {
      "bytes": 525,
      "sha256": "77f85669fa3f085a1596aacc26a95d79d56eb40e29a4d2382697f1755b866db1"
    },
    "manifest.json": {
      "bytes": 239792,
      "sha256": "a8e75dc1c83c56e7f5251149b5036b7e398bb4668f156b38c0e761cb05c10be7"
    },
    "verification.json": {
      "bytes": 767844,
      "sha256": "6dc9fa73b77efebce42c39b3d69188935e59db4adfc73fb26b7126a747ea284c"
    },
    "native_replay_ledger_binding.json": {
      "bytes": 383,
      "sha256": "e3f243939dd5c5744de6882be652eacf559dba83da47f4bd14f9e2c515d7e8a2"
    }
  },
  "module_record": {
    "computed_kernel_key": "b9d2a77fc72041cae63204ffe9067debb8e524045e0b64fe9a8f3775ae783686",
    "current_gate_kernel_acceptance": false,
    "files": [
      {
        "bytes": 3209,
        "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean",
        "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
      },
      {
        "bytes": 360240,
        "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.olean",
        "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
      },
      {
        "bytes": 525,
        "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.trace",
        "sha256": "77f85669fa3f085a1596aacc26a95d79d56eb40e29a4d2382697f1755b866db1"
      }
    ],
    "fresh_replay_status": "not_claimed",
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerDefs",
    "object_status": "present",
    "olean_sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878",
    "reported_kernel_key": null,
    "selected_by_report": false,
    "source_matches_report": true,
    "source_sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014",
    "verification_status": "present_unselected_cache_object"
  },
  "accepted_key": "b9d2a77fc72041cae63204ffe9067debb8e524045e0b64fe9a8f3775ae783686",
  "prior_source_commit": "92af573a93dc23479019fd189ca711318fb086a1",
  "source_origin": {
    "commit": "193e097a48df2323611f6f51909dc8e5fb935d16",
    "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean",
    "bytes": 3209,
    "git_blob_sha1": "7742b0b922e0e2de96fa9fba46253f11d211bac2",
    "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
  },
  "full92_report": {
    "repository_path": "docs/audit/active_full_92af_verification.json",
    "commit": "12dc1755e0a2c2ae3a585de7df88a44a18bb52bf",
    "bytes": 4009636,
    "sha256": "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",
    "git_blob_sha1": "fe957dc781a172e73ced728f21e2f10a62d5a337"
  },
  "toolchain": "leanprover/lean4:v4.19.0",
  "compiler_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
  "verifier_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
  "carrier_prefix": "research/checkpoints/serotine95-agent107defs-global2-custody/evidence/run-51673258253-1/original-byte-carrier",
  "transport_controls": {
    "controller": {
      "bytes": 46102,
      "sha256": "053da1236be3b2f74a163a58c1a844836af2b4d09b25af914148e1f391b32f8e",
      "git_blob_sha1": "ab5aaba8519216b64b4acffb3033b404e3b349f9"
    },
    "hook": {
      "bytes": 1340,
      "sha256": "ac7074710cd00e436b128e28713e4c9c0bbeae73815da054721af9b9f48cd785",
      "git_blob_sha1": "9f8db142b21a5f6fe12869f79ec53736d418c809"
    },
    "workflow": {
      "bytes": 2278,
      "sha256": "e94a928e1aaf0ec7c4e9eaac6f09484da137394506f934351e5a319f098bbb85",
      "git_blob_sha1": "80756bf8a9aa543c6e731487929f9ccc99a17c09"
    }
  },
  "transport_control_commit": "504f7edb7c3b69e253fdad054fda38c0b4cfebee",
  "transport_control_review": "6660eb694349293fc7fc5776689035bad699c17d",
  "h2_contract_commit": "e54f8411712a679a707341f11bc735472a19a458",
  "h2_contract_path": "research/checkpoints/serotine95-h-prefix-native-gate/defs-intake-result-contract.json",
  "h2_contract_sha256": "28fcb6589309322f3b4d240553985a936501099bcf3eb127646e187b152f384f"
};
}

function reviewOriginalDefsSelected(input,U) {
  const C=defsIntakeSpec(),checks=[],check=(name,ok)=>{checks.push({check:name,pass:!!ok});if(!ok)throw Error("DEFS_INTAKE: "+name);};
  const normalize=x=>Array.isArray(x)?x.map(normalize):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalize(x[k])])):x;
  const equal=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
  const hex=(x,n)=>typeof x==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(x);
  const safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!/[\x00-\x1f\x7f]/.test(p)&&p.split("/").every(x=>x!==""&&x!=="."&&x!==".."&&x.toLowerCase()!==".git");
  const A=input.actual;
  check("Actual carrier identity supplied",A&&hex(A.carrier_commit,40)&&hex(A.activation_head,40)&&Number.isSafeInteger(A.archival_run_id)&&A.archival_run_id>0&&Number.isSafeInteger(A.archival_job_id)&&A.archival_job_id>0);
  check("No whole ZIP or unselected payload input",!("original_zip_bytes" in input)&&!("unselected_member_bytes" in input)&&!("original_ledger_bytes" in input));
  check("Actual transport run completed successfully",A.run.id===A.archival_run_id&&A.run.head_sha===A.activation_head&&A.run.run_attempt===1&&A.run.status==="completed"&&A.run.conclusion==="success");
  check("Actual transport job completed successfully",A.job.id===A.archival_job_id&&A.job.run_id===A.archival_run_id&&A.job.head_sha===A.activation_head&&A.job.status==="completed"&&A.job.conclusion==="success");
  check("Carrier exact single parent",A.carrier_record.sha===A.carrier_commit&&A.carrier_record.parents.length===1&&A.carrier_record.parents[0].sha===A.activation_head);
  check("Carrier prefix unchanged",A.carrier_prefix===C.carrier_prefix);
  const body=(entry,name,commit,path)=>{
    check(name+" actual locator",entry&&entry.commit===commit&&entry.path===path&&hex(entry.git_blob,40));
    check(name+" byte payload",entry.data instanceof Uint8Array);
    const observed={bytes:entry.data.length,sha256:U.sha256(entry.data),git_blob:defsGitBlob(entry.data,U)};
    check(name+" recomputed Git blob",observed.git_blob===entry.git_blob);
    return observed;
  };
  const parsed={};
  const metaNames={file_manifest:"FILE_MANIFEST.json",transport_receipt:"TRANSPORT_RECEIPT.json",member_map:"ORIGINAL_MEMBERS.json",custody_binding:"DEFS_CUSTODY_BINDING.json",frozen_request:"transport/REQUEST.json",chunk_map:"archive_parts/CHUNKS.json",original_run:"transport/original-run.json",original_job:"transport/original-job.json",original_artifact:"transport/original-artifact.json"};
  const metadataPins={};
  for(const [role,path] of Object.entries(metaNames)){
    const entry=input.metadata[role];metadataPins[role]=body(entry,role,A.carrier_commit,C.carrier_prefix+"/"+path);
    parsed[role]=JSON.parse(U.utf8decode(entry.data));
  }
  const fm=parsed.file_manifest,tr=parsed.transport_receipt,mm=parsed.member_map,cb=parsed.custody_binding,req=parsed.frozen_request,cm=parsed.chunk_map;
  check("Carrier inventory schema",fm.schema==="p196-carrier-file-inventory-v1"&&equal(fm.original,C.original)&&fm.mathematical_acceptance===null);
  check("Inventory excludes only self and receipt",equal(fm.excludes,["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"]));
  check("Inventory bounds",Object.keys(fm.files).length<280&&Object.keys(fm.files).every(safe));
  for(const [role,path] of Object.entries(metaNames)){
    if(role==="file_manifest"||role==="transport_receipt")continue;
    check(role+" exact carrier inventory pin",fm.files[path]&&fm.files[path].bytes===metadataPins[role].bytes&&fm.files[path].sha256===metadataPins[role].sha256&&fm.files[path].git_blob===metadataPins[role].git_blob);
  }
  check("Original run metadata identity",parsed.original_run.id===C.original.run_id&&parsed.original_run.run_attempt===1&&parsed.original_run.head_sha===C.original.head_sha&&parsed.original_run.status==="completed"&&parsed.original_run.conclusion==="success");
  check("Original job metadata identity",parsed.original_job.id===C.original.job_id&&parsed.original_job.run_id===C.original.run_id&&parsed.original_job.head_sha===C.original.head_sha&&parsed.original_job.status==="completed"&&parsed.original_job.conclusion==="success");
  check("Original artifact metadata identity",parsed.original_artifact.id===C.original.artifact_id&&parsed.original_artifact.size_in_bytes===C.original.artifact_bytes&&parsed.original_artifact.digest==="sha256:"+C.original.artifact_sha256&&parsed.original_artifact.workflow_run.id===C.original.run_id&&parsed.original_artifact.workflow_run.head_sha===C.original.head_sha);
  check("Transport receipt original identity",tr.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&equal(tr.original,C.original)&&tr.carrier_prefix===C.carrier_prefix);
  check("Transport observed activation identity",tr.archival_run_id===A.archival_run_id&&tr.archival_run_attempt===1&&tr.archival_activation_head===A.activation_head&&tr.expected_activation_head===A.activation_head);
  check("One transport download zero proof calls",tr.artifact_download_attempts===1&&tr.proof_native_commands===0&&tr.mathematical_acceptance===null);
  check("Original ZIP transport digest and size",tr.original_zip_verified===true&&tr.original_archive_bytes===C.original.artifact_bytes&&tr.original_archive_sha256===C.original.artifact_sha256&&tr.all_original_bytes_preserved===true);
  const archive=fm.files["original-artifact.zip"],archiveMeta=A.archive_metadata;
  check("Original ZIP immutable Git identity",archive&&archive.bytes===C.original.artifact_bytes&&archive.sha256===C.original.artifact_sha256&&hex(archive.git_blob,40)&&archive.git_blob===tr.original_zip_git_blob&&archiveMeta.path===C.carrier_prefix+"/original-artifact.zip"&&archiveMeta.type==="file"&&archiveMeta.size===archive.bytes&&archiveMeta.sha===archive.git_blob);
  check("Chunk map identity",cm.schema==="p196-exact-consecutive-zip-chunks-v1"&&equal(cm.original,C.original)&&cm.original_zip_git_blob===archive.git_blob&&cm.bytes===archive.bytes&&cm.sha256===archive.sha256);
  let chunkTotal=0;check("Exactly fifteen declared consecutive chunks",cm.chunks.length===15&&tr.original_zip_chunk_count===15);
  for(let j=0;j<cm.chunks.length;j++){const p=cm.chunks[j],q=fm.files[p.path];check("Consecutive chunk metadata "+j,p.index===j&&p.offset===chunkTotal&&p.bytes>0&&p.bytes<=2097152&&q&&q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob);chunkTotal+=p.bytes;}
  check("Declared chunks cover complete original ZIP",chunkTotal===C.original.artifact_bytes);
  check("Frozen request identifies reviewed controls",req.status==="FROZEN"&&req.root_control_review==="PASS"&&req.repository==="taco-jpg/p196-algorithm"&&req.branch==="research/serotine95-agent107defs-custody-20261224"&&equal(req.original,C.original)&&req.carrier_prefix===C.carrier_prefix&&req.proof_native_commands===0&&req.artifact_download_attempts===1);
  check("Frozen request actual parent",hex(req.expected_activation_parent_sha,40)&&tr.expected_activation_parent===req.expected_activation_parent_sha);
  const controls={controller:["transport/archive_original.py","controller_sha256"],hook:["transport/expected_head_hook.py","hook_sha256"],workflow:["transport/research-serotine95-agent107defs-archive.yml.txt","workflow_sha256"]};
  for(const [role,[path,requestKey]] of Object.entries(controls)){const p=C.transport_controls[role],q=fm.files[path];check("Reviewed unchanged transport "+role,q&&q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob_sha1&&req[requestKey]===p.sha256);}
  check("Selected member-map schema",mm.schema==="p196-original-global2-directory-and-selected-member-map-v1"&&equal(mm.original,C.original));
  check("Exactly six selected members",mm.selected_member_count===6&&equal(Object.keys(mm.selected_members).sort(),Object.keys(C.selected_members).sort())&&equal(Object.keys(input.selected_members).sort(),Object.keys(C.selected_members).sort()));
  check("Honest verification boundary",mm.selected_member_crc_and_sha256_verified===true&&mm.all_original_member_crc_and_sha256_verified===false&&mm.unselected_member_data_read===false&&mm.all_original_zip_bytes_preserved===true);
  const directory=mm.directory,paths=Object.keys(directory);check("Bounded complete directory metadata",paths.length===mm.original_member_count&&paths.length>0&&paths.length<=2048&&paths.every(safe));
  let directoryBytes=0;
  for(const path of paths){const x=directory[path];check("Directory metadata "+path,Number.isSafeInteger(x.bytes)&&x.bytes>=0&&x.bytes<=67108864&&Number.isSafeInteger(x.compressed_bytes)&&x.compressed_bytes>=0&&x.compressed_bytes<=67108864&&(x.compression===0||x.compression===8)&&hex(x.crc32,8)&&Number.isSafeInteger(x.header_offset)&&x.header_offset>=0);directoryBytes+=x.bytes;}
  check("Actual directory metadata aggregate bound",directoryBytes===mm.uncompressed_directory_bytes&&directoryBytes<=268435456);
  const selectedObserved={};let selectedTotal=0;
  for(const [path,pin] of Object.entries(C.selected_members)){
    const entry=input.selected_members[path],observed=body(entry,"Selected "+path,A.carrier_commit,C.carrier_prefix+"/members/"+path),row=mm.selected_members[path],meta=directory[path],inventory=fm.files["members/"+path];
    check("Original selected size/SHA "+path,observed.bytes===pin.bytes&&observed.sha256===pin.sha256);
    check("Selected CRC "+path,(U.crc32(entry.data)>>>0).toString(16).padStart(8,"0")===row.crc32&&row.crc32===meta.crc32);
    check("Selected original inventory "+path,row.bytes===observed.bytes&&row.sha256===observed.sha256&&row.git_blob===observed.git_blob&&row.carrier_path==="members/"+path&&inventory.bytes===observed.bytes&&inventory.sha256===observed.sha256&&inventory.git_blob===observed.git_blob);
    check("Selected exact directory row "+path,["bytes","crc32","compressed_bytes","compression","header_offset"].every(k=>row[k]===meta[k]));
    selectedObserved[path]={...observed,crc32:row.crc32,commit:A.carrier_commit,path:entry.path};selectedTotal+=observed.bytes;
  }
  check("Exact selected total",selectedTotal===1371993&&tr.selected_uncompressed_bytes===selectedTotal&&tr.selected_member_count===6);
  const decode=path=>JSON.parse(U.utf8decode(input.selected_members[path].data));
  const manifest=decode("manifest.json"),report=decode("verification.json"),ledger=decode("native_replay_ledger_binding.json");
  check("Original Global2 manifest exact",U.sha256(input.selected_members["manifest.json"].data)===C.selected_members["manifest.json"].sha256&&manifest.schema===1&&manifest.project==="Direct196AGlobalTails"&&manifest.source_commit===C.original.head_sha&&manifest.github_sha===C.original.head_sha&&String(manifest.run_id)===String(C.original.run_id)&&String(manifest.run_attempt)==="1");
  check("Original source/toolchain closure",manifest.report_source_commit===C.original.head_sha&&manifest.toolchain===C.toolchain&&manifest.compiler_version_from_report===C.compiler_version&&manifest.gate_status==="passed"&&manifest.source_closure_complete===true&&manifest.object_closure_complete===true);
  check("Exact original Defs record",manifest.module_count===167&&manifest.modules.length===167&&equal(manifest.modules.find(x=>x.module===C.module),C.module_record));
  const allPins=manifest.modules.flatMap(x=>x.files);check("501 unique original module pins",allPins.length===501&&new Set(allPins.map(x=>x.path)).size===501&&mm.original_module_manifest_pin_count===501&&mm.module_manifest_size_checks===501);
  check("Original501 directory sizes",allPins.every(x=>directory[x.path]&&directory[x.path].bytes===x.bytes));
  check("Original report exact",report.source_commit===C.original.head_sha&&report.status==="passed"&&report.toolchain===C.toolchain&&manifest.report_sha256===C.selected_members["verification.json"].sha256&&report.verification_script_sha256===C.verifier_sha256);
  check("Defs remains unselected in Global2",!report.requested_build_modules.includes(C.module)&&!(C.module in report.phases.kernel_replay.accepted_module_keys)&&report.source_modules_sha256[C.module]===C.module_record.source_sha256);
  check("Original ledger binding preserved",ledger.status==="EXACT_OFFICIAL_LEDGER_COPY"&&ledger.source_commit===C.original.head_sha&&String(ledger.run_id)===String(C.original.run_id)&&ledger.report_sha256===manifest.report_sha256&&ledger.accepted_selected_modules===7&&ledger.entries_created_or_modified===false);
  check("Custody record exact",cb.schema==="p196-global2-defs-custody-with-separate-prior-acceptance-v1"&&cb.status==="EXACT_ORIGINAL_CACHED_DEFS_BYTES_BOUND"&&equal(cb.original,C.original)&&equal(cb.original_global2_module_record,C.module_record)&&equal(cb.selected_members,mm.selected_members));
  check("No invented Global2 freshness",cb.global2_fresh_acceptance===false&&cb.fresh_native_execution===0&&cb.mathematical_acceptance===null&&tr.global2_defs_status==="present_unselected_cache_object"&&tr.global2_fresh_replay_status==="not_claimed");
  const sourcePath=C.module_record.files.find(x=>x.path.endsWith(".lean")).path,objectPath=C.module_record.files.find(x=>x.path.endsWith(".olean")).path,tracePath=C.module_record.files.find(x=>x.path.endsWith(".trace")).path;
  const sourceOrigin=body(input.source_origin,"Original193e source",C.source_origin.commit,C.source_origin.path);
  check("Exact193e source pin",sourceOrigin.bytes===C.source_origin.bytes&&sourceOrigin.sha256===C.source_origin.sha256&&sourceOrigin.git_blob===C.source_origin.git_blob_sha1);
  check("Published source equals original193e bytes",U.utf8decode(input.source_origin.data)===U.utf8decode(input.selected_members[sourcePath].data));
  const fullPin=body(input.full92_report,"Original full92 report",C.full92_report.commit,C.full92_report.repository_path);
  check("Original full92 exact report pin",fullPin.bytes===C.full92_report.bytes&&fullPin.sha256===C.full92_report.sha256&&fullPin.git_blob===C.full92_report.git_blob_sha1);
  const full=JSON.parse(U.utf8decode(input.full92_report.data));
  check("Full92 separate accepted source/toolchain",full.status==="passed"&&full.source_commit===C.prior_source_commit&&full.toolchain===C.toolchain&&full.compiler_version===C.compiler_version&&full.verification_script_sha256===C.verifier_sha256);
  check("Full92 phase acceptance",["rules","build","kernel_replay","axioms"].every(k=>full.phases[k].status==="passed"));
  check("Full92 Defs source/accepted key",full.source_modules_sha256[C.module]===sourceOrigin.sha256&&full.phases.kernel_replay.accepted_module_keys[C.module]===C.accepted_key);
  const toolchain=U.utf8encode(C.toolchain),obj=input.selected_members[objectPath].data,trace=input.selected_members[tracePath].data,combined=new Uint8Array(toolchain.length+obj.length+trace.length);
  combined.set(toolchain);combined.set(obj,toolchain.length);combined.set(trace,toolchain.length+obj.length);
  const key=U.sha256(combined);
  check("Actual object/trace/toolchain key",key===C.accepted_key&&key===C.module_record.computed_kernel_key&&key===cb.computed_original_byte_key&&key===tr.defs_original_computed_key);
  check("Separate prior recorded acceptance",cb.separate_prior_full92_recorded_acceptance.accepted_module_key===key&&cb.separate_prior_full92_recorded_acceptance.original_full_report.verified_source_commit===C.prior_source_commit&&cb.separate_prior_full92_recorded_acceptance.source.sha256===sourceOrigin.sha256);
  return {
    schema:"p196-original-global2-defs-independent-intake-v1",status:"ORIGINAL_GLOBAL2_DEFS_BYTE_INTAKE_PASS",module:C.module,carrier_commit:A.carrier_commit,original:C.original,original_module_record:C.module_record,selected_member_pins:C.selected_members,original_computed_key:key,prior_acceptance_source_commit:C.prior_source_commit,
    checks_passed:checks.length,checks_failed:0,checks,new_Lean_compilations:0,new_kernel_replays:0,new_imported_audits:0,new_provider_proof_calls:0,original_zip_transport_digest_and_identity_matched:true,all_selected_crc_sha256_verified:true,original_global2_manifest_exact:true,original_full92_source_and_key_binding_verified:true,global2_fresh_acceptance_claimed:false,ledger_or_trace_constructed:false,
    verification_boundary:{selected_member_payloads:6,selected_member_bytes:selectedTotal,whole_original_zip_bytes_read:false,whole_original_zip_digest_independently_recomputed:false,original_zip_directory_independently_parsed:false,unselected_member_crc_sha256_verified:false,original_global2_ledger_raw_individually_read:false,whole_zip_binding_basis:"Original observed reviewed transport plus immutable Git identity",directory_metadata_bytes:directoryBytes},
    actual_transport:{run_id:A.archival_run_id,job_id:A.archival_job_id,head_sha:A.activation_head,carrier_commit:A.carrier_commit},metadata_pins:metadataPins,selected_member_observations:selectedObserved,source_origin_observed:sourceOrigin,prior_full92_report_observed:fullPin,
    original_zip_pin:{format:"zip",commit:A.carrier_commit,path:C.carrier_prefix+"/original-artifact.zip",git_blob:archive.git_blob,bytes:archive.bytes,sha256:archive.sha256},mathematical_proof_credit:"Original recorded full92 acceptance; no new proof or Global2 fresh replay",
    prepared_control_review:C.transport_control_review,h2_contract_commit:C.h2_contract_commit
  };
}
