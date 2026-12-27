function finishTransport(input,built,checks,H,R){
 if(checks.checks_failed)throw Error("Cannot seal blocked construction");
 const body=x=>typeof x==="string"?x:x.text,files={...built.files};
 const full={schema:"p196-nine-origin-cache-function-bindings-v1",source_core:null,
  runtime_baseline:input.baseline_source_core,actual_parent:input.publication_parent.sha,actual_data_snapshot:input.snapshot.commit.sha,files:{}};
 for(const name of ["prepare_nine_union91_gate.py","restore_original_members.py","restore_union91.py"]){
  const before=body(input.before[name]),after=files[name],a=R.blocks(before),b=R.blocks(after);
  const am=new Map(a.list.map(x=>[x.name,x])),bm=new Map(b.list.map(x=>[x.name,x]));
  full.files[name]={before:H(before),after:H(after),preamble_before:a.preamble,preamble_after:b.preamble,
   callable_frames:[...new Set([...am.keys(),...bm.keys()])].map(n=>({name:n,before:am.get(n)?.body??null,after:bm.get(n)?.body??null,
    unchanged:am.get(n)?.body===bm.get(n)?.body}))};
 }
 full.new_reader={pin:H(files["git_origin_cache.py"]),complete_source:files["git_origin_cache.py"]};
 files["FUNCTION_BINDINGS.json"]=JSON.stringify(full,null,2)+"\n";
 files["CONTROL_DELTA.json"]=JSON.stringify({schema:"p196-nine-exact-origin-transport-delta-v1",source_core:null,
  actual_parent:input.publication_parent.sha,actual_data_snapshot:input.snapshot.commit.sha,baseline_source_core:input.baseline_source_core,
  frames:built.frames,complete_inverses_verified:true,source_audit_changes:0,source_review_changes:0,
  workflow_changed:false,resources_changed:false,native_stage_changed:false,provider_selection_changed:false,
  source_counts:{modules:9,endpoints:9,providers:91,stages:27,legacy_modules:6,legacy_grafts:111},
  scope_before:JSON.parse(body(input.before["scope.json"])),scope_after:built.scope,
  contract_before:input.contract,contract_after:built.contract,
  old_current_control_counts_historical_only:true,fresh_controls:["Root","R126"],
  authorship:{data_snapshot:"R134",runtime_adapter:"Incoming",independent_review:"R126",first_control:"Root"},
  qualification:"Only historical byte transport changes. Original source/API/acceptance authority remains in unchanged pinned bodies and complete original API records."},null,2)+"\n";
 const rc=JSON.parse(body(input.historical_control_documents["RESTORATION_CONTRACT.json"]));
 if(rc.repair){rc.self_manifest_repair_history=rc.repair;delete rc.repair;}
 rc.transport={status:"SOURCE_ONLY_RUNTIME_PENDING",actual_data_snapshot:input.snapshot.commit.sha,
  current_runtime_core:null,exact_historical_addresses:153,original_api_commits:28,cache_tree:input.snapshot.cache.entry.sha,
  historical_git_fetches:0,original_acceptance_unchanged:true,complete_bytes_sha256_git_blob_required:true,
  caller_caps_unchanged:true,opaque_data_reads_during_preparation:0,saved_log_reads_during_preparation:0,
  source_or_object_rebuilds:0,
  qualification:"The later preflight failure occurred before restoration. This source change makes no claim that the self-manifest restoration already executed."};
 files["RESTORATION_CONTRACT.json"]=JSON.stringify(rc,null,2)+"\n";
 files["RESTORATION_DELTA.json"]=JSON.stringify({schema:"p196-nine-origin-cache-restoration-delta-v1",
  actual_data_snapshot:input.snapshot.commit.sha,restorer_frames:built.frames.filter(x=>x.file.startsWith("restore_")),
  legacy_before:H(body(input.before["restore_original_members.py"])),legacy_after:H(files["restore_original_members.py"]),
  union_before:H(body(input.before["restore_union91.py"])),union_after:H(files["restore_union91.py"]),
  changed_old_legacy_callables:["fetch_commit renamed verify_origin_commit","bound_origin"],
  changed_old_union_callables:["ensure_commit renamed verify_origin_commit","git_member","restore_received original tree lookup"],
  restore_carrier_complete_body_unchanged:true,original_archive_whitelist_unchanged:true,all_caps_unchanged:true,
  source_object_acceptance_context_checks_unchanged:true,original_receiver_tree_guard:"same exact tree from authenticated original API metadata",
  original_acceptance_authority:"Unchanged original saved bodies and byte/hash pins; cache snapshot is transport only.",
  historical_commit_availability_claimed:false,new_original_requests:0,new_intake_requests:0,accepted_proof_processes:0},null,2)+"\n";
 files["AUTHOR_CHECKS.json"]=JSON.stringify(checks,null,2)+"\n";
 files["transport_revision/ORIGIN_READ_ADDRESSES.json"]=JSON.stringify(input.read_addresses,null,2)+"\n";
 files["transport_revision/ORIGINAL_API_METADATA.json"]=JSON.stringify(input.original_metadata,null,2)+"\n";
 files["transport_revision/PUBLICATION_PLAN.json"]=JSON.stringify({schema:"p196-nine-origin-cache-publication-plan-v1",
  status:"PREPARED_UNPUBLISHED_RUNTIME",source_core:null,parent:input.publication_parent.sha,additional_parents:[],
  actual_parent_metadata:input.publication_parent,parent_metadata_readback_qualification:input.publication_parent_authority,
  baseline_commit:input.baseline_source_core,actual_data_snapshot:input.snapshot.commit.sha,
  source_audit_edits:0,workflow_edits:0,ref_mutations:0,native_runs:0,
  current_controls:null,activation_base:null,qualifications:input.tool_notes,
  independent_roles:{first_control:"Root",genuine_control:"R126",data_author:"R134",runtime_author:"Incoming"}},null,2)+"\n";
 files["transport_revision/ARGUMENT.md"]=
 "# Exact historical-origin byte transport\n\n"+
 "The preceding NINE run failed in preflight while Git tried to fetch an old source-review commit. Every mathematical source, audit and review remains unchanged. The data snapshot links the exact existing blobs for 153 historical addresses, with 28 complete original API commit records and every original tree path.\n\n"+
 "The adapter accepts only the exact (original_commit, original_path) map. It validates the original API root-to-leaf chain, the actual published cache-tree binding, all current HEAD leaf modes/types/blob identities/sizes, and complete original byte/SHA256/Git-blob equality on each bounded read. Missing, duplicate, redirected, malformed or mismatched entries reject. No historical commit is fetched or represented as locally available.\n\n"+
 "Current source-core, activation-base and fresh control-report checks continue to use Git. Source/public-type, accepted-record, stage, dependency, original-member, archive, checker, time and memory guards remain outside the bounded transport replacements. The self-manifest restoration function and entire native stage class are byte-identical to the reviewed baseline.\n\n"+
 "The original 17 control roles expand to 20 by adding the reader, immutable snapshot binding and exact cache manifest. The actual DATA author is R134; Incoming authors this runtime. Root and R126 must supply fresh current controls before Root freezes or activates. Previous c822 control counts are historical.\n\n"+
 "Preparation uses UTF-8 source and metadata only. Fourteen opaque payloads and sixteen saved log bodies remain unread by this author. No original endpoint, artifact, proof, native stage or ref action occurred. No CPython execution environment was available; the published JavaScript construction and static checks are separately reproducible.\n";
 files["transport_revision/TOOL_NOTES.json"]=JSON.stringify(input.tool_notes,null,2)+"\n";
 files["CHECKPOINT.md"]="# NINE exact-origin transport preparation\n\nStatus: PREPARED_INACTIVE. The original nine mathematical source/audit/review identities, 91 accepted providers, 27 native stages and all process limits remain unchanged.\n\nThe actual DATA snapshot is "+input.snapshot.commit.sha+"; the sole planned runtime publication parent is its sealed child "+input.publication_parent.sha+". This prepared packet has no runtime source-core commit yet. It replaces unavailable historical Git fetches with an exact current-tree byte cache while retaining original API provenance and every existing acceptance/type/dependency/resource check.\n\nFresh Root and R126 current control reviews are required. Earlier source-control reports remain historical. No workflow activation, original endpoint, artifact payload, saved log body, Lean process or ref write occurred in preparation.\n\nThe complete reproducible packet is under transport_revision/. The strict reader is git_origin_cache.py; its externally pinned DATA binding is ORIGIN_CACHE_BINDING.json. The complete 20-role current review contract is CONTROL_REVIEW_CONTRACT.json.\n";
 return files;
}
