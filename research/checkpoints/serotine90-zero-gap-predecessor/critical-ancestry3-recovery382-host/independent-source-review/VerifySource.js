"use strict";
function verifyRecovery382RuntimeSourcePeer(input,U){
  const checks=[];
  function c(name,ok){if(!ok)throw Error(name);checks.push({name,pass:true});}
  const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>stable(a)===stable(b);
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const hash=raw=>U.rawIdentity(U.utf8Encode(raw,33554432));
  function whole(w,label){c("complete body "+label,!!w&&typeof w.body==="string"&&!!w.record);c("whole identity "+label,eq(pin(hash(w.body)),pin(w.record)));return w.body;}
  function def(src,name,indent){const m=new RegExp("^"+" ".repeat(indent)+"def "+name+"\\(","m").exec(src);c("definition "+name+" "+indent,!!m);const end=src.indexOf("\n",m.index)+1;const next=new RegExp("^ {0,"+indent+"}(?:def|class)\\s","m").exec(src.slice(end));const out=src.slice(m.index,next?end+next.index:src.length);c("whole definition span "+name,out.length>40);return out;}
  function has(src,label,parts){for(const p of parts)c(label+" :: "+p,src.includes(p));}
  function ordered(src,label,parts){let last=-1;for(const p of parts){const at=src.indexOf(p,last+1);c(label+" :: "+p,at>last);last=at;}}
  c("exact source-only input",input.schema==="p196-critical-ancestry3-recovery382-independent-host-source-input-v1");
  whole(input.utility,"byte utility");c("fixed utility",input.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const I=JSON.parse(whole(input.complete_author_input,"complete author input")),IX=JSON.parse(whole(input.author_index,"sole author index")),AC=JSON.parse(whole(input.author_checks,"saved483")),AR=JSON.parse(whole(input.author_review,"author review")),OC=JSON.parse(whole(input.output_contract,"output contract"));
  whole(input.author_checker_source,"preserved uninvoked author checker");
  c("exact sole index71e9",input.author_index.record.computed_git_blob==="71e9aa5c884fc0e3ae8ccb4635545236e7db52c4");
  c("saved author483 without replay",AC.status==="PASS_SOURCE_ONLY_COMPLETE_RECOVERY382_HOST"&&AC.count===483&&AC.checks.every(x=>x.pass===true)&&IX.source_gate.invocations===1);
  c("no inherited or actual invocation",Object.values(input.invocations).every(x=>x===0));
  c("authorship disclosure",input.authorship.native_retry_component_and_proof_repair_author===true&&input.authorship.earlier_508_did_not_detect_the_two_git_alias_seams===true&&input.authorship.current_recovery382_host_author==="CurrentGaps");
  const pool={...I.pool};for(const [git,w]of Object.entries(input.additional_producer_bodies)){c("no replacement "+git,!pool[git]);pool[git]=w;}
  c("53 source bodies plus2 producer originals",Object.keys(I.pool).length===53&&Object.keys(pool).length===55);
  for(const [git,w]of Object.entries(pool)){const r=hash(w.body);c("whole pooled source "+git,r.computed_git_blob===git&&eq(pin(r),pin(w.record)));}
  const body=r=>{const g=typeof r==="string"?r:r.computed_git_blob||r.git_blob;c("literal body held "+g,!!pool[g]);return pool[g].body;};
  const pins={host:"668acaa30f51b7e12c020fe462eb2c4083573fca",spec:"5870895794fe8d7ee87c2cf4cfafd06f0b2844c4",workflow:"6eaf96aafd7e39947a6d10298bd6e2209ec10613",activation:"9a9dcafa6cbb39c4821767f15fbeacf9ff99fbf9"};
  for(const[k,g]of Object.entries(pins))c("final selected "+k,I.selected[k].computed_git_blob===g&&eq(pin(I.selected[k]),pin(input.selected[k]))&&eq(pin(IX.selected[k]),pin(I.selected[k])));
  const H=body(pins.host),S=JSON.parse(body(pins.spec)),W=body(pins.workflow),A=JSON.parse(body(pins.activation));
  const oldH=body("b41fb1d3885b58ea5642a230ca7b8829f599f9bd"),oldS=JSON.parse(body("a94ba51e8fc3bcdce28e92d2d0fcb9ff0beb36e2"));
  const olderH=body("6c1a5e4e3e27b37e6afd9c981267adbc866980be"),olderS=JSON.parse(body("acfd6a9f62dc65e6a29bded72f945ec82d1992a3"));
  const N=JSON.parse(body(S.component.scope)),NC=body(S.component.controller),NB=JSON.parse(body(S.component.inactive_binding));
  c("native23171/2954/0def exact",S.component.controller.computed_git_blob==="23171a2b62bc9615f18fd5247d7c6cab1a32bf49"&&S.component.scope.computed_git_blob==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039"&&S.component.inactive_binding.computed_git_blob==="0def1b6c561bbd86a81fb493fc534d6f5deb6f38");
  for(const k of ["component","runtime","foundation","native_limits","native_group_caps","native_prior_debits","counts","producer","compact320","host_binding_export"])c("inherited exact "+k,eq(S[k],oldS[k]));
  c("retained378 literal old current authority",eq(S.retained378,oldS.parent)&&eq(S.retained378_producer,oldS.current_parent_producer));
  c("old376 exact authority with selected source relocation",eq({...S.retained_companion,root_runtime_authority_file:oldS.retained_companion.root_runtime_authority_file},oldS.retained_companion)&&S.retained_companion.root_runtime_authority_file===S.workflow.packet_directory+"/authority/retained376-runtime.original.json");
  c("prior1/154/141",eq(S.native_prior_debits,{attempts:1,wall_seconds:154,cpu_seconds:141})&&eq(N.prior_native_costs,S.native_prior_debits));
  c("1200 group leaves1046/1059",eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(N.native_group_caps,S.native_group_caps)&&1200-154===1046&&1200-141===1059);
  c("target prior[1,0,0]",eq(N.targets.map(t=>t.prior_native_attempts),[1,0,0]));
  c("3modules6endpoints27args9stages",N.counts.fresh_modules===3&&N.counts.new_full_endpoints===6&&N.counts.explicit_arguments===27&&N.counts.native_stages===9);
  c("1/2 then1/8 then4/11",N.counts.retained_parent_objects===1&&N.counts.retained_parent_context_files===2&&N.counts.initial_context_objects===1&&N.counts.initial_context_files===8&&N.counts.final_context_objects===4&&N.counts.final_context_files===11);
  c("accepted dependency and ledger operations zero",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"].every(k=>N.counts[k]===0));
  c("finite literal native caps",S.runtime.regular_file_count===4672&&S.native_limits.virtual_memory_bytes===8589934592&&S.native_limits.threads===1&&S.native_limits.per_audit_wall_seconds===60&&S.native_limits.cleanup_wall_seconds===3);
  const inv=JSON.stringify({...I.inverse,pool:I.pool},null,2)+"\n";
  c("complete inverse original bytes",eq(pin(hash(inv)),pin(input.full_inverse_original_record))&&input.full_inverse_original_record.computed_git_blob==="4ff1c6195130a7d894fb200c859f65bfaba1f41a");
  c("UTF16 positions",I.inverse.position_units==="UTF16_CODE_UNITS");
  let stages=0,positions=0;const afterRows=[];
  for(const pair of I.inverse.pairs){
    const before=pair.before?body(pair.before.record):"",after=body(pair.after.record);
    c("whole after record "+pair.after.path,eq(pin(hash(after)),pin(pair.after.record)));
    if(pair.before)c("whole before record "+pair.before.path,eq(pin(hash(before)),pin(pair.before.record)));
    let work=before;
    for(const st of pair.stages){stages++;const ps=[...st.positions].sort((a,b)=>a-b);positions+=ps.length;
      c("bounded nonoverlapping positions "+pair.after.path+" "+st.label,ps.length>0&&ps.every((p,j)=>Number.isSafeInteger(p)&&p>=0&&p+st.before.length<=work.length&&(!j||p>=ps[j-1]+st.before.length)));
      for(const p of ps.slice().reverse()){c("forward span "+pair.after.path+" "+st.label,work.slice(p,p+st.before.length)===st.before);work=work.slice(0,p)+st.after+work.slice(p+st.before.length);}
    }
    c("whole forward "+pair.after.path,work===after);
    for(const st of pair.stages.slice().reverse()){const ps=[...st.positions].sort((a,b)=>a-b).map((p,j)=>p+j*(st.after.length-st.before.length));for(const p of ps.slice().reverse()){c("reverse span "+pair.after.path+" "+st.label,work.slice(p,p+st.after.length)===st.after);work=work.slice(0,p)+st.before+work.slice(p+st.after.length);}}
    c("whole reverse "+pair.after.path,work===before);afterRows.push(pair.after);
  }
  c("full28pairs28stages28positions",I.inverse.pairs.length===28&&stages===28&&positions===28);
  c("28 unique destinations",new Set(afterRows.map(x=>x.path)).size===28);
  c("45publication plus index46",IX.publication_rows_count===45&&IX.total_paths_including_index===46&&IX.publication_rows.length===45&&new Set(IX.publication_rows.map(x=>x.path)).size===45);
  c("24sources27preflight28runtime",S.source_files.length===24&&S.source_file_count===24&&S.source_preflight_count===27&&IX.source_files===24&&IX.preflight_rows===27&&IX.runtime_files===28);
  const rows=Object.fromEntries(afterRows.map(x=>[x.path,pin(x.record)]));
  for(const row of S.source_files)c("source alias "+row.path,eq(rows[row.path],pin(row)));
  for(const[path,r]of [[S.workflow.controller_path,I.selected.host],[S.workflow.spec_path,I.selected.spec],[S.workflow.inactive_path,I.selected.workflow],[S.workflow.activation_path,I.selected.activation]])c("own source "+path,eq(rows[path],pin(r)));
  for(const row of afterRows){const found=IX.publication_rows.find(x=>x.path===row.path);c("published runtime "+row.path,!!found&&eq(pin(found.record),pin(row.record)));}

  const past={};for(const r of oldS.source_files)past[r.path]=pin(r);past[oldS.workflow.controller_path]=pin(pool["b41fb1d3885b58ea5642a230ca7b8829f599f9bd"].record);past[oldS.workflow.spec_path]=pin(pool["a94ba51e8fc3bcdce28e92d2d0fcb9ff0beb36e2"].record);past[oldS.workflow.inactive_path]=pin(S.current_parent_producer.sources.workflow);
  c("original38226 source rows reconstructed",eq(past,S.current_parent_producer.source_records)&&Object.keys(past).length===26);
  c("old37822 rows remain literal",Object.keys(S.retained378_producer.source_records).length===22&&S.retained378_producer.selected_source_files===22);
  c("old378 exact whole host",eq(pin(S.retained378_producer.sources.host),pin(pool["6c1a5e4e3e27b37e6afd9c981267adbc866980be"].record)));
  c("old378 exact whole spec",eq(pin(S.retained378_producer.sources.spec),pin(pool["acfd6a9f62dc65e6a29bded72f945ec82d1992a3"].record)));
  c("observed382 activation exact",S.current_parent_producer.sources.activation.computed_git_blob==="07e7ad59a95f244a205b589553be966c189cd768");
  const authority=JSON.parse(body(S.parent.root_recovery_authority_record));
  c("complete genuine authority1f36",S.parent.root_recovery_authority_record.computed_git_blob==="1f36b0b7f3e91886736463ee4543e095d1b9e8ef"&&S.root_authority_source_pending===false);
  c("Root9403 and peerb689 exact",S.parent.root_failure_review_record.computed_git_blob==="9403bd4efc429509bf23715a61d8728b35d4a406"&&S.parent.independent_failure_review_record.computed_git_blob==="b689d342700e69639f14056d8a562c3c10375c86");
  c("genuine failed382 execution",S.parent.source_commit==="be76349951d439fa5634f42cbaede6ced1f0ae8c"&&S.parent.base_commit==="74b83e3e71bb571da9b9460922ce34e99cff9ccf"&&S.parent.run_id===52132763856&&S.parent.job_id===161203250398&&S.parent.attempt===1&&S.parent.terminal_conclusion==="failure");
  c("sole physical382 artifact",eq(S.parent.artifact,{id:17985147567,bytes:1225176904,sha256:"c200f58bee53364567f26693a80199392397671993f1790c490cf248671d3819"}));
  c("38284 payload plus binding",S.parent.payload_files===84&&S.parent.regular_files===85&&S.parent.primary_binding_record.computed_git_blob==="55352a46b5dd3dc81ca2de9fa0a22d1c00967ed5"&&S.parent.primary_binding_record.bytes===28372);
  c("378106 payload plus binding",S.retained378.artifact.id===17982840804&&S.retained378.payload_files===106&&S.retained378.regular_files===107);
  c("376 exact separate closed companion",S.retained_companion.artifact.id===17981385223&&S.retained_companion.artifact.bytes===622667940&&S.retained_companion.artifact.id!==S.parent.artifact.id);
  c("Root authority joins producer",eq(authority.producer,S.current_parent_producer.sources)&&eq(authority.artifact,{...S.parent.artifact,name:S.parent.artifact_name})&&eq(authority.primary_binding_record,S.parent.primary_binding_record));
  c("source-order zero qualified not measured",eq(authority.prior_native_costs,S.native_prior_debits)&&authority.new_native_attempts===0&&authority.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"&&S.parent.new_native_attempts_basis===authority.new_native_attempt_qualification);
  c("actual new bytes still unheld",authority.archive_body_held===false&&authority.binding_body_held===false&&authority.host_result_body_held===false&&authority.current_primary_requests===0&&authority.native_admission===false);
  const names=["terminal_jobs","artifacts","source_marker","failure_marker","custody_marker","root_failure_review","independent_failure_review"];
  c("seven exact past originals",eq(Object.keys(authority.originals).sort(),names.slice().sort()));
  for(const name of names)whole(authority.originals[name],"past authority original "+name);
  const markerNames={source_marker:"ANCESTRY3_RECOVERY378_SOURCE",failure_marker:"ANCESTRY3_RECOVERY378_HOST_FAILURE",custody_marker:"ANCESTRY3_RECOVERY378_CUSTODY"};
  for(const[name,prefix]of Object.entries(markerNames)){const raw=authority.originals[name].body;const re=new RegExp("^(?:\\uFEFF)?[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}\\.[0-9]{1,9}Z "+prefix+" (\\{[^\\r\\n]*\\})\\r?\\n?$");c("saved timestamped marker matches literal parser "+name,re.test(raw));}
  for(const p of [S.parent.root_recovery_authority_file,S.retained378.root_recovery_authority_file,S.retained378.root_failure_review_file,S.retained378.independent_failure_review_file,S.retained_companion.root_runtime_authority_file,S.component.native_source_review_file])c("closed pre-intake authority alias "+p,!!rows[p]);
  const gate=def(H,"source_preflight",0),run=def(H,"run",4),v382=def(H,"validate_current382_authority",0),current=def(H,"authenticate_current382",4),retained=def(H,"authenticate_retained378",4),companion=def(H,"authenticate_retained_companion",4),extract=def(H,"extract_runtime_and_foundation_only",4),materialize=def(H,"materialize_runtime",4),prepare=def(H,"prepare_component_binding",4),execute=def(H,"execute_component",4),collector=def(H,"collect",0),close=def(H,"close",4),main=def(H,"main",0);
  has(H,"verified bootstrap",['SPEC_GIT = "'+pins.spec+'"','h = verified_module(HERE/"helpers/custody_transport.py"','r95 = verified_module(HERE/"helpers/exact_r95.py"']);
  c("literal transport/runtime selection",S.transport.record.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"&&S.runtime_helper.record.computed_git_blob==="9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
  c("selected helper paths exact",eq(rows[S.transport.path],pin(S.transport.record))&&eq(rows[S.runtime_helper.path],pin(S.runtime_helper.record)));
  has(gate,"pre-intake guards",['require_parent(spec)','validate_retained378_authority(spec,authority_raw,root_raw,peer_raw)','validate_current382_authority(spec,current_raw)','validate_retained_companion_authority(spec,retained_raw)','== [source["source_commit"],activation["base_commit"]]','{w["active_path"]:"A",w["activation_path"]:"M"}','len(records) == spec["source_preflight_count"] == len(spec["source_files"])+3','"INACTIVE_SOURCE_ONLY"','["show",activation["base_commit"]+":"+path]','"Unbound current clean base/review/clearance"']);
  ordered(run,"single intake then native",["require_parent(self.spec)","shutil.disk_usage(self.tmp).free","self.current_job(token)","self.acquire(token)","self.authenticate_current382(path)","self.materialize_runtime()","self.execute_component()"]);
  c("one acquire call",run.split("self.acquire(token)").length-1===1);
  ordered(v382,"whole marker authentication before parse",['expected_record(identity(body),row["record"]','if name in marker_names:','match = re.fullmatch(pattern,line)','original_json(match.group(1).encode("utf-8")']);
  has(v382,"genuine Root qualification key",['a["new_native_attempt_qualification"]','"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"']);
  c("wrong Root alias removed",!v382.includes('a["new_native_attempts_basis"]'));
  c("whole JSON parse only nonmarker branch",v382.includes('else:\n            originals[name] = original_json(body,'));
  has(current,"physical382 authentication",['p196-critical-ancestry3-recovery378-complete-custody-v1','whole_current378_verified','exact_runtime_archive_verified','receipts/current-component-binding.json','receipts/foundation-copy.original.json','h.TimedSeekReader(stream,self.retained378_record["bytes"],self.remaining)','self.authenticate_retained378(view)','self.current_parent_authenticated = True']);
  has(current,"failed producer boundary",['KeyError','computed_git_blob','component_started','component_closed','native_failure']);
  c("no failed382 admission",S.parent.native_admission===false&&S.parent.fresh_objects_accepted===0&&S.parent.fresh_endpoints_accepted===0);
  c("physical current archive paths",S.paths.archive==="original/current382-primary.zip"&&S.paths.partial==="original/UNVERIFIED-current382-primary.zip");
  c("both distinct original binding paths",S.paths.current_primary_binding==="parent382/artifact-bindings.original.json"&&S.paths.retained378_primary_binding==="parent378/artifact-bindings.original.json");
  has(retained,"two strict schema projections",['expected_record(projected(value["current_carrier_record"]),producer["whole_companion_record"]','expected_record(projected(original_binding["foundation_copy_receipt_record"]),']);
  c("no old unprojected strict native checks",!retained.includes('expected_record(value["current_carrier_record"],')&&!retained.includes('expected_record(original_binding["foundation_copy_receipt_record"],'));
  has(retained,"virtual old archives",['self.retained378_record','self.retained378_authenticated = True','h.TimedSeekReader(retained_stream,producer["whole_companion_record"]["bytes"],self.remaining)','self.authenticate_retained_companion(view)']);
  c("literal exact compact212 selection",extract===def(oldH,"extract_runtime_and_foundation_only",4));
  c("literal original JSON and byte projection helpers",def(H,"original_json",0)===def(oldH,"original_json",0)&&def(H,"native_pin",0)===def(oldH,"native_pin",0));
  has(companion.replace(/\s+/g," "),"closed chain before compact",["self.current_parent_authenticated and self.retained378_authenticated",'self.retained_companion_record == self.spec["retained378_producer"]["whole_companion_record"]',"h.TimedSeekReader(compact_stream","self.extract_runtime_and_foundation_only"]);
  has(materialize,"only local exact runtime",["self.current_parent_authenticated and self.retained378_authenticated","adapter = object.__new__(r95.RuntimeBootstrap)","adapter.extract_runtime(runtime_path)",'{"runtime_archive_endpoint_request_attempts":0}']);
  c("only exact Foundation pair",Object.keys(S.foundation.context).length===2&&S.foundation.source_record.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&S.foundation.object_record.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&S.foundation.object_copy_count===1);
  has(prepare,"physical382 copy plus four retained378 fields",['"current_carrier_record":native_pin(self.archive_record)','"current_recovery_authority_record":self.spec["parent"]["root_recovery_authority_record"]','"retained378_record":self.retained378_record','"retained378_primary_binding_record":self.retained378_primary_binding_record','"retained378_recovery_authority_record":self.spec["retained378"]["root_recovery_authority_record"]','"retained378_virtual":True','"current_native_prior_attempts":1','whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])']);
  has(prepare,"copy remains non-native",['"project_objects_installed":1,"project_files_installed":2','"other_parent_project_objects_installed":0','"native_acceptance_claimed":False','self.component.check_binding(binding,self.scope)']);
  has(NC,"literal native consumer joins",['copy["current_native_prior_attempts"] == s["prior_native_costs"]["attempts"]','pin(copy["current_carrier_record"]) == pin(b["current_carrier_record"])','g.require_identity(self.carrier_record, b["current_carrier_record"]']);

  ordered(execute,"native after current binding and source check",["binding, raw = self.prepare_component_binding()",'for relative, expected in self.source["source_records"].items():',"self.native_phase = True","self.component.Actual196Ancestry3","self.component_started = True","gate.run()","gate.close_receipt(failure)"]);
  has(execute,"protect physical custody and exact source",['self.out/self.spec["paths"]["archive"]','gate.protected_inputs[str(path)] = self.g.file_record(path,limit)','self.out/self.spec["paths"]["retained378_primary_binding"]','self.out/"receipts/current382-parent-validation.json"','whole original current382 primary after native close']);
  c("virtual archive names not registered as physical",!execute.includes("whole_retained378_member")&&!execute.includes("whole_companion_member"));
  has(execute,"success requires complete67",['len(expected_raw) == 67','set(gate.raw_exporter.completed) == expected_raw','not gate.raw_exporter.missing_members','not gate.export_errors']);
  const E=def(H,"export_original_component_binding",0);c("binding exporter whole literal",E===def(oldH,"export_original_component_binding",0));
  const X=S.host_binding_export;
  c("two distinct exact original records",X.schema==="p196-critical-ancestry3-host-original-binding-copy-export-v1"&&X.prefix==="ANCESTRY3_HOST_BINDING"&&X.first_transfer_id===9100000000&&eq(X.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]));
  c("binding protocol exact bounds",X.per_file_bytes===1048576&&X.total_original_bytes===2097152&&X.console_bytes===4194304&&X.chunk_raw_bytes===12288&&X.chunk_base64_bytes===16384&&X.wall_seconds===20&&X.native_raw_members_added===0&&X.missing_originals_synthesized===0);
  c("primary-only67+2",S.output_raw_contract.native_members===67&&S.output_raw_contract.separate_host_binding_members===2&&S.output_raw_contract.complete_primary_only===true&&S.output_raw_contract.optional_output_companion===false&&S.output_raw_contract.whole_current382_primary_preserved===true);
  c("new output remains NULL",S.output_raw_contract.current_artifact===null&&S.output_raw_contract.current_binding_record===null&&S.output_raw_contract.current_native_originals===null);
  has(collector,"collector current role",['p196-critical-ancestry3-recovery382-complete-custody-v1','whole_current382_verified','retained378','current_native_prior_attempts']);
  has(close,"honest partial close",["retained378_authenticated","current_parent_authenticated","self.native_failure","self.foundation_copy_record"]);
  has(main+collector,"separate new marker namespace",["ANCESTRY3_RECOVERY382_SOURCE","ANCESTRY3_RECOVERY382_HOST_FAILURE","ANCESTRY3_RECOVERY382_CUSTODY"]);
  const L=S.limits;
  const limits={parent_max_archive_bytes:2147483648,parent_expanded_bytes:2147483648,parent_regular_files:85,parent_zip_entries:1024,retained378_expanded_bytes:2147483648,retained378_regular_files:107,retained_companion_max_archive_bytes:1073741824,retained_companion_expanded_bytes:1073741824,retained_companion_regular_files:3,compact_expanded_bytes:1610612736,compact_regular_files:212,selected_parent_snapshot_bytes:67108864,minimum_free_bytes_before_intake:12884901888,collection_total_bytes:4294967296,collection_file_limit:4096,collection_wall_seconds:300,prepare_wall_seconds:1800,overall_host_wall_seconds:3300,download_wall_seconds:600};
  for(const[k,v]of Object.entries(limits))c("bounded capacity and time "+k,L[k]===v);
  c("all archive sizes fit exact caps",S.parent.artifact.bytes<L.parent_max_archive_bytes&&S.retained378.artifact.bytes<L.retained378_expanded_bytes&&S.retained_companion.artifact.bytes<L.retained_companion_max_archive_bytes);
  c("all9 future authority slots NULL",Object.keys(S.future).length===9&&Object.values(S.future).every(v=>v===null));
  c("inactive exact new activation",A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null&&A.parent_artifact_id===17985147567);
  c("current activation byte pins",A.controller_git_blob===pins.host&&A.spec_git_blob===pins.spec&&A.workflow_git_blob===pins.workflow);
  has(W,"workflow exact source and least privilege",[pins.host,pins.spec,'persist-credentials: false','contents: read','actions: read','timeout-minutes: 90','cancel-in-progress: false']);
  has(W,"finite execution and original preservation",['ulimit -v 8388608','timeout --signal=TERM --kill-after=3s 3300s','include-hidden-files: true','compression-level: 0','if-no-files-found: error','retention-days: 14',S.paths.output_directory,S.paths.inputs_directory,S.paths.child_work_directory]);
  c("one primary upload plus always collection",W.split("uses: actions/upload-artifact@v4").length-1===1&&W.split("if: always()").length-1===2&&!W.includes("continue-on-error"));
  ordered(W,"source before token before run before preservation",["ancestry3_host.py preflight","GH_TOKEN:","ancestry3_host.py run","ancestry3_host.py collect","uses: actions/upload-artifact@v4"]);
  c("declared contract same prior and group",eq(OC.prior_native_costs,S.native_prior_debits)&&eq(OC.native_group_caps,S.native_group_caps));
  for(const k of Object.keys(pins))c("author review final selected "+k,eq(pin(AR.selected[k]),pin(I.selected[k])));
  return {schema:"p196-critical-ancestry3-recovery382-independent-host-source-checks-v1",status:"PASS_SOURCE_ONLY_NEW382_RUNTIME_AND_COMPLETE_INVERSE",check_count:checks.length,checks,selected:I.selected,author_index:input.author_index.record,full_inverse:input.full_inverse_original_record,counts:{runtime_files:28,preflight_rows:27,selected_sources:24,inverse_pairs:28,inverse_stages:stages,inverse_positions:positions,current382_payloads:84,current382_regular_members:85,retained378_payloads:106,retained378_regular_members:107,native_modules:3,native_endpoints:6,native_arguments:27,native_stages:9,native_originals:67,separate_host_originals:2},prior_native_costs:S.native_prior_debits,native_group_caps:S.native_group_caps,authorship:input.authorship,operations:{independent_source_checker:1,author483_reproduction:0,old_gate_reproduction:0,actual_reader:0,decoder:0,fixture:0,python:0,lean:0,native:0,original_log_endpoint:0,archive_endpoint:0,ref_mutation:0},qualification:"Source-only. Current input bytes remain unacquired; no native result or admission is asserted. Past382 zero new native attempts remains source-order deduction, not a measured zero."};
}
