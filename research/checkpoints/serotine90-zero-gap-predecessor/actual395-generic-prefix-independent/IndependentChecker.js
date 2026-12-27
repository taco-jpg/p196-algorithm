const EXPECTED_ROOTS={
  "original_outer_input": {
    "bytes": 912456,
    "computed_git_blob": "4e7df7f9f1662cf635e2530ec6e0805e7ed10c8b",
    "sha256": "d06040ea7ba3647f1c9df9b1780a35afac22400f747ee629158796943c70ac0c"
  },
  "original_outer_error": {
    "bytes": 718,
    "computed_git_blob": "ebc6a2cf197a4252c873cac0bf29ba9eddfa6c3d",
    "sha256": "1447153941d6276012b5543e3dfb52295454e57d569ef65129504c87efbe81d5"
  },
  "second_outer_error": {
    "bytes": 718,
    "computed_git_blob": "25ceaba771540dfc307f67be7531bba0c9a2b44a",
    "sha256": "f70a90e1c9546098ef76f2392c71f5a91987065b4cb8b1c6d77aa5dca6676684"
  },
  "original_outer_reader": {
    "bytes": 43209,
    "computed_git_blob": "78ec00ec147f01150ef0505423513e18995ebca9",
    "sha256": "e9d76c8cddc93c05c1aacfe1a90e10dc899250fd9d524f81d1cbf4f57e76411d"
  },
  "corrected_outer_reader": {
    "bytes": 43097,
    "computed_git_blob": "c96fa9e0cad389fab05ee1f3dc1c3feee6e8ed14",
    "sha256": "9c21777ce4ad534d06c44bb9d6713d061001b8a3903e9f6a7b91103616799808"
  },
  "outer_correction1": {
    "bytes": 90593,
    "computed_git_blob": "e0b6a6c6c3fbff0c310e0fd638dd33e548210fa8",
    "sha256": "42ffd0d451b0d100beb20e0f8fb8acc4dd29b946950624f1d0226d7ace43d695"
  },
  "outer_correction2": {
    "bytes": 90838,
    "computed_git_blob": "8deab89760a3a6cbee7f633c17862c151285e0ce",
    "sha256": "c4c472d259c43aa748fc45fa21c742b42f9fda62d5fdf5a9cd64ff27d9beb310"
  },
  "outer_result": {
    "bytes": 109136,
    "computed_git_blob": "2673e1a4cf8acba277f983d1140926ab4cd36ee5",
    "sha256": "a16553530dc32f4d77c7f33869fb9fea00f6a2e6e2e9e916d3274b5f9e4b91f6"
  },
  "native_result": {
    "bytes": 455050,
    "computed_git_blob": "35b59d85e933f1b3f1ba43cbb2efe58bb0825c62",
    "sha256": "0389545935979f1a3bee6a6a97839760125903a58fde8f6fd9cba6e387abe7e9"
  },
  "native_reader": {
    "bytes": 63961,
    "computed_git_blob": "0b3e2eec2894ddb590442e21d7ff1bc32431e90c",
    "sha256": "1449ac419ff7b0ead4ce615bd22a2f06ce3c82574131bdb914d4cdd29c16b621"
  },
  "native_controller": {
    "bytes": 27458,
    "computed_git_blob": "af8118189fc6fa5d61b9c6a8d3321217af5eba09",
    "sha256": "fe21aaaa501199b7b767f624476cbd0833a06cb6e201bfa5b2f3e95fdc2cc54c"
  },
  "native_scope": {
    "bytes": 75235,
    "computed_git_blob": "c14bab37835f9813e4a0f6632fbb636e910024af",
    "sha256": "f95641e5e70c613b3d079a8c8aac08b7bb65a16f2489e3832a0385040097eca3"
  },
  "native_inactive": {
    "bytes": 1511,
    "computed_git_blob": "d0152e66c3b04e12fdb9066e9932a5b406f586b5",
    "sha256": "e3eae41358356cbcfe2407c200fd574fdc6d2c953ea74fd03960ecff65272c3b"
  },
  "native_parent_helper": {
    "bytes": 20855,
    "computed_git_blob": "90ece830a846caa2e019dc02c6ffccfaafbe3066",
    "sha256": "37fa3f233046af6510602b26b43f3d1593840d5ff8804bd072c6b87d1d7fae7a"
  },
  "narrow_source_review": {
    "bytes": 4952,
    "computed_git_blob": "7beb0d80e093f395d9afd6bb29a565a4159e3e1e",
    "sha256": "a5d7f6349a09aefe0a39140e764277ca54ad78b25f8e209f49238d979673bc8d"
  },
  "outer_input": {
    "bytes": 912456,
    "computed_git_blob": "0a613d74f29eec9a25aebbe89a0acb531f4bd61b",
    "sha256": "bf53a582bafb88e23f1c6c58928d679429a80134b1daf2264637734b308b9b5f"
  },
  "native_input": {
    "bytes": 412893,
    "computed_git_blob": "c687e7ebff733cee6ce45932935a079c2d21d8b2",
    "sha256": "9cbe318f37bbf6eca8e17b91494c17c00f8fdf3a8187453152591d19fe7f89eb"
  },
  "root_prefix_result": {
    "bytes": 20636,
    "computed_git_blob": "0ab8f571f3ec31b63e0382d53f40b1171f35153c",
    "sha256": "ace168d1697e058375fc433261b6a7e6aa3d7df96283daadef73cd8061ff8b88"
  },
  "root_prefix_checker": {
    "bytes": 7696,
    "computed_git_blob": "ca9a047672107ea2127a4b73e4452b303950e647",
    "sha256": "00839ca29ac3d16aaa0e4b59e4d614327ee0c1ad6d3bde834604e31e1d1f1b35"
  },
  "root_prefix_inverse": {
    "bytes": 22423,
    "computed_git_blob": "30110b70b667d7663967ae637eeafd44bff36da2",
    "sha256": "8a1f7681620d6850d62dcd9baac3c0a7ea024ffe69e4ba08fd108b768542bb5c"
  },
  "root_prefix_review": {
    "bytes": 36878,
    "computed_git_blob": "2ba3a2ccce435217f9ee0adb9286c77a28b735ab",
    "sha256": "3272f20e938d6c25278de322a684978f08e204b21d979d298054fd1214577b6d"
  }
};
function verifyActual395CompletedGenericPrefixIndependent(I,U){
"use strict";
const checks=[];
function need(v,n){if(!v){const e=new Error("Actual395 independent: "+n);e.completed_checks=checks;throw e;}checks.push(n);}
function eq(a,b,n){need(U.equalLosslessValues(a,b),n);}
const keys=o=>Object.keys(o).sort(),id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
function pin(r){need(r&&typeof r==="object","Complete byte identity");const b=r.bytes??r.size,g=r.computed_git_blob??r.git_blob;need(Number.isSafeInteger(b)&&b>=0&&/^[a-f0-9]{40}$/.test(g)&&/^[a-f0-9]{64}$/.test(r.sha256),"Byte/Git/SHA identity");if(r.bytes!==undefined&&r.size!==undefined)eq(r.bytes,r.size,"Byte aliases agree");if(r.computed_git_blob&&r.git_blob)eq(r.computed_git_blob,r.git_blob,"Git aliases agree");return{bytes:b,computed_git_blob:g,sha256:r.sha256};}
function ps(a,b,n){eq(pin(a),pin(b),n);}
function auth(w,n){need(w&&typeof w.body==="string",n+" complete body");eq(id(w.body),pin(w.record),n+" full identity");return w.body;}
function raw(w,n){return U.parseLosslessJSON(auth(w,n)).value;}
function lex(x){if(Number.isSafeInteger(x))return String(x);need(x&&typeof x[U.NUMBER_TAG]==="string"&&typeof x.source==="string","Lossless original numeric lexeme");return x.source;}
function rat(x){const s=lex(x);need(/^[0-9]+(?:\.[0-9]+)?$/.test(s),"Exact nonnegative decimal syntax");const[a,b=""]=s.split(".");return{n:BigInt(a+b),d:10n**BigInt(b.length)};}
function cmp(a,b){const x=rat(a),y=rat(b),n=x.n*y.d-y.n*x.d;return n<0n?-1:n>0n?1:0;}
function ceil(s){const x=rat({[U.NUMBER_TAG]:"decimal-or-exponent",source:s});return Number((x.n+x.d-1n)/x.d);}
const project=c=>Object.fromEntries(Object.entries(c).map(([k,v])=>[k,pin(v)]));
function epoch(c,n){for(const[k,v]of Object.entries(c)){pin(v);need(v.links===1&&v.mode===33060&&Number.isSafeInteger(v.inode)&&Number.isSafeInteger(v.device),n+" readonly complete epoch "+k);for(const f of["ctime_ns","mtime_ns"])need(v[f]?.[U.NUMBER_TAG]==="unsafe-integer"&&/^[0-9]+$/.test(v[f].source),n+" original large-integer "+k+"/"+f);}return c;}
eq(I.schema,"p196-actual395-independent-completed-generic-prefix-input-v1","Current peer input schema");
eq(id(I.utility.body),{bytes:20373,computed_git_blob:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa",sha256:"c2c6b6131c542f09d33e4a0fa45ad6e6cbb05f2bc8ca60b2e0b937b5eb366425"},"Exact byte utility");
eq(keys(I.roots),keys(EXPECTED_ROOTS),"Closed immutable evidence role set");
for(const[k,r]of Object.entries(EXPECTED_ROOTS))eq(id(auth(I.roots[k],k)),r,"Immutable root "+k);
const R=I.roots,J=k=>JSON.parse(R[k].body),E={source_commit:"272c83055083a19e0302ecfdd218ac70cd1200e1",base_commit:"be86617ba671ac9cda272478a66f5ad9c30fbb6a",run_id:52152918145,job_id:161267797124,attempt:1,terminal_outcome:"FAILURE"},E5=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,E[k]]));
const OI=J("outer_input"),OR=J("outer_result"),NI=J("native_input"),NR=J("native_result"),RP=J("root_prefix_result"),RD=J("root_prefix_review"),OI0=J("original_outer_input");
eq(I.expected_execution,E,"Exact observed execution");eq(OI.execution,E,"Outer input identity");eq(OR.execution,E,"Outer result identity");eq(NR.execution,E5,"Native five-field identity");
for(const[k,v]of Object.entries(E))eq(NI.external_expected[k],v,"Native expected "+k);
for(const[k,w]of Object.entries(OI.fixed))auth(w,"Current fixed "+k);
for(const k of["fixed_scope","fixed_binding_template","fixed_parent391_authority","fixed_parent391_peer","fixed_original391_attempt"])auth(NI[k],"Native fixed "+k);
const scope=JSON.parse(NI.fixed_scope.body),spec=JSON.parse(OI.fixed.host_spec.body),parent=JSON.parse(NI.fixed_parent391_authority.body);
eq(pin(OI.fixed.host_source.record).computed_git_blob,"177f731551fdc9edd2ac233021e584b53b22292b","Executed host177f");
eq(pin(OI.fixed.host_spec.record).computed_git_blob,"81b9841ad3bbdad34deeb84aaac4e78c28e1ff78","Executed spec81b");
ps(NI.fixed_scope.record,R.native_scope.record,"Literal scope/body");ps(OI.fixed.native_controller.record,R.native_controller.record,"Literal controller/body");ps(NI.fixed_binding_template.record,R.native_inactive.record,"Literal binding template/body");
eq(scope.prior_native_costs,{attempts:3,wall_seconds:201,cpu_seconds:152},"Original prior3/201/152");eq(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Finite1200 caps");
for(const[k,w]of Object.entries(OI0))if(k!=="source_verifier")eq(w,OI[k],"Only reader metadata changes between original and final input "+k);
eq(OI.source_verifier,R.corrected_outer_reader.record,"Final actual reader c96");eq(NI.source_verifier,R.native_reader.record,"Exact actual native reader0b3e");eq(NI.source_entry,"verifyCriticalAncestryRemainingTwoActual(input,U)","Exact authored native invocation annotation");need(R.native_reader.body.includes("function verifyCriticalAncestryRemainingTwoActual(input, U) {"),"Selected native function declaration");
const h1=J("outer_correction1"),h2=J("outer_correction2");for(const[k,w]of Object.entries({before1:h1.before,after1:h1.after,before2:h2.before,after2:h2.after}))auth(w,"Correction "+k);
eq(h1.before.body.slice(0,h1.position)+h1.inserted_exact+h1.before.body.slice(h1.position+h1.removed_exact.length),h1.after.body,"Whole first inverse");
eq(h2.before.body,h1.after.body,"Both whole source histories chain");eq(h2.before.body.slice(0,h2.position)+h2.after_exact+h2.before.body.slice(h2.position+h2.before_exact.length),h2.after.body,"Whole second inverse");eq(h2.after.body,R.corrected_outer_reader.body,"Exact final selected reader");
need(!h2.after.body.includes("p.recovery_authority_record"),"Final has no obsolete parent field");
need(h2.after.body.includes('U.assertIdentity(norm(p.root_admission_record),FIXED.parent_authority,"Direct root admission uses final authority");'),"Exact Root identity remains");
need(OI.fixed.host_source.body.includes('"current391_authority_record":native_pin(p["root_admission_record"])'),"Corrected operand matches literal producer");
need(!Object.prototype.hasOwnProperty.call(spec.parent,"recovery_authority_record"),"Original schema lacked stale role");
for(const[k,b]of [["original_outer_error",h1.before],["second_outer_error",h2.before]]){const e=J(k);eq(e.verifier,b.record,"Original failure reader "+k);eq(e.genuine_execution,E,"Original failure execution "+k);eq(e.error,"Error: Remaining-two actual outer: Complete byte record","Observed failure "+k);}
eq(J("narrow_source_review").status,"PASS_SOURCE_ONLY_139","Bounded source repair peer retained");
eq(OR.status,"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION","Outer whole-batch qualification");eq(NR.status,"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION","Native whole-batch qualification");eq(NR.full_component_admission,false,"No full native admission");need(OR.native_verifier_ready&&OR.complete_custody,"Genuine custody/bridge complete");
eq(OR.check_count,OR.checks.length,"Outer count after all checks");eq(NR.check_count,NR.checks.length,"Native count exact");
const log=auth(OI.original_log,"Whole original LOG"),jobs=raw(OI.terminal_jobs,"Terminal jobs"),artifacts=raw(OI.artifacts_metadata_original,"Original output metadata");
eq(jobs.total_count,1,"One current job");eq(jobs.jobs.length,1,"One original job body");const job=jobs.jobs[0];for(const[k,v]of Object.entries({id:E.job_id,run_id:E.run_id,run_attempt:E.attempt,head_sha:E.source_commit,conclusion:"failure"}))eq(job[k],v,"Terminal job "+k);
for(const[n,c]of [[3,"success"],[4,"failure"],[5,"success"],[6,"success"]])eq(job.steps.find(s=>s.number===n)?.conclusion,c,"Observed workflow outcome "+n);
eq(OR.original_log_acquisition_requests,1,"One original LOG acquisition");eq(OR.current_output_archive_body_requests,0,"No current output archive body request");eq(OR.current_output_archive_bodies_held,false,"Current output unheld");
eq(OR.whole_current391_verified,true,"Whole input391 authenticated");eq(OR.exact_runtime_archive_verified,true,"Exact runtime authenticated");eq(OR.complete_native49,false,"No synthetic full49");eq(OR.complete_binding_input_export,true,"Both original host records complete");
const ND=JSON.parse(auth(OI.native_decoder,"Saved generic decoder")),BD=JSON.parse(auth(OI.binding_decoder,"Saved separate decoder"));
ps(ND.original_log,OI.original_log.record,"Native decoder wholeLOG");ps(BD.original_log,OI.original_log.record,"Separate decoder wholeLOG");
eq(ND.file_count,31,"31 current native originals");eq(ND.files.length,31,"31 decoded entries");eq(ND.errors,[],"No generic errors");eq(ND.incomplete_transfers,[],"No incomplete transfers");eq(ND.missing_members,[],"No missing retained raw originals");eq(BD.files.length,2,"Two separate originals");eq(BD.incomplete,[],"Separate transfers complete");eq(BD.native_raw_members_added,0,"Separate output not counted native");
const stages=["01-compile","02-replay","03-audit","04-compile"],names=["accepted391-parent-validation.json","attempt-result.json","compiler-before-native.json"];
for(const n of stages){for(const s of["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/"+n+"/"+s);names.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
for(const s of["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/compiler-before-native/"+s);
eq(keys(I.raw_files),names.sort(),"Exact31 original membership");eq(ND.files.map(r=>r.member).sort(),keys(I.raw_files),"Decoded bijection");eq(keys(NI.raw_files),keys(I.raw_files),"Actual native input bijection");
const F=I.raw_files,PJ={},tokens=[];
for(const r of ND.files){const w=F[r.member];auth(w,"Raw "+r.member);ps(w.record,r.record,"Raw extraction pin "+r.member);const b=U.decodeCanonicalBase64(r.base64,33554432);eq(U.rawIdentity(b),pin(w.record),"Whole raw byte identity "+r.member);eq(U.utf8Decode(b),w.body,"Raw complete body "+r.member);eq(U.encodeCanonicalBase64(b),r.base64,"Canonical transport "+r.member);ps(NI.raw_files[r.member].record,w.record,"Native input pin "+r.member);eq(NI.raw_files[r.member].base64,r.base64,"Same native input original "+r.member);for(const[m,label]of [[NI.external_expected.raw_file_records,"expected"],[OR.native_raw_records,"outer"],[NR.raw_records,"native"]])ps(m[r.member],w.record,label+" raw map "+r.member);if(r.member.endsWith(".json")){const p=U.parseLosslessJSON(w.body);PJ[r.member]=p.value;tokens.push({member:r.member,number_tokens:p.number_tokens});}}
const read=n=>{need(Object.prototype.hasOwnProperty.call(PJ,n),"Required original "+n);return PJ[n];};

const bw=BD.files.find(r=>r.member==="receipts/current-component-binding.json"),vw=BD.files.find(r=>r.member==="receipts/host-current391-input-validation.json");need(bw&&vw,"Both distinct binding/input originals");
eq(bw.transfer_id,9400000000,"Binding transferID");eq(vw.transfer_id,9400000001,"Input transferID");const b=raw(bw,"Original current binding"),v=raw(vw,"Original current input validation");
eq(BD.reports.length,1,"One complete separate report");const report=BD.reports[0].report;
eq(report.schema,"p196-critical-ancestry-remaining2-host-original-binding-input-export-v1","Separate report schema");eq(report.status,"BOTH_CURRENT_BINDING_AND_INPUT_VALIDATION_ORIGINALS_EXPORTED","Both export status");eq(report.export_errors,[],"Export errors empty");eq(report.missing_originals,[],"No missing original");eq(report.source_commit,E.source_commit,"Report current source");eq(report.run_id,String(E.run_id),"Report run");eq(report.attempt,String(E.attempt),"Report attempt");
for(const k of["native_raw_members_added","provider_requests","native_processes","original_bytes_rewritten","missing_originals_synthesized"])eq(report[k],0,"Separate report zero "+k);
for(const w of[bw,vw]){ps(report.files[w.member],w.record,"Exact export record "+w.member);ps(OR.separate_original_records[w.member],w.record,"Exact outer separate record "+w.member);}
const bridge=JSON.parse(JSON.stringify(OR.native_input_bridge));bridge.host_actual_output_review=R.outer_result.record.computed_git_blob;eq(NI.external_expected,bridge,"All22 native expected fields join genuine outer output");
eq(NI.external_expected.component_binding_original,{record:bw.record,body:bw.body},"Original binding bytes reach native");eq(NI.external_expected.host_input_validation_original,{record:vw.record,body:vw.body},"Original input-validation bytes reach native");
for(const[k,x]of Object.entries(E5))eq(b[k],x,"Binding current "+k);
eq(b.schema,"p196-critical-ancestry3-remaining2-after391-run-binding-v1","Binding schema");eq(b.state,"ROOT_BOUND_AUTHENTICATED_CURRENT391_ACCEPTED_PREFIX_FOR_REMAINING_TWO","Binding state");eq(b.current_native_prior_attempts,3,"Binding prior attempts3");eq(b.provider_requests_by_component,0,"No native provider");eq(b.accepted_dependency_native_runs,0,"No accepted dependency native");
ps(b.controller_record,R.native_controller.record,"Binding exact native controller");ps(b.scope_record,R.native_scope.record,"Binding exact scope");ps(b.host_input_validation_record,vw.record,"Binding exact input original");ps(b.root_parent_admission_record,NI.fixed_parent391_authority.record,"Binding accepted Root391");ps(b.independent_parent_review_record,NI.fixed_parent391_peer.record,"Binding accepted peer391");
eq(v.schema,"p196-critical-ancestry3-current391-input-validation-v1","Direct input schema");eq(v.status,"WHOLE391_AUTHENTICATED_ACCEPTED_FIRST_CONTEXT_2_OBJECTS_5_FILES_SELECTED","Direct accepted391 status");eq(v.current_execution,E5,"Input current execution");eq(v.input_file_count,41,"Direct41 input count");eq(keys(v.input_records_excluding_this_receipt).length,40,"40 inputs plus original validation");
eq(v.prior_native_costs,scope.prior_native_costs,"Input original prior");eq(v.native_group_caps,scope.native_group_caps,"Input original caps");ps(v.root_admission_record,NI.fixed_parent391_authority.record,"Input exact Root");ps(v.current391_authority_record,v.root_admission_record,"Corrected current391 alias exact");ps(v.independent_review_record,NI.fixed_parent391_peer.record,"Input exact peer");eq(v.current_carrier_record,b.current_carrier_record,"Input same physical current391 bytes");eq(v.whole_current_carrier_custody,b.whole_current_carrier_custody,"Input same protected whole carrier path");
need(v.all_original_members_authenticated&&v.failed_second_object_installed===false&&v.native_acceptance_claimed===false,"Input custody grants no failed native credit");
for(const k of["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_endpoint_requests","historical_archive_extractions","native_processes_by_reader","provider_requests_by_native_component"])eq(v[k],0,"Input zero "+k);
const P=read("accepted391-parent-validation.json"),A=read("attempt-result.json"),C=read("compiler-before-native.json");
eq(P.schema,"p196-critical-ancestry3-accepted391-parent-validation-v1","Parent receipt schema");eq(P.status,"AUTHENTICATED_ORIGINAL391_FIRST_TRIPLE_RESTORED_TWO_OBJECTS_FIVE_FILES","Parent restoration status");ps(P.current_input_validation_record,vw.record,"Native parent receipt exact host original");ps(P.root_admission_record,NI.fixed_parent391_authority.record,"Native parent Root");ps(P.independent_review_record,NI.fixed_parent391_peer.record,"Native parent peer");
eq(project(P.restored_parent_context_epoch),project(scope.parent391.accepted_context),"Only exact accepted five bytes restored");eq(project(P.restored_parent_context_epoch),project(parent.accepted_context),"Restoration accepted391 authority");
eq(P.original_stage03_context,v.original_stage03_context,"Historical nine-file epoch remains complete");eq(P.parent_execution,parent.execution,"Historical391 execution");ps(P.original_stage03_record,parent.original_stage03_record,"Exact historical stage03 from authenticated parent authority");ps(P.original_stage03_record,scope.parent391.native_original_records["stage-results/03-audit.json"],"Historical stage03 scope member map");eq(keys(P.original_stage03_context).length,9,"Historical whole9");eq(keys(P.restored_parent_context_epoch).length,5,"Restored accepted5");eq(P.accepted_first_object_preserved,true,"Accepted first object preserved");eq(P.new_source_audit_files,4,"Four new source/audit texts");
for(const k of["accepted_dependency_audits","accepted_dependency_compiles","accepted_dependency_replays","historical_archive_extractions","provider_requests_by_component"])eq(P[k],0,"Parent native receipt zero "+k);
eq(P.canonical_ledger_written,false,"Parent no canonical write");
const t=scope.targets[0],u=scope.targets[1],module=t.module;
eq(module,"P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction","Completed generic module");eq(t.audit_example_arities,[5,5,0],"Full5/full5/full0");eq(t.primary_explicit_arguments,10,"Full10 explicit arguments");
for(const row of scope.targets)for(const r of[row.source,row.audit]){auth(I.source_files[r.path],"Literal source "+r.path);ps(I.source_files[r.path].record,r,"Exact source/audit pin "+r.path);}
const source=I.source_files[t.source.path].body,audit=I.source_files[t.audit.path].body,imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
eq(imports(source),t.imports,"Exact source imports");eq(imports(audit),[module],"Imported full audit binds compiled module");
for(const[i,s]of t.full_statements.entries()){need(source.includes(s.public_header+" := by"),"Whole public header "+s.endpoint);need(audit.includes(s.full_block),"Whole full audit "+s.endpoint);need(s.full_block.includes(s.full_call),"Full caller "+s.endpoint);eq(s.explicit_arguments,[5,5,0][i],"Binder count "+s.endpoint);eq(s.arguments.length,s.explicit_arguments,"All binders present "+s.endpoint);eq(s.argument_names,s.arguments.map(x=>x.name),"Binder order "+s.endpoint);eq(s.audit_git_blob,t.audit.git_blob,"Audit full statement provenance "+s.endpoint);}
eq((audit.match(/^example\b/gm)||[]).length,3,"Three full audit examples");eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.source_print_names,"Source exact print names");eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.audit_axiom_endpoints,"Qualified audit queries");
const runtime=NI.external_expected.materialization_paths.runtime_root,cwd=NI.external_expected.runner_temp+"/"+scope.paths.work_directory+"/context",lean=runtime+"/"+scope.runtime.lean_relative_path,checker=runtime+"/"+scope.runtime.checker_relative_path,flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
eq(b.runtime_root,runtime,"Actual runtime path");eq(b.input_root,NI.external_expected.materialization_paths.input_root,"Actual input path");eq(b.whole_current_carrier_custody,NI.external_expected.materialization_paths.whole_current_carrier_custody,"Actual protected carrier path");
const cmd=n=>n==="compiler-before-native"?[lean,"--version"]:n==="02-replay"?[checker,"-v",module]:n==="03-audit"?[lean,...flags,"--root="+cwd,t.context_audit]:[lean,...flags,"--root="+cwd,"-o",(n==="04-compile"?u:t).context_object,(n==="04-compile"?u:t).context_source];
const processCosts=[];
for(const n of["compiler-before-native",...stages]){
 const p=read("stages/"+n+"/process-result.json"),s=read("stages/"+n+"/started.json"),ok=n!=="04-compile";
 eq(p.schema,"p196-original18-owned-stage-result-v1","Process schema "+n);eq(s.schema,"p196-original18-owned-stage-start-v1","Start schema "+n);eq(s.status,"STARTED","Original started "+n);eq(p.name,n,"Process name "+n);eq(s.name,n,"Start name "+n);eq(p.source_commit,E.source_commit,"Process source "+n);eq(p.command,cmd(n),"Strict command "+n);eq(p.cwd,cwd,"Context cwd "+n);
 for(const k of["command","cwd","environment","timeout_seconds","overall_remaining_seconds","cpu_remaining_seconds","cpu_affinity","virtual_memory_bytes","default_stack_unchanged","source_commit","raw_stdout","raw_stderr"])eq(s[k],p[k],"Started/result identical "+n+"/"+k);
 eq(p.virtual_memory_bytes,8589934592,"8GiB "+n);need(p.cpu_affinity.length===1&&Number.isSafeInteger(p.cpu_affinity[0]),"One CPU "+n);
 const env={KERNEL_REPLAY_BATCH_SIZE:"1",KERNEL_REPLAY_JOBS:"1",LC_ALL:"C",LEAN_NUM_THREADS:"1",LEAN_PATH:cwd,LEAN_SYSROOT:runtime+"/runtime/toolchain",PATH:runtime+"/runtime/toolchain/bin:"+NI.external_expected.os_defpath,TMPDIR:NI.external_expected.runner_temp};
 for(const[k,x]of Object.entries(env))eq(p.environment[k],x,"Strict environment "+n+"/"+k);eq(keys(p.environment),[...keys(env),"RUNNER_TRACKING_ID"].sort(),"Exact environment keys "+n);need(p.environment.RUNNER_TRACKING_ID.startsWith("github_"),"Original runner tracking "+n);
 need(cmp(p.overall_remaining_seconds,0)>0&&cmp(p.overall_remaining_seconds,999)<=0,"Charged remaining wall "+n);need(cmp(p.cpu_remaining_seconds,0)>0&&cmp(p.cpu_remaining_seconds,1048)<=0,"Charged remaining CPU "+n);
 const cap=n==="compiler-before-native"?30:n==="03-audit"?60:1800;eq(cmp(p.timeout_seconds,cmp(p.overall_remaining_seconds,cap)<0?p.overall_remaining_seconds:cap),0,"Exact finite min timeout "+n);need(cmp(p.elapsed_seconds,0)>=0&&cmp(p.elapsed_seconds,p.timeout_seconds)<=0,"Original bounded elapsed "+n);need(cmp(p.aggregate_wall_seconds,0)>=0&&cmp(p.aggregate_wall_seconds,A.native_costs.current_wall_seconds)<=0,"Original bounded aggregate "+n);
 for(const[k,x]of Object.entries({raw_streams_complete:true,timed_out:false,stream_limit_exceeded:false,warning_seen:false,default_stack_unchanged:true,residual_group_after_leader_exit:false,cleanup_error:null,interrupted_signal:null}))eq(p[k],x,"Process preserved control "+n+"/"+k);
 eq(p.status,ok?"PASS":"FAILED","Original process status "+n);eq(p.returncode,ok?0:1,"Original return code "+n);eq(p.failure,null,"No process exception invented "+n);
 for(const stream of["stdout","stderr"]){ps(p[stream],F["stages/"+n+"/"+stream+".bin"].record,"Original whole stream "+n+"/"+stream);eq(p["raw_"+stream],stream+".bin","Raw stream name "+n+"/"+stream);eq(p[stream].links,1,"Original stream owned "+n+"/"+stream);for(const k of["ctime_ns","mtime_ns"])need(p[stream][k]?.[U.NUMBER_TAG]==="unsafe-integer","Lossless original stream "+n+"/"+stream+"/"+k);}
 eq(F["stages/"+n+"/stderr.bin"].body,"","Exact empty stderr "+n);processCosts.push({name:n,record:F["stages/"+n+"/process-result.json"].record,elapsed_seconds:lex(p.elapsed_seconds),aggregate_wall_seconds:lex(p.aggregate_wall_seconds),timeout_seconds:lex(p.timeout_seconds),cpu_remaining_seconds:lex(p.cpu_remaining_seconds),returncode:p.returncode});
}

eq(C.schema,"p196-original18-exact-compiler-observation-v1","Compiler original schema");eq(C.status,"EXACT_VERSION_PASSED","Compiler version accepted");eq(C.phase,"before-native","Only before observation");eq(C.command,[lean,"--version"],"Compiler original argv");eq(C.process,read("stages/compiler-before-native/process-result.json"),"Whole compiler original process");eq(C.version,scope.runtime.expected_version,"Exact R95 version");eq(C.lean_identity.sha256,scope.runtime.lean_sha256,"Exact executable digest");eq(F["stages/compiler-before-native/stdout.bin"].body.trim(),scope.runtime.expected_version,"Raw original version matches");
need(!F["compiler-after-native.json"]&&!F["critical-ancestry3-remaining2-acceptance.json"],"Absent final compiler/full acceptance not reconstructed");
const ss=stages.map(n=>read("stage-results/"+n+".json")),si=stages.map(n=>read("stage-inputs/"+n+".json"));
eq(A.completed_stage_records.length,4,"Four actual native stage records");eq(NR.attempted_native_stages,stages,"Original attempted stage order");eq(NR.compiler_observations,["before-native"],"Original compiler subset only");
for(let i=0;i<4;i++){
 const n=stages[i],s=ss[i],a=si[i],r=i===3?u:t,kind=n.split("-")[1],ok=i<3,ref=A.completed_stage_records[i];
 eq(ref.name,n,"Ordered attempt stage "+n);ps(ref.record,F["stage-results/"+n+".json"].record,"Whole original stage in attempt "+n);eq(ref.kind,kind,"Attempt kind "+n);eq(s.schema,"p196-original18-native-stage-v1","Native stage schema "+n);eq(s.module,r.module,"Exact module "+n);eq(s.kind,kind,"Exact kind "+n);eq(s.classification,"NEW_SOURCE","Scope "+n);
 eq(a.module,s.module,"Stage input module "+n);eq(a.classification,"NEW_SOURCE","Stage input classification "+n);eq(a.context_before,s.context_before,"Whole stage input epoch "+n);eq(a.direct_dependency_objects,s.direct_dependency_objects,"Whole dependency object map "+n);epoch(s.context_before,n+" before");eq(s.command,cmd(n),"Stage/process argv "+n);
 eq(keys(s.direct_dependency_objects),r.imports.slice().sort(),"Exact direct dependency set "+n);for(const m of r.imports)eq(s.direct_dependency_objects[m],s.context_before[m.replaceAll(".","/")+".olean"],"Same original dependency object "+n+"/"+m);
 eq(s.canonical_replay_key,null,"No synthesized key "+n);eq(s.ledger_written,false,"No ledger entry "+n);eq(s.trace_synthesized,false,"No synthetic trace "+n);eq(s.mathematical_endpoint_credit,null,"Stage grants no self credit "+n);eq(s.status,ok?"PASS":"FAILED","Original native status "+n);eq(ref.status,s.status,"Attempt stage status "+n);
 if(ok){eq(s.process,read("stages/"+n+"/process-result.json"),"Complete embedded process "+n);eq(s.error,null,"Successful stage no error "+n);epoch(s.context_after,n+" after");}
 else{eq(s.process,null,"Failed04 embedded process remainsNULL");eq(s.context_after,null,"Failed04 after context remainsNULL");eq(s.observed_axioms,null,"Failed04 observations remainNULL");need(s.error?.message.includes("exact raw/partial streams are retained"),"Failed04 diagnostic streams retained");}
}
const[s1,s2,s3,s4]=ss;eq(s1.context_before,P.initial_context_records,"Prepared9 exactly first compile epoch");eq(keys(s1.context_before).length,9,"Initial9 files");eq(keys(s1.context_before).filter(k=>k.endsWith(".olean")).length,2,"Only2 old objects initially");
eq(keys(s1.context_after),[...keys(s1.context_before),t.context_object].sort(),"Compile adds exactly one object");for(const[k,r]of Object.entries(s1.context_before))eq(s1.context_after[k],r,"Compile preserves exact preexisting epoch "+k);
eq(s1.context_after,s2.context_before,"Compile object exact replay input");eq(s2.context_before,s2.context_after,"Replay preserves whole epoch");eq(s2.context_after,s3.context_before,"Replay output exact audit input");eq(s3.context_before,s3.context_after,"Full audit preserves whole epoch");eq(s3.context_after,s4.context_before,"Failed wrapper sees same completed epoch");
eq(keys(s3.context_after).length,10,"Whole completed10 files");eq(keys(s3.context_after).filter(k=>k.endsWith(".olean")).length,3,"Whole completed3 objects");
for(const[k,r]of Object.entries(P.restored_parent_context_epoch))eq(s3.context_after[k],r,"Accepted391 complete epoch unchanged "+k);
for(const r of scope.targets){ps(s1.context_before[r.context_source],r.source,"Exact original source "+r.module);ps(s1.context_before[r.context_audit],r.audit,"Exact original audit "+r.module);}
function observedAxioms(text){
 const pattern=/'([^'\r\n]+)' depends on axioms:\s*\[([^\]]*)\]/g,map={},spans=[];let m;
 while((m=pattern.exec(text))!==null){need(!Object.prototype.hasOwnProperty.call(map,m[1]),"No duplicate original query "+m[1]);const xs=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();eq(xs,scope.allowed_axioms,"Only permitted original axioms "+m[1]);map[m[1]]=xs;spans.push([m.index,m.index+m[0].length]);}
 let rest="",p=0;for(const[a,b]of spans){rest+=text.slice(p,a);p=b;}rest+=text.slice(p);eq(rest.trim(),"","No unexplained stdout");eq(keys(map),t.endpoints.slice().sort(),"All3 qualified endpoint observations");return map;
}
const sourceAxioms=observedAxioms(F["stages/01-compile/stdout.bin"].body),auditAxioms=observedAxioms(F["stages/03-audit/stdout.bin"].body);
eq(sourceAxioms,auditAxioms,"Source and full audit exact axiom map");eq(s1.observed_axioms,sourceAxioms,"Source receipt joins raw output");eq(s3.observed_axioms,auditAxioms,"Audit receipt joins raw output");eq(F["stages/02-replay/stdout.bin"].body,"replaying "+module+"\n","Exact same-object kernel replay output");
eq(A.schema,"p196-critical-ancestry3-remaining2-attempt-v1","Current attempt schema");eq(A.status,"FAILED_NO_FULL_REMAINING2_ACCEPTANCE","Original full batch failure");eq(A.last_started_stage,"04-compile","Original failed stage");eq(A.completed_prefix_requires_separate_root_and_peer_admission,true,"Completed prefix needs separate authority");eq(A.partial_object_presence_is_not_acceptance,true,"Mere object presence insufficient");
for(const[k,x]of Object.entries(E5))eq(A[k],x,"Original attempt current "+k);
eq(keys(A.accepted_fresh_modules),[module],"Only one completed fresh module");eq(keys(A.present_fresh_objects),[module],"Only one present fresh object");
const ac=A.accepted_fresh_modules[module],object=s3.context_after[t.context_object];
eq(ac.status,"STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED","Explicit producer completed-module status");eq(ac.object,object,"Accepted exact same object");eq(A.present_fresh_objects[module],object,"Present exact epoch");eq(ac.full_statements,t.full_statements,"All original full statements literal");eq(ac.endpoints,t.endpoints,"All3 exact endpoints");eq(ac.primary_explicit_arguments,10,"Exactly10 explicit arguments");eq(ac.supplemental_explicit_arguments,0,"No extra argument scope");eq(ac.supplemental_statements,[],"No supplemental scope");eq(ac.full_audit_example_count,3,"Three full examples");eq(ac.source_axiom_query_count,3,"Three source queries");
eq(ac.source_observed_axioms,sourceAxioms,"Accepted source axioms exact");eq(ac.observed_axioms,auditAxioms,"Accepted audit axioms exact");eq(ac.canonical_replay_key,null,"No canonical replay key");eq(ac.ledger_written,false,"No canonical write");eq(ac.trace,null,"No synthetic trace");ps(ac.source,t.source,"Compiled exact selected source");
eq(pin(object),{bytes:920248,computed_git_blob:"3e63a56663aa23390b62d05ad53c2dff774278e3",sha256:"e2a3eac3765e2c0089e20382001c92caa91d14c2ec61f5fd1c2814cfcc1d3ba4"},"Genuine compiled920248-byte object");eq(ac,NR.diagnostic_accepted_fresh_modules[module],"Root native diagnostics equal complete original accepted row");
const failure=F["stages/04-compile/stdout.bin"].body;need(failure.includes("error: tactic 'decide' failed")&&failure.includes("DecimalQuantitativeMass.decimalLength 196 = 3")&&failure.includes("sorryAx"),"Failed wrapper diagnostic only");need(!s3.context_after[u.context_object]&&!A.present_fresh_objects[u.module],"No failed wrapper object admitted");
eq(A.raw_export_errors,[],"Attempted originals exported completely");eq(A.retained_prefix_native_runs,0,"No accepted391 rerun");eq(A.provider_requests_by_component,0,"No native provider");eq(A.canonical_ledger_written,false,"No ledger mutation");
eq(A.prior_native_costs,{attempts:3,wall_seconds:201,cpu_seconds:152},"Prior3/201/152");eq(A.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Attempt unchanged1200 caps");
eq(A.prior_native_history,scope.retry_history,"Original378 history distinct");eq(A.current_retry_native_history,scope.retry_history385,"Original385 history distinct");eq(A.continuation391_native_history,scope.retry_history391,"Original391 history distinct");
const cost=A.native_costs;eq(cost.prior_wall_seconds,201,"Prior wall original");eq(cost.prior_cpu_seconds,152,"Prior CPU original");eq(cost.wall_cap_seconds,1200,"Wall cap original");eq(cost.cpu_cap_seconds,1200,"CPU cap original");
const wall=lex(cost.current_wall_seconds),cpu=lex(cost.current_measured_child_cpu_seconds);eq(wall,"29.358157342","Original measured wall lexeme");eq(cpu,"4.507999","Original measured CPU lexeme");
const current={attempts:1,wall_seconds:ceil(wall),cpu_seconds:ceil(cpu)},cumulative={attempts:4,wall_seconds:201+current.wall_seconds,cpu_seconds:152+current.cpu_seconds},remaining={wall_seconds:1200-cumulative.wall_seconds,cpu_seconds:1200-cumulative.cpu_seconds};
eq(current,{attempts:1,wall_seconds:30,cpu_seconds:5},"Exact positive ceilings30/5");eq(cumulative,{attempts:4,wall_seconds:231,cpu_seconds:157},"Cumulative4/231/157");eq(remaining,{wall_seconds:969,cpu_seconds:1043},"Remaining969/1043 without reset");
const excluded=[u.context_source,u.context_audit].sort(),acceptedEpoch=Object.fromEntries(Object.entries(s3.context_after).filter(([k])=>!excluded.includes(k))),acceptedContext=project(acceptedEpoch);
eq(keys(acceptedEpoch),[...keys(scope.parent391.accepted_context),t.context_source,t.context_object,t.context_audit].sort(),"Accepted391 five plus exact completed generic three");eq(keys(acceptedEpoch).length,8,"Accepted8 files");eq(keys(acceptedEpoch).filter(k=>k.endsWith(".olean")).length,3,"Accepted3 objects");
eq(project(parent.accepted_context),project(Object.fromEntries(keys(parent.accepted_context).map(k=>[k,acceptedEpoch[k]]))),"All original accepted parent byte identities retained");

eq(RP.status,"PASS_EXACT_COMPLETED_GENERIC_MODULE_ONLY","Root scoped supplemental status");eq(RP.check_count,65,"Root supplemental65");eq(RP.checks.length,65,"Root full supplemental check list");
for(const[k,x]of Object.entries({module,full_endpoints:t.endpoints,full_statements:t.full_statements,accepted_context:acceptedContext,accepted_context_files:8,accepted_context_objects:3,observed_axioms:auditAxioms,current_conservative_debit:current,cumulative_conservative_debit:cumulative,remaining_native_budget:remaining,failed_stage:"04-compile",full_component_admission:false,global_p196_proof:false,new_endpoint_credit:3,new_project_object_credit:1}))eq(RP[k],x,"Independent supplemental result join "+k);
eq(RP.original_completed_context,s3.context_after,"Root preserves full10 epoch");eq(RD.original_stage03_context,s3.context_after,"Root record complete epoch");eq(project(RD.accepted_context),acceptedContext,"Root accepted8 projection identical");
eq(RD.current_primary_payload_files,389,"Original389 payload count");eq(RD.current_primary_regular_files,390,"Binding adds one regular member");eq(RD.current_primary_requests,0,"New395 output unrequested");eq(RD.current_primary_body_held,false,"New395 output body unheld");eq(RD.primary_binding_body_held,false,"Binding body artifact-only");
eq(RD.native_actual_verifier_invocations,1,"Root native reader once");eq(RD.outer_actual_verifier_invocations,{original78ec:1,first_corrected03801:1,final_c96:1},"Both failures and final outer PASS preserved");eq(RD.root_supplemental_invocations,1,"Root supplemental once");eq(RD.generic_decoder_invocations,1,"Generic decoder once");eq(RD.separate_decoder_invocations,1,"Separate decoder once");eq(RD.original_log_requests,1,"One original LOG");
eq(artifacts.total_count,1,"One genuine output artifact");eq(artifacts.artifacts.length,1,"Complete one artifact row");const art=artifacts.artifacts[0];
eq(OR.current_primary_artifact,{id:art.id,name:art.name,bytes:art.size_in_bytes,sha256:art.digest.slice(7)},"Original metadata output artifact join");eq(art.workflow_run.id,E.run_id,"Artifact current run");eq(art.workflow_run.head_sha,E.source_commit,"Artifact current source");eq(art.expired,false,"Observed unexpired artifact");
for(const k of["source_marker","custody_marker","host_failure_marker","native_attempt_marker"]){const m=OR[k];eq(id(m.raw),pin(m.record),"Whole original marker identity "+k);need(log.includes(m.raw),"Original marker appears in savedLOG "+k);eq(U.parseLosslessJSON(m.raw).value,m.value,"Original marker JSON "+k);}
const custody=OR.custody_marker.value;eq(custody.status,"COMPLETE_OUTPUT_INVENTORY","Complete inventory marker");eq(custody.files,389,"Original389 payloads");eq(custody.custody_errors,0,"No custody errors");eq(custody.unverified_files,0,"No unverified payload");eq(custody.fallback_upload_paths,[],"No fallback");eq(custody.native_acceptance,false,"Custody has no native acceptance");
eq(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"One original391 endpoint/storage intake");ps(custody.binding_record,OR.current_complete_binding_record,"Current complete binding marker identity");
eq(OR.current_primary_artifact.id,17993477506,"Exact new395 primary");eq(OR.current_primary_artifact.bytes,3057620359,"Exact current ZIP size");eq(OR.current_primary_artifact.sha256,"4ff88529316eb53d8c3073a6fcde9a21dba6c52abd4ff72b2776ded1a62239b8","Exact current ZIP SHA");
eq(I.operations,{provider_original_requests:0,archive_requests:0,decoder_invocations:0,old_native_verifier_invocations:0,old_source_gate_reruns:0,native_reexecution:0},"No repeated original/provider/native operations");
const result={schema:"p196-actual395-independent-completed-generic-prefix-review-v1",status:"PASS_INDEPENDENT_ACTUAL395_ONE_GENERIC_MODULE_THREE_FULL_ENDPOINTS_ONLY",execution:E,selected_native_reader:R.native_reader.record,selected_outer_reader:R.corrected_outer_reader.record,source:t.source,audit:t.audit,object:pin(object),full_endpoints:t.endpoints,full_statements:t.full_statements,explicit_arguments:10,new_endpoint_credit:3,new_project_object_credit:1,full_component_admission:false,global_p196_proof:false,accepted391_reruns:0,original_native_members:31,separate_current_originals:2,attempted_native_stages:stages,completed_native_stages:stages.slice(0,3),compiler_observations_present:["before-native"],compiler_after_native_absent:true,original_completed_context:s3.context_after,original_stage03_record:F["stage-results/03-audit.json"].record,accepted_context:acceptedContext,accepted_context_epoch:acceptedEpoch,accepted_context_files:8,accepted_context_objects:3,excluded_uncompiled_context_paths:excluded,failed_stage:"04-compile",failed_module:u.module,failed_source:u.source,failed_audit:u.audit,failed_stage_context_after:null,failed_stage_embedded_process:null,failed_diagnostic_record:F["stages/04-compile/stdout.bin"].record,failed_object_admitted:false,observed_axioms:auditAxioms,process_cost_originals:processCosts,current_measured_cost_lexemes:{wall_seconds:wall,measured_child_cpu_seconds:cpu},current_conservative_debit:current,previous_conservative_debit:scope.prior_native_costs,cumulative_conservative_debit:cumulative,remaining_native_budget:remaining,charged_integers_are_measurements:false,native_group_caps:scope.native_group_caps,current_primary_artifact:OR.current_primary_artifact,current_primary_binding_record:OR.current_complete_binding_record,current_primary_payload_files:389,current_primary_regular_files:390,current_primary_body_held:false,current_primary_requests:0,object_payload_custody:"ARTIFACT_ONLY_NOT_ACQUIRED_BY_REVIEWER",raw_original_records:Object.fromEntries(Object.entries(F).map(([k,w])=>[k,w.record])),separate_original_records:Object.fromEntries(BD.files.map(w=>[w.member,w.record])),original_numeric_tokens:tokens,root_invocations:{native_reader:1,outer_reader_failures:2,outer_reader_final_passes:1,supplemental:1,generic_decoder:1,separate_decoder:1,original_LOG_requests:1},authorship_disclosure:I.authorship_disclosure,operations:I.operations,checks};
result.check_count=checks.length;return result;
}
