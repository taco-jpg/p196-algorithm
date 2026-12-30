return function(H,F) {
 const checks=[], need=(x,label)=>{checks.push({label,passed:!!x});if(!x)throw Error(label);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), s=F["bundle/recover_saved.py"], tests=F["bundle/test_saved.py"];
 const c=JSON.parse(F["bundle/configuration.json"]), controls=JSON.parse(F["controller/Root-controls.template.json"]);
 const old=JSON.parse(F["history/failed-recovery-SOURCE.json"]);
 const oldF=Object.fromEntries(old.records.filter(x=>typeof x.complete_utf8==="string").map(x=>[x.role,x.complete_utf8]));
 const prior=JSON.parse(F["bundle/failed-manifest.json"]), receipt=JSON.parse(F["bundle/failed-receipt.json"]);
 const source=F["history/pretransport-controller.py"];
 const body=(raw,name,indent=0)=>{const lines=raw.split("\n");let start=lines.findIndex(x=>x.startsWith(" ".repeat(indent)+"def "+name+"("));need(start>=0,"function:"+name+":"+indent);let end=start+1;while(end<lines.length){const l=lines[end];if(l.trim()&&!l.trim().startsWith("#")&&l.match(/^ */)[0].length<=indent)break;end++;}return lines.slice(start,end).join("\n").trimEnd();};
 const bundle=Object.fromEntries(Object.entries(F).filter(([k])=>k.startsWith("bundle/")).map(([k,v])=>[k.slice(7),v]));
 need(Object.keys(bundle).length===11,"eleven-complete-bundle-files");
 for(const [name,p] of Object.entries({...c.programs,...c.records}))need(eq(H.pin(bundle[name]),p),"exact-dependency:"+name);
 need(bundle["relay.py"]===oldF["relay.py"]&&bundle["test_relay.py"]===oldF["test_relay.py"],"all-relay-and26-fixture-bytes-literal");
 need(bundle["relay-selection.json"]===oldF["selection.json"],"literal-owned-fixture-selection");
 need(c.saved_target.artifact_id===18267793657&&c.saved_target.archive.bytes===283749697&&c.saved_target.archive.sha256==="50ba4f47a6d468f5c024b6effedbaeda754532a475fee9184defd99ede649fd2","exact-saved-artifact");
 need(c.consumed_original.artifact_id===18266275085&&c.consumed_original.archive.bytes===202928195&&c.consumed_original.archive.sha256==="2944151015e4a8565668229ea3180eaf4b7d2f9eb2990f5a03adde2aa45afb9d","consumed-original-distinct");
 need(c.saved_target.head==="eb531739ae82fd45ebdb0550ccbb866138eaaadb"&&c.saved_target.run_id===52817457326&&c.saved_target.job_id===163494414848,"failed-recovery-provenance");
 need(eq(c.failed_manifest,H.pin(bundle["failed-manifest.json"]))&&eq(c.failed_receipt,H.pin(bundle["failed-receipt.json"])),"whole-failure-pins");
 need(prior.complete===false&&receipt.complete===false&&prior.stage==="critical_diagnostic_publication"&&receipt.stage===prior.stage,"failed-prior-outcome");
 need(eq(prior.counts,receipt.counts)&&prior.counts.archive_gets===1&&prior.counts.blob_posts===24&&prior.publication.length===24,"prior-consumed-counts");
 need(prior.publication.slice(0,23).every(x=>x.acknowledged===true)&&prior.publication[23].acknowledged===false&&prior.publication[23].outcome==="REQUEST_OUTCOME_UNKNOWN","unknown24-not-retried");
 need(prior.chunks.length===0&&prior.archive_gzip===null&&prior.ledger_gzip===null,"no-invented-old-carriers");
 need(prior.original_integration_outputs.original_wrapper_outcome==="FAILED"&&prior.candidate===null,"helper-success-not-candidate");
 need(eq(prior.original_integration_outputs.outputs,c.output_pins)&&Object.keys(c.output_pins).length===8,"eight-exact-outputs");
 for(const [name,p]of Object.entries(c.output_pins))need(p.bytes<=90000000&&/^[a-f0-9]{64}$/.test(p.sha256)&&/^[a-f0-9]{40}$/.test(p.git_blob),"output-fit:"+name);
 need(c.output_pins["integrated.manifest.json"].bytes===83442843&&c.output_pins["fixed14d.manifest.json"].bytes===79922751,"large-output-fit");
 const li=c.limits;
 for(const [k,v]of Object.entries({requests:4,metadata_gets:2,outer_gets:1,signed_delivery_gets:1,blob_posts:0,original_producer_artifact_requests:0,original_log_requests:0,pushes:1,outer_members:1024,outer_expanded_bytes:536870912,gzip_bytes:300941312,gzip_part_bytes:33554432,gzip_parts:9,custody_blob_bytes:90000000,custody_new_bytes:536870912,pack_bytes:536870912}))need(li[k]===v,"bound:"+k);
 need(li.gzip_parts*li.gzip_part_bytes>=li.gzip_bytes&&li.gzip_bytes>c.saved_target.archive.bytes,"compressed-capacity");
 need(li.outer_received_bytes>c.saved_target.archive.bytes+2*65536,"metadata-reservation");
 for(const name of ["verify_commit","phase_custody","clean_environment"])need(body(s,name)===body(source,name),"literal-process-utility:"+name);
 need(body(s,"git_input").replace('    if a.git_kind == "tree":\n        return raw_tree_input(a)\n',"")===body(source,"git_input"),"git-input-only-raw-tree-dispatch-addition");
 need(body(s,"phase_join").includes('R.LIMITS["report_bytes"]')&&!body(s,"phase_join").includes(', LIMITS["report_bytes"]'),"inherited-report-bound-correction");
 need(bundle["relay.py"].includes('\\"report_bytes\\":1572864'),"original-report-bound1572864");

 for(const [name,parts]of Object.entries({
  outer_profile:['O.TARGET = dict(CONFIG["saved_target"])','blob_posts=0','O.TARGET["artifact_id"] != R.TARGET["artifact_id"]'],
  inspect_saved:['O.zip_directory_scope(outer)','O.member_scope(info)','stream_member(package, info, dest, expected, remaining)','SAVED_REQUIRED_ORIGINAL_AND_TERMINALS'],
  stream_member:['package.open(info, "r")','COMPLETE_MEMBER_IDENTITY'],
  verify_original_outputs:['relay.snapshot == FAILED_MANIFEST["original_snapshot"]','relay.diagnostics == FAILED_MANIFEST["diagnostics"]','relay.integration_outputs == FAILED_MANIFEST["original_integration_outputs"]','("25-isolated-baseline", False)','ONLY_EIGHT_OUTPUTS'],
  split_gzip:['mtime=0','SAVED_GZIP_COMPLETE_INVERSE','SAVED_GZIP_WHOLE_STABLE','FINITE_SAVED_PARTS'],
  custody_domain:['"archive", "outputs", "diagnostics", "records"','CUSTODY_NEW_BYTES_CAP'],
  fresh_scope:['original_producer_artifact_requests','custody_expected_old','CURRENT_AUTHORITY_WINDOW'],
  selection_scope:['GITHUB_RUN_ATTEMPT','EXACT_PUSH_EVENT','SAVED_ARTIFACT_EXPIRED'],
  push_outcome:['PUSH_FAILED_OR_UNKNOWN_NO_RETRY','EXACT_NEW_REF_READBACK'],
  raw_tree_input:['stdout=stream','RAW_TREE_SIZE_CAP','COMPLETE_RAW_TREE_IDENTITY','"binary_stdout_emitted": False']
 }))for(const token of parts)need(body(s,name).includes(token),"predicate:"+name+":"+token);
 need(!s.includes(".extractall(")&&!s.includes("self.inner.execute(")&&!s.includes("self.outer.execute(")&&!s.includes("self.outer.post_blob("),"no-member-execution-or-blob-POST");
 const main=body(s,"main");
 need(main.indexOf("runtime.cases()")<main.indexOf("runtime.prepare_publication()")&&main.indexOf("runtime.prepare_publication()")<main.indexOf("runtime.download()")&&main.indexOf("runtime.download()")<main.indexOf("runtime.validate(saved)")&&main.indexOf("runtime.validate(saved)")<main.indexOf("runtime.publish()"),"operative-order");
 const runtime=s.slice(s.indexOf("class Runtime:")),prepare=body(runtime,"prepare_publication",4),download=body(runtime,"download",4),validate=body(runtime,"validate",4),pub=body(runtime,"publish",4);
 for(const token of ['"--depth=1"','LOCAL_ADVERTISED_COMMIT_IDENTITY','LOCAL_ADVERTISED_TREE_HASH','CUSTODY_ALREADY_EXISTS_BEFORE_ACQUISITION'])need(prepare.includes(token),"pre-acquisition:"+token);
 need(download.includes('self.outer.once("GET", O.ZIP_URL, "archive_gets")')&&download.includes('self.outer.once("GET", location, "signed_delivery_gets")')&&(download.match(/self\.outer\.once\(/g)||[]).length===2,"two-nonmetadata-get-sites");
 need(validate.includes("self.inner.inspect_members()")&&validate.includes('opener=NoNetwork()')&&validate.includes("OFFLINE_ORIGINAL_INSPECTION_ONLY"),"offline-inner-validation");
 for(const token of ['phase_custody(phase, self.phases, phase["label"])','ALL_NATIVE_GIT_BLOB_IDENTITIES','EXACT_COMPLETE_CUSTODY_TREE','CUSTODY_ROOT_OBJECT_HASH','"\\n^"','verify-custody-pack','PUBLICATION_BASE_CHANGED_BEFORE_PUSH','"--force-with-lease=" + ref + ":"','ONE_PUSH_RESERVED'])need(pub.includes(token),"publication:"+token);
 need((pub.match(/sole-recovery-custody-push/g)||[]).length===1&&pub.includes('"measured_actual_network_wire_bytes": None'),"one-push-qualified-wire");
 need(pub.indexOf("publication.prepared.json")<pub.indexOf("sole-recovery-custody-push"),"push-reserved-before-send");
 need(!pub.includes('"candidate": CURRENT["custody"]')&&pub.includes('"candidate": None'),"custody-not-candidate");
 need(!runtime.includes('["cat-file", "tree",')&&prepare.includes('"--git-kind", "tree"')&&pub.includes('"--git-kind", "tree"'),"all-binary-trees-file-routed");
 const names=[...tests.matchAll(/^    def (test_[^(]+)\(/gm)].map(x=>x[1]);
 need(names.length===14&&new Set(names).size===14,"fourteen-owned-methods");
 need(tests.includes('M.phase_join("22-post14d-integration", root, success_rows, True)')&&tests.includes('M.phase_join("25-isolated-baseline", root, rows, False)')&&tests.includes('M.R.LIMITS["report_bytes"], 1572864'),"positive-original-phase-fixtures");
 need(tests.includes('bytes(range(255, 235, -1))')&&tests.includes('M.raw_tree_input(')&&tests.includes('self.assertFalse(receipt["binary_stdout_emitted"])'),"binary-tree-positive-fixture");
 need(s.includes('side_effect=AssertionError("REAL_NETWORK_FORBIDDEN")'),"owned-suite-network-denial");
 need((bundle["test_relay.py"].match(/^    def test_/gm)||[]).length===26,"twenty-six-literal-methods");
 need(controls.status==="INERT_SOURCE_TEMPLATE"&&controls.authority===null&&["source","Root_source_adoption","Root_input_admission","independent_review","current_DATA","candidate","canonical_gate_acceptance","native_acceptance"].every(k=>controls[k]===null),"genuine-runtime-fields-null");
 need(eq(controls.programs["recover_saved.py"],H.pin(s))&&eq(controls.programs["test_saved.py"],H.pin(tests)),"current-program-selectors");

 const rendered=new Function(F["controller/render.js"])()(H,bundle,F["controller/Root-controls.template.json"]);
 need(rendered.workflow===F["controller/workflow.yml"]&&rendered.bound===false&&rendered.fragments<=64&&rendered.run_lengths.every(x=>x<=21000),"exact-inert-render");
 const workflow=rendered.workflow;
 for(const token of ["permissions:\n  actions: read\n  contents: write","github.run_attempt == 1","if: always() && steps.admission.outputs.complete == 'true'","if: always() && steps.admission.outputs.diagnostic == 'true'","/p196-ledger-integration-upload","/p196-ledger-integration-publication/diagnostic.json"])need(workflow.includes(token),"workflow:"+token);
 need(!workflow.includes("path: "+"$"+"{{ runner.temp }}\n"),"no-unadmitted-runner-upload");
 need(bundle["upload_guard.py"].includes("MAX_TOTAL = 3221225472")&&bundle["upload_guard.py"].includes('need(len(cases) == 6'),"literal-six-case-upload-admission");
 const pairs=JSON.parse(F["evidence/whole-correspondence.json"]).pairs;
 need(pairs.length===8,"eight-whole-comparisons");
 const patch=(a,offset,removed,b)=>{const x=new Uint8Array(a.length-removed+b.length);x.set(a.slice(0,offset));x.set(b,offset);x.set(a.slice(offset+removed),offset+b.length);return x;};
 for(const p of pairs){
  const a=H.utf8(p.before.complete_utf8),b=H.utf8(p.after.complete_utf8);
  need(eq(H.pin(a),p.before.identity)&&eq(H.pin(b),p.after.identity),"whole-pair:"+p.label);
  let f=a,i=b;
  for(const v of [...p.spans].reverse()){
   need(eq(H.pin(a.slice(v.offset,v.offset+v.before_bytes)),v.before_slice_identity)&&eq(H.pin(b.slice(v.offset,v.offset+v.after_bytes)),v.after_slice_identity),"slice:"+p.label);
   f=patch(f,v.offset,v.before_bytes,b.slice(v.offset,v.offset+v.after_bytes));
   i=patch(i,v.offset,v.after_bytes,a.slice(v.offset,v.offset+v.before_bytes));
  }
  need(eq(H.pin(f),p.after.identity)&&eq(H.pin(i),p.before.identity),"inverse:"+p.label);
 }
 const model=(fn,label)=>{let rejected=false;try{fn();}catch{rejected=true;}need(rejected,"rejecting-render:"+label);};
 for(const [label,change]of [
  ["target",x=>x.saved_target.artifact_id=18266275085],["authority",x=>x.authority={}],
  ["fake-data",x=>x.current_DATA={}],["fake-candidate",x=>x.candidate={}],["missing-review",x=>x.status="GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW"],
  ["helper-pin",x=>x.programs["recover_saved.py"].sha256="0".repeat(64)]
 ]){const x=JSON.parse(F["controller/Root-controls.template.json"]);change(x);model(()=>new Function(F["controller/render.js"])()(H,bundle,JSON.stringify(x,null,2)+"\n"),label);}
 const bounded=(value,limit)=>Number.isInteger(value)&&value>=0&&value<=limit;
 need(bounded(83442843,li.custody_blob_bytes)&&!bounded(li.custody_blob_bytes+1,li.custody_blob_bytes),"qualified-blob-boundary-model");
 need(bounded(li.gzip_bytes,li.gzip_parts*li.gzip_part_bytes)&&!bounded(li.pack_bytes+1,li.pack_bytes),"qualified-gzip-and-pack-boundary-model");
 return {schema:"p196.saved-recovery.source-check.v1",complete:true,conditions:checks.length,checks,
   whole_pairs:pairs.length,whole_spans:pairs.reduce((n,p)=>n+p.spans.length,0),
   rejecting_renderer_models:6,qualified_scalar_models:2,current_required_cases:{relay:26,saved_custody:14,upload_guard:6},
   renderer:{identity:rendered.identity,fragments:rendered.fragments,run_lengths:rendered.run_lengths,bound:false},
   current_Python:null,current_acquisition:null,current_publication:null,original_producer_requests:0,
   mathematical_candidate:null,native_acceptance:null,
   qualification:"Pure JavaScript source and representation checks. The 40 Python cases and six upload-guard cases have not run for this current SOURCE."};
};