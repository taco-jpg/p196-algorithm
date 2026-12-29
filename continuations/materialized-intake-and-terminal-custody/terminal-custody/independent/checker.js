return function(H,X){
const C=[],check=(name,ok,detail=null)=>{C.push({name,pass:!!ok,...(detail===null?{}:{detail})});};
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v;}
const pinok=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
const join=(parts)=>{let n=0;for(const a of parts)n+=a.length;const out=new Uint8Array(n);let p=0;for(const a of parts){out.set(a,p);p+=a.length;}return out;};
const byteeq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
const hexbytes=s=>Uint8Array.from(s.match(/../g).map(x=>parseInt(x,16)));
const objecthash=(type,b)=>H.sha1(join([H.utf8(type+" "+b.length+"\0"),b]));
function hashTree(rows){const entries=[...rows].sort((a,b)=>{const aa=H.utf8(a.path+(a.type==="tree"?"/":"")),bb=H.utf8(b.path+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(aa.length,bb.length);i++)if(aa[i]!==bb[i])return aa[i]-bb[i];return aa.length-bb.length;});
 return objecthash("tree",join(entries.map(e=>join([H.utf8(e.mode.replace(/^0/,"")+" "+e.path+"\0"),hexbytes(e.sha)]))));
}
function apply(text,spans,label){let a=H.utf8(text);spans.forEach((s,i)=>{const old=H.utf8(s.old_text),nw=H.utf8(s.new_text);check(label+"/"+i+"/offset",Number.isSafeInteger(s.at)&&s.at>=0&&s.at+old.length<=a.length);check(label+"/"+i+"/preimage",byteeq(a.slice(s.at,s.at+old.length),old));a=join([a.slice(0,s.at),nw,a.slice(s.at+old.length)]);});return a;}
function delta(a,b,path=""){if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){const ks=[...new Set([...Object.keys(a),...Object.keys(b)])].sort();return ks.flatMap(k=>delta(a[k],b[k],path+"/"+k));}return[{path,before:a,after:b}];}
const R=X.root_receipt,grant=X.grant,input=JSON.parse(R.exact_INPUT.body),req=JSON.parse(X.leaves["controls/request.json"].text),review=JSON.parse(X.leaves["controls/independent-source-review.json"].text),manifest=JSON.parse(X.leaves["controls/source-manifest.json"].text);
const sourceNames={
 ".github/workflows/original-evidence-custody.yml":"derived/exact-terminal-workflow.yml",
 "controls/collect_native_zip.py":"source/collect_native_zip.py",
 "controls/test_original_custody.py":"source/test_original_custody.py"
};
const exactpaths=[...Object.keys(sourceNames),"controls/request.json","controls/independent-source-review.json","controls/source-manifest.json"].sort();
check("independent-root-receipt-pin",pinok(H.pin(X.root_receipt_text),X.root_receipt_identity));
check("current-source-pin",pinok(H.pin(X.source.text),X.source.identity));
for(const [path,r] of Object.entries(X.records))check("current-source-record/"+path,pinok(H.pin(r.text),r.identity));
check("semantic-SOURCE-review-pin",pinok(H.pin(X.source_review.text),X.source_review.identity));
check("semantic-SOURCE-evidence-pin",pinok(H.pin(X.source_evidence.text),X.source_evidence.identity));
check("genuine-grant-pin",pinok(H.pin(X.grant_text),X.grant_identity));
check("Root-receipt-source",pinok(R.SOURCE,X.source.identity));
check("Root-receipt-source-review",pinok(R.Root_SOURCE,X.source_review.identity));
check("Root-receipt-source-evidence",pinok(R.Root_SOURCE_evidence,X.source_evidence.identity));
check("grant-embedded-whole",R.genuine_grant.body===X.grant_text&&eq(R.genuine_grant.parsed,grant));
check("grant-embedded-pin",pinok(R.genuine_grant.identity,X.grant_identity));
check("actual-commit",X.commit.sha==="df915165d96cb9f0f39d7d705868be5cacb805ff");
check("actual-tree",X.commit.tree.sha==="3237581a737a9e79a44dfac18249b414eae373fb");
check("sole-parent",eq(X.commit.parents.map(p=>p.sha),["682d49d01b369983335b0ed353319161e884b9f0"]));
check("fresh-parent-provider",X.parent.sha===X.commit.parents[0].sha);
check("parent-tree-provider",X.parent.tree.sha===X.parent_tree.sha);
check("parent-tree-raw-hash",hashTree(X.parent_tree.tree)===X.parent_tree.sha);
check("Root-actual-selectors",R.commit===X.commit.sha&&R.tree===X.commit.tree.sha&&eq(R.parents,X.commit.parents.map(p=>p.sha)));
check("four-directories",eq(Object.keys(X.trees).sort(),["",".github",".github/workflows","controls"].sort()));
let leaves=[];
for(const [path,t] of Object.entries(X.trees)){
 check("tree/"+path+"/not-truncated",t.truncated===false);
 check("tree/"+path+"/raw-Git-hash",hashTree(t.tree)===t.sha);
 check("tree/"+path+"/unique",new Set(t.tree.map(e=>e.path)).size===t.tree.length);
 for(const e of t.tree){const full=path?path+"/"+e.path:e.path;
  check("entry/"+full+"/valid-mode",e.type==="tree"?e.mode==="040000":e.type==="blob"&&e.mode==="100644");
  if(e.type==="tree")check("entry/"+full+"/child-join",X.trees[full]&&X.trees[full].sha===e.sha);
  else{leaves.push(full);const b=X.leaves[full];check("entry/"+full+"/fresh-body",!!b);
   if(b){check("entry/"+full+"/Git-size-join",b.identity.git_blob===e.sha&&b.identity.bytes===e.size);
   check("entry/"+full+"/whole-triple",pinok(H.pin(b.text),b.identity));}}
 }
}
check("exact-six-leaves",eq(leaves.sort(),exactpaths));
for(const [path,record] of Object.entries(sourceNames)){
 check("fixed-source/"+path+"/literal",X.leaves[path].text===X.records[record].text);
 check("fixed-source/"+path+"/triple",pinok(X.leaves[path].identity,X.records[record].identity));
}
const templateNames={input:"templates/input.json","Root-review":"templates/Root-review.json",request:"templates/request.json","control-manifest":"templates/control-manifest.json"};
const afterNames={input:null,"Root-review":"controls/independent-source-review.json",request:"controls/request.json","control-manifest":"controls/source-manifest.json"};
check("four-whole-control-pairs",R.complete_control_pairs.length===4);
let semanticCount=0;
const expectedPaths={
 input:["/opaque_original_backup/enabled","/opaque_original_backup/root_authorization_reference"],
 "Root-review":["/actual_source_read","/evidence","/reviewer_task","/status","/subject/input"],
 request:["/authorization/reference","/enabled","/independent_source_review","/input/opaque_original_backup/enabled","/input/opaque_original_backup/root_authorization_reference"],
 "control-manifest":["/activation","/files/controls/independent-source-review.json","/files/controls/request.json"]
};
for(const p of R.complete_control_pairs){
 const before=X.records[templateNames[p.name]],after=p.name==="input"?{identity:R.exact_INPUT.identity,text:R.exact_INPUT.body}:X.leaves[afterNames[p.name]];
 check("pair/"+p.name+"/before-literal",p.before.complete_utf8===before.text);
 check("pair/"+p.name+"/before-pin",pinok(p.before.identity,before.identity)&&pinok(H.pin(p.before.complete_utf8),p.before.identity));
 check("pair/"+p.name+"/after-literal",p.after.complete_utf8===after.text);
 check("pair/"+p.name+"/after-pin",pinok(p.after.identity,after.identity)&&pinok(H.pin(p.after.complete_utf8),p.after.identity));
 check("pair/"+p.name+"/whole-forward",byteeq(apply(before.text,p.forward,"pair/"+p.name+"/forward"),H.utf8(after.text)));
 check("pair/"+p.name+"/whole-inverse",byteeq(apply(after.text,p.inverse,"pair/"+p.name+"/inverse"),H.utf8(before.text)));
 const d=delta(JSON.parse(before.text),JSON.parse(after.text));
 // Author changes intentionally treat filling a formerly null object as one control insertion.
 check("pair/"+p.name+"/semantic-delta",eq(d,p.null_or_disabled_changes));
 check("pair/"+p.name+"/only-permitted-paths",eq(d.map(z=>z.path).sort(),expectedPaths[p.name].sort()));
 for(const z of d)check("pair/"+p.name+"/null-disabled/"+z.path,z.before===null||z.before===false);
 semanticCount+=d.length;
}
check("fifteen-semantic-control-insertions",semanticCount===15&&R.semantic_changes===15);
const encoded=JSON.stringify(sort(input),null,2)+"\n";
check("actual-input-ASCII",!/[^\x00-\x7f]/.test(encoded));
check("actual-input-encode-exact",encoded===R.exact_INPUT.body);
check("actual-input-whole-pin",pinok(H.pin(encoded),R.exact_INPUT.identity));
check("request-complete-input",eq(req.input,input));
check("review-complete-input-pin",pinok(review.subject.input,H.pin(encoded)));
check("manifest-five-exact-peers",eq(Object.keys(manifest.files).sort(),exactpaths.filter(p=>p!=="controls/source-manifest.json")));
for(const [path,pin] of Object.entries(manifest.files))check("manifest/"+path,pinok(pin,X.leaves[path].identity));
check("manifest-bound-marker",manifest.activation==="ROOT_BOUND_AFTER_INDEPENDENT_REVIEW");
check("Root-review-state",review.status==="PASS"&&review.actual_source_read===true&&review.reviewer_task==="/root"&&review.purpose==="SOURCE_CONTROL"&&review.native_acceptance_claimed===false);
for(const [role,path] of [["source","controls/collect_native_zip.py"],["workflow",".github/workflows/original-evidence-custody.yml"],["tests","controls/test_original_custody.py"]])check("review-subject/"+role,pinok(review.subject[role],X.leaves[path].identity));
check("review-evidence-source",pinok(review.evidence.independent_SOURCE,X.source_review.identity));
check("review-evidence-complete",pinok(review.evidence.complete_evidence,X.source_evidence.identity));
check("review-evidence-grant",pinok(review.evidence.genuine_supplemental_authority,X.grant_identity));
check("request-review-pin",pinok(req.independent_source_review,X.leaves["controls/independent-source-review.json"].identity));
check("request-enabled",req.enabled===true);
check("grant-repository",grant.repository===req.repository&&req.repository==="taco-jpg/p196-algorithm");
check("grant-branch",grant.branch===req.branch&&req.branch===R.branch);
check("grant-parent",grant.seed_parent===req.control_parent&&req.control_parent===X.commit.parents[0].sha);
check("grant-issuer",grant.issuer==="/root"&&grant.organizer_id===301);
check("grant-action",grant.action===req.authorization.action&&grant.action==="TRANSFER_SINGLE_SUPPLEMENTAL_TERMINAL_ARCHIVE_DATA_ONLY");
check("grant-source",pinok(grant.source,X.source.identity));
check("grant-Root-source",pinok(grant.Root_independent_SOURCE,X.source_review.identity));
check("grant-reference",req.authorization.reference==="git-blob:"+X.grant_identity.git_blob);
check("grant-supplemental-scope",eq(grant.supplemental_scope,req.authorization.supplemental_transfer));
check("grant-duration-45minutes",Date.parse(grant.expires_at)-Date.parse(grant.issued_at)===45*60*1000);
check("commit-created-in-issued-window",Date.parse(X.commit.committer.date)>=Date.parse(grant.issued_at)&&Date.parse(X.commit.committer.date)<Date.parse(grant.expires_at));
check("grant-fences",eq(grant.ownership,{assembly:29,transport:31,organization:35})&&req.authorization.current_executor==="301"&&req.authorization.current_fence===31&&req.authorization.assembly_fence===29);
check("grant-observation-count",grant.ownership_evidence.length===5);
for(const [i,o] of grant.ownership_evidence.entries()){
 check("grant-observation/"+i+"/owner",o.agentNumber===301&&o.owner==="bowen"&&o.status==="active");
 check("grant-observation/"+i+"/unexpired-at-issue",Number.isSafeInteger(o.expiresAt)&&o.expiresAt>Date.parse(grant.issued_at));
}
check("grant-Root-admission",eq(grant.activation,{fresh_absence:true,seed_at_exact_parent_once:true,exact_seed_readback:true,nonforce_expected_parent_update_once:true,requires_independent_ACTUAL:true,automatic_retries:0}));
check("grant-original-budget",eq(grant.original_acquisition,{prior_closed:{ZIP:1,LOG:1},additional_maximum:{ZIP:1,LOG:0},cumulative_maximum:{ZIP:2,LOG:1},metadata_GETs:3,signed_delivery_followups:1,request_retries:0}));
const scope=req.authorization.supplemental_transfer;
for(const [field,value] of Object.entries({prior_budget_closed:true,original_ZIP_prior_acquisitions:1,original_LOG_prior_acquisitions:1,maximum_supplemental_ZIP_acquisitions:1,maximum_supplemental_LOG_acquisitions:0,cumulative_maximum_original_ZIP_acquisitions:2,cumulative_maximum_original_LOG_acquisitions:1,reuse_of_prior_authority:false,reset_of_prior_budget:false,automatic_retry:false,native_acceptance:false}))check("scope/"+field,scope[field]===value);
for(const [field,value] of Object.entries({run_id:52441574576,attempt:1,job_id:162225651832,controller:"bae9e5842ea58076f1ebaaca102e8846daa67429",artifact_id:18129955145}))check("scope-target/"+field,scope[field]===value);
const artifact=input.artifact,backup=input.opaque_original_backup,opaque=grant.same_access_opaque_backup;
check("artifact-exact",eq(artifact,{id:18129955145,name:"final-integrated-migration-52441574576-1",bytes:3418570,sha256:"2ad0069c131996429921e65e7a2debab706d1c6c1ab7647f2e095ac084d963bf",created_at:"2026-12-29T08:42:39Z"}));
check("source-candidate",input.source_candidate==="00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1"&&input.source_tree==="cf93856c95ce7cdbc468fee77003b0610adbdadd");
check("failed-native-outcomes",input.run_conclusion==="failure"&&input.job_conclusion==="failure");
check("twenty-one-original-step-outcomes",input.expected_steps.length===21&&eq(input.expected_steps,JSON.parse(X.records["templates/input.json"].text).expected_steps));
check("failed-FULL-skipped-audits-report",eq(input.expected_steps.slice(11,14).map(x=>x.conclusion),["failure","skipped","skipped"]));
check("request-unchanged-limits",eq(req.limits,{entries:128,expanded_bytes:67108864,member_bytes:16777216,regular_members:null,total_seconds:660,work_seconds:480}));
check("opaque-authorized",opaque.authorized===true&&backup.enabled===true);
check("opaque-reference",backup.root_authorization_reference==="git-blob:"+X.grant_identity.git_blob);
check("opaque-exact-archive",opaque.artifact_id===artifact.id&&opaque.archive_bytes===artifact.bytes&&opaque.archive_sha256===artifact.sha256&&backup.original_artifact_id===artifact.id&&backup.original_artifact_bytes===artifact.bytes&&backup.original_artifact_sha256===artifact.sha256);
check("opaque-target",opaque.destination===backup.destination_artifact&&backup.destination_artifact==="p196-opaque-original-52441574576-18129955145");
check("opaque-expiry",opaque.original_expires_at===backup.original_expires_at&&opaque.original_expires_at==="2027-01-28T08:42:37Z");
check("opaque-one-day",opaque.retention_days===1&&backup.retention_days===1);
check("opaque-no-Git-native",opaque.git_export_authorized===false&&opaque.native_acceptance_authorized===false&&backup.git_export_authorized===false&&backup.native_acceptance_authorized===false);
check("opaque-access",opaque.classification===backup.access_classification&&opaque.classification==="SAME_PUBLIC_REPOSITORY_SIGNED_IN_READ_ACCESS");
check("opaque-expiry-margin",opaque.expiry_margin_seconds===87600);
check("opaque-grant-expiry-room",Date.parse(grant.expires_at)+(86400+87600)*1000<=Date.parse(opaque.original_expires_at));
check("opaque-unvalidated",backup.member_validation_status==="UNVALIDATED_ORIGINAL_ARCHIVE");
check("actual22-unrun",grant.actual_fixtures_required===22&&grant.actual_fixtures===null&&R.actual22===null);
check("no-current-original-or-activation-credit",R.original_requests===0&&R.activation===null&&R.native_acceptance===false&&R.main_updated===false);
const helper=X.leaves["controls/collect_native_zip.py"].text,flow=X.leaves[".github/workflows/original-evidence-custody.yml"].text,tests=X.leaves["controls/test_original_custody.py"].text;
check("INPUT-encode-runtime-rule",helper.includes('json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\\n"'));
check("workflow-expected-event",flow.includes("github.event.created == false")&&flow.includes("github.event.before == '"+req.control_parent+"'")&&flow.includes("github.run_attempt == 1")&&flow.includes("github.event.forced == false")&&flow.includes("github.event.deleted == false")&&flow.includes("github.event.after == github.sha"));
check("workflow-exact-branch",flow.includes("github.ref == 'refs/heads/"+req.branch+"'"));
check("workflow-request-parent",flow.includes('request["control_parent"] == "'+req.control_parent+'"'));
check("workflow-current-fences",flow.includes('request["authorization"]["current_fence"] == 31')&&flow.includes('request["authorization"]["assembly_fence"] == 29'));
const literals=[...flow.matchAll(/json\.loads\(("(?:[^"\\]|\\.)*")\)/g)].map(m=>JSON.parse(JSON.parse(m[1])));
for(const [name,value] of [["supplemental",scope],["artifact",artifact],["steps",input.expected_steps],["prior",input.prior_evidence]])check("workflow-current-complete-literal/"+name,literals.some(x=>eq(x,value)));
check("helper-current-fence",helper.includes('CURRENT_EXECUTOR, CURRENT_FENCE = "301", 31'));
check("helper-sole-parent",helper.includes('PARENT = "'+req.control_parent+'"')&&helper.includes('parents == [PARENT], "ISOLATED_CONTROL_PARENT"'));
check("helper-six-leaf",helper.includes('set(entries) == CONTROL_PATHS, "ISOLATED_SIX_FILE_TREE"'));
check("helper-initial-head",helper.includes('self.remote_head() == self.head, "INITIAL_EXACT_BRANCH_HEAD"'));
check("helper-prepush-head-twice",helper.includes('self.remote_head(final) == parent, "REMOTE_EXPECTED_HEAD_CHANGED"')&&helper.includes('self.remote_head(final) == parent, "PREPUSH_HEAD_CHANGED"'));
check("helper-atomic-nonforce-push",helper.includes('["push", "--porcelain", "--atomic", "origin", commit + ":refs/heads/" + BRANCH]')&&helper.includes('require(not any(x.startswith("--force") or x.startswith("+") for x in args), "FORCE_FORBIDDEN")'));
check("helper-exact-push-readback",helper.includes('self.remote_head(final) == commit, "PUSH_READBACK"'));
check("helper-claim-before-metadata-before-ZIP",helper.indexOf("collector.durable_claim()")<helper.indexOf("collector.fresh_metadata()")&&helper.indexOf("collector.fresh_metadata()")<helper.indexOf("raw = collector.download_original()"));
check("helper-local-one-ZIP-intent",helper.includes('"maximum_original_zip_gets": 1')&&helper.includes('"original_zip_gets": 0'));
check("helper-byte-privacy-gate",helper.includes('require(self.completed_zip_privacy_check, "ZIP_PRIVACY_NOT_COMPLETE")'));
check("helper-compressed-bound",helper.includes("MAX_ARCHIVE = 8 * 1024**2"));
check("workflow-fixture-time-limit",flow.includes("timeout --signal=TERM --kill-after=5s 45s")&&flow.includes("python3 -I -B controls/test_original_custody.py"));
check("workflow-collector-time-limit",flow.includes("timeout --signal=TERM --kill-after=10s 690s")&&flow.includes("timeout-minutes: 20"));
const names=[...tests.matchAll(/^\s+def (test_[^(]+)\(/gm)].map(x=>x[1]);
check("literal22-methods",names.length===22&&new Set(names).size===22);
check("mandatory22-no-skip-result",tests.includes("suite.countTestCases() == 22")&&tests.includes("result.testsRun == 22")&&tests.includes("not result.skipped")&&tests.includes("not result.expectedFailures")&&tests.includes("not result.unexpectedSuccesses")&&tests.includes("not FORBIDDEN_ATTEMPTS"));
for(const x of input.prior_evidence){const rec=x.role==="closed-native-original-intake"?X.records["history/closed-original-intake.json"]:x.role==="closed-native-original-intent"?X.records["history/closed-original-intent.json"]:X.producer_source;
 check("prior/"+x.role+"/whole",!!rec&&pinok(x,rec.identity)&&pinok(H.pin(rec.text),x));
}
return {schema:"p196.supplemental-actual.independent-checks.v1",reviewer:"/root/prior_migration_review",checks:C,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,counts:{fresh_controller_leaves:6,fresh_controller_directories:4,fresh_controller_commit:1,fresh_parent_commit:1,fresh_parent_root:1,control_pairs:4,forward_spans:4,inverse_spans:4,semantic_insertions:semanticCount,fixture_method_names:names.length},qualifications:{actual_python:false,original_requests:0,activation:false,semantic_SOURCE_reused:X.source_review.identity,standalone_INPUT_hosting:false,fresh_Root_time_lease_ref_admission_required:true}};
};