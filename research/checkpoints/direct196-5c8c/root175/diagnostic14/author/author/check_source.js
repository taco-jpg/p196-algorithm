return (function () {
const checks=[];
function check(ok,label){checks.push({label,ok:!!ok});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function sortedKeys(x){return Object.keys(x).sort();}
function s(k){return I.files[k].raw;}
function part(text,a,b){const start=text.indexOf(a);if(start<0)throw new Error(a);const end=text.indexOf(b,start+a.length);if(end<0)throw new Error(b);return text.slice(start,end);}
for(const [key,row] of Object.entries(I.files))check(eq(H.pin(row.raw),row.pin),"whole source/input pin "+key);
const A=JSON.parse(s("activation")),N=JSON.parse(s("activation_new"));
check(eq(N.parents,["b77b2393a5e7f2bac85af81eaa2f2c3232e19ad3","eadf4c258aa93e8424d0f3a04b1db9ff8dbdf152"]),"exact ordered two parents");
check(N.base_commit===N.event_before&&N.base_commit===N.parents[0],"exact first-parent lease");
check(eq(I.actual_commit.parents.map(x=>x.sha),N.parents),"actual detached commit parents");
check(I.actual_commit.tree.sha===I.candidate_tree&&I.actual_commit.sha===I.candidate_commit,"actual commit/tree");
check(I.actual_commit.message.split("Terminal-CI-Manifest: ").length===2&&I.actual_commit.message.trim().endsWith(I.files.activation_new.pin.git_blob),"single exact manifest trailer");
check(I.actual_compare.merge_base_commit.sha===N.base_commit&&I.actual_compare.behind_by===0,"actual base is ancestor");
check(I.actual_compare.files.length===5&&eq(I.actual_compare.files.map(x=>x.filename).sort(),N.delta.map(x=>x.path).sort()),"entire exact five-path compare");
check(N.mode==="maintenance_only"&&N.diagnostic_only===true,"diagnostic only");
check(N.independent_control_review.status==="PENDING","unactivated pending genuine peer");
check(eq(A.unknown_prior_runs_untouched,N.unknown_prior_runs_untouched),"unknown original runs unchanged");
check(eq(A.unchanged_policy_files,N.unchanged_policy_files),"all nine unchanged policies literal");
check(eq(A.reviewed_maintenance_files,N.reviewed_maintenance_files),"all twenty maintenance inputs literal");
check(eq(A.reviewed_generated_outputs,N.reviewed_generated_outputs),"all original generated output pins literal");
check(eq(A.frozen44_diagnostic_boundary,N.frozen44_diagnostic_boundary),"genuine frozen44 boundary literal");
check(eq(N.preserved_diagnostic13_control.manifest,I.files.activation.pin),"original diagnostic13 manifest preserved");
check(N.preserved_run13.custody.git_blob===I.files.run13_packet.pin.git_blob&&N.preserved_run13.native_status==="SKIPPED","actual failure custody retained");
for(const [path,row]of Object.entries(A.reviewed_files)){
 const changed=I.selected_files.some(x=>x.path===path);
 check(changed||eq(row,N.reviewed_files[path]),"inherited execution row "+path);
}
check(Object.keys(N.reviewed_files).length===77,"exact77 execution inputs");
for(const row of I.selected_files){
 check(eq(N.reviewed_files[row.path],{mode:row.mode,...row.pin}),"selected full input "+row.path);
 const delta=N.delta.find(x=>x.path===row.path);
 check(!!delta&&eq(delta.new,{mode:row.mode,git_blob:row.pin.git_blob}),"exact new delta leaf "+row.path);
 check(eq(delta.old,A.reviewed_files[row.path]?{mode:A.reviewed_files[row.path].mode,git_blob:A.reviewed_files[row.path].git_blob}:null),"exact old delta leaf "+row.path);
}
function inverse(current,prefix){
 let text=current;
 for(const d of I.source_deltas.filter(x=>x.file.startsWith(prefix)).slice().reverse()){
  const count=text.split(d.after).length-1;check(count===(d.count||1),"inverse occurrence "+d.file);
  text=text.split(d.after).join(d.before);
 }
 return text;
}
check(inverse(s("guard_new"),"guard.")===s("guard"),"whole guard inverse");
check(inverse(s("maintenance_new"),"maintenance.")===s("maintenance"),"whole maintenance inverse");
check(inverse(s("workflow_new"),"workflow.")===s("workflow"),"whole workflow inverse");
let c=s("a0_caller");for(const d of I.a0_status_delta.slice().reverse()){check(c.split(d.after).length===2,"caller reporting-only inverse occurrence");c=c.replace(d.after,d.before);}check(c===s("a0_caller_original"),"original caller retained with exact reporting-only inverse");
const expectedPolicy={mode:"100644",bytes:229020,sha256:"0a46133912cb62c69dc439267b58cba7ae2fda4a32f8be1c9b27ef9da6240eb8",git_blob:"7369703abba747d41bd4f098297948c4630bbe83"};
const policy=N.reviewed_policy_changes["tools/audit_checkpoints.py"];
check(eq(policy.original,A.reviewed_policy_changes["tools/audit_checkpoints.py"].original),"original0a63 pin literal");
check(policy.original_base_commit==="7feadee7413e13b89e1b0fdcb0c8e2247c650328","preserved original7fe base");
check(eq(policy.current_base,expectedPolicy)&&eq(policy.selected,expectedPolicy),"honest unchanged current7369 policy");
check(I.current_base_commit.parents.length===1&&I.current_base_commit.parents[0].sha===policy.original_base_commit,"actual current-base policy ancestry");
check(s("guard_new").includes('tree_rows(root, ORIGINAL_POLICY_BASE')&&s("guard_new").includes('tree_rows(root, EXPECTED_BASE'),"both original and current policy path checks retained");
check(part(s("maintenance_new"),"    def command(", "    def check_mutations(")===part(s("maintenance"),"    def command(", "    def check_mutations("),"original fail-fast command body literal");
check(part(s("maintenance_new"),"        commands = [","        for label, argv in commands:")===part(s("maintenance"),"        commands = [","        for label, argv in commands:"),"all12 original mandatory commands literal and ordered");
check(part(s("maintenance_new"),"        b3410_metadata_code = ","        repair_commands = [")===part(s("maintenance"),"        b3410_metadata_code = ","        repair_commands = ["),"original exact M203 fetch and metadata checks literal");
check(s("maintenance_new").indexOf('("diagnostic-export-tests"')<s("maintenance_new").indexOf('("a0-original-nine-pure-tests"')&&s("maintenance_new").indexOf('("a0-original-nine-pure-tests"')<s("maintenance_new").indexOf('("closed-provider-ref-tests"'),"a0 after exporter and before metadata or later handler failures");
check(s("maintenance_new").includes('PACKET + "/prepare_a0_pure.py"})'),"new caller included in mandatory py_compile");
check(s("workflow_new").includes("      false &&\n"),"native job hardfalse");
check(s("workflow_new").includes("  contents: read\n  actions: read\n"),"read-only workflow permissions");
check(s("workflow_new").includes("          fetch-depth: 14\n")&&s("workflow_new").includes("          fetch-depth: 1\n")&&!s("workflow_new").includes("fetch-depth: 0"),"bounded maintenance14/native1 history");
const bootstrap=[...s("workflow_new").matchAll(/"(native_common\.py|guard\.py|maintenance\.py|run_native\.py)":"([0-9a-f]{64})"/g)];
check(bootstrap.length===6,"all six workflow bootstrap occurrences enumerated");
for(const [,name,sha]of bootstrap){const path=N.packet+"/"+name;check(N.reviewed_files[path].sha256===sha,"bootstrap whole hash "+name);}
const V=JSON.parse(s("a0_inventory")),M=JSON.parse(s("a0manifest"));
check(V.entries.length===24&&M.files.length===23,"manifest23 plus originalmanifest");
check(V.total_bytes===3270655&&V.entries.reduce((sum,r)=>sum+r.pin.bytes,0)===3270655,"exact24 byte total");
check(V.manifest_pin.git_blob===I.files.a0manifest.pin.git_blob&&eq(V.manifest_pin,I.files.a0manifest.pin),"whole original a0 manifest");
check(eq(V.entries.filter(x=>x.name!=="MANIFEST.json").map(x=>({name:x.name,mode:x.mode,pin:x.pin})),M.files),"all23 original manifest rows literal");
check(I.original_source_packet_tree.sha===V.source_packet_tree&&!I.original_source_packet_tree.truncated,"complete actual original packet tree");
for(const row of V.entries){
 const archived=["MANIFEST.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json"].includes(row.name)?row.name+".txt":row.name;
 const actual=I.original_source_packet_tree.tree.find(x=>x.path===archived);
 check(row.stored_path===V.source_prefix+"/"+archived,"exact materialization mapping "+row.name);
 check(actual&&actual.mode==="100644"&&actual.type==="blob","exact original regular mode "+row.name);
 check(actual&&actual.sha===row.pin.git_blob&&actual.size===row.pin.bytes,"exact original tree identity/size "+row.name);
 check(row.pin.bytes<=2*1024**2&&!row.name.endsWith(".olean"),"bounded text input "+row.name);
}
check(I.original_source_commit.sha===N.parents[1]&&I.original_source_commit.tree.sha==="ff779f5456165a24f2607b7c99fc6ed2ab6389f4","actual original Root172 parent/tree");
check(I.original_ancestry_compare.merge_base_commit.sha==="01d0d35da774b830313f7a4b0f15cb5c2c220a06"&&I.original_ancestry_compare.base_commit.sha===I.original_ancestry_compare.merge_base_commit.sha&&I.original_ancestry_compare.ahead_by===45&&I.original_ancestry_compare.behind_by===0,"original M203 exact ancestor of source parent");
check(N.checkout_depth_binding.current_snapshot_inclusive_commits===13&&N.checkout_depth_binding.proposed_direct_successor_depth===14,"fresh first-parent depth count");
check(N.checkout_depth_binding.actual_commits_oldest_first.length===13&&N.checkout_depth_binding.actual_commits_oldest_first.at(-1)===N.base_commit,"exact thirteen observed first-parent commits");
check(s("a0_caller").includes('"native_actions": 0')&&s("a0_caller").includes('"provider_downloads": 0')&&s("a0_caller").includes('"ref_mutations": 0'),"explicit caller zero-execution scope");
check(s("a0_caller").includes('not out.is_relative_to(root)')&&s("a0_caller").includes('not root.is_relative_to(out)')&&s("a0_caller").includes('not out.exists()'),"outside-checkout exclusive result custody");
check(s("a0_caller").includes('preparation.fetch(root, "origin", *missing)')&&s("a0_caller").includes("len(missing) <= 24"),"one bounded exact-text ordinary fetch");
check(s("a0_caller").includes('evidence.lookup(root, SOURCE_COMMIT, row["stored_path"])')&&s("a0_caller").includes('identity(raw) == row["pin"]'),"full original path and byte checks");
check(s("a0_caller").includes('["PATH"')===false&&s("a0_caller").includes('("PATH", "LANG", "LC_ALL", "HOME", "TMPDIR", "SYSTEMROOT")'),"original child environment allowlist");
check(s("a0_caller").includes('config["enabled"] is False')&&s("a0_caller").includes('config["task"] is None')&&s("a0_caller").includes('config["current_control_review_pin"] is None'),"unactivated original config required");
check(s("a0_caller").includes('"--manifest-sha256", MANIFEST_PIN["sha256"]')&&s("a0_caller").includes('str(packet / "prepare_receiver.py")'),"exact original pure producer entry only");
check(s("a0_caller").includes('timeout=180, check=False')&&s("a0prepare").includes('timeout=60,check=False'),"bounded outer/original test budgets");
check(s("a0_caller").includes('== [b"9"]')&&s("a0_caller").includes('== [b"OK"]'),"exact nine successful tests no skips");
check(s("a0_caller").includes('value["test_output_pin"] == identity(tests_raw)')&&s("a0_caller").includes('value["test_exit_code"] == 0'),"original actual test output and returncode bound");
check((s("a0tests").match(/^    def test_/gm)||[]).length===9,"original nine test methods whole");
check(s("a0prepare").includes('subprocess.run([sys.executable,"-I",str(root/"test_receiver_context.py")]'),"original producer invokes its unchanged nine tests");
check(s("a0prepare").includes('receiver.validate_closed_manifest(closure,plan)')&&!s("a0prepare").includes('receiver.main('),"producer uses pure closure validation not native main");
check(s("a0_caller").includes('identity(regular(packet / row["name"], MAX_FILE_BYTES)) == row["pin"]'),"whole post-test input immutability");
check(!s("a0_caller").includes('receiver.main(')&&!s("a0_caller").includes('git", "push')&&!s("a0_caller").includes('urllib'),'caller has no native dispatch push or extra HTTP interface');
const C=JSON.parse(s("a0_config"));check(C.enabled===false&&C.task===null&&C.current_control_review_pin===null,"actual original config remains disabled");
check(!s("a0_inventory").includes('"name": "MANIFEST.json.txt"'),"archive aliases materialize original manifest name");
const failures=checks.filter(x=>!x.ok);
return {schema:"p196.terminal.diagnostic14.author-checks.v1",status:failures.length?"FAILED_AUTHOR_CHECKS":"PASS_SOURCE_METADATA_ONLY",passed:checks.length-failures.length,failed:failures.length,checks,python:"NOT_RUN",a0_nine_tests:"NOT_RUN",maintenance:"NOT_RUN",native_actions:0,ref_mutations:0};
})();