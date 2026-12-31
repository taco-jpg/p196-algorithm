
return function review(I,H) {
 const C=[];
 const ck=(id,ok)=>C.push({id,pass:!!ok});
 const canon=v=>Array.isArray(v)?"["+v.map(canon).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}":JSON.stringify(v);
 const eq=(x,y)=>canon(x)===canon(y);
 const block=(s,a,b)=>{const x=s.indexOf(a),y=s.indexOf(b,x+a.length);if(x<0||y<0)throw Error("Missing block "+a);return s.slice(x,y);};
 const A=I.controller,a=JSON.parse(I.activation.body),commit=JSON.parse(I.commit.body),cmp=JSON.parse(I.compare.body);
 const P="research/checkpoints/direct196-5c8c/terminal-three-ci",W=".github/workflows/p196-terminal-three.yml";
 const g=A.sources[P+"/guard.py"],m=A.sources[P+"/maintenance.py"],w=A.sources[W],p=A.sources[P+"/prepare_closed_provider_refs.py"],e=A.sources[P+"/emit_maintenance_diagnostics.py"],t=A.sources["tools/test_audit_b3410_transport_metadata.py"],u=A.sources["tools/audit_checkpoints.py"];
 ck("activation.identity",eq(H.pin(I.activation.body),I.activation.pin));
 ck("candidate.exact",commit.sha==="b4a4c981d8ae38dd4937543c74a16fdc0f2a4d26");
 ck("candidate.tree",commit.tree.sha==="d4ce1a14b130b89264923e91ee662d1b044d9ffe");
 ck("candidate.parent",eq(commit.parents.map(x=>x.sha),["7feadee7413e13b89e1b0fdcb0c8e2247c650328"]));
 ck("candidate.manifest.pointer",eq(commit.message.split("\n").filter(x=>x.startsWith("Terminal-CI-Manifest: ")),["Terminal-CI-Manifest: "+I.activation.pin.git_blob]));
 ck("manifest.parent.event.base",a.base_commit===commit.parents[0].sha&&eq(a.parents,[a.base_commit])&&a.event_before===a.base_commit);
 ck("manifest.diagnostic.only",a.mode==="maintenance_only"&&a.diagnostic_only===true);
 ck("manifest.preparation.pending",a.independent_control_review.status==="PENDING"&&!a.independent_control_review.map);
 ck("frozen44.genuine.failure",a.frozen44_diagnostic_boundary.no_exemption===true&&a.frozen44_diagnostic_boundary.strict_snapshot_checks_unchanged===true&&a.frozen44_diagnostic_boundary.status==="GENUINE_ORIGINAL_PATH_COLLISION_UNRESOLVED");
 ck("compare.one.forward.commit",cmp.status==="ahead"&&cmp.ahead_by===1&&cmp.behind_by===0&&cmp.total_commits===1);
 ck("compare.base",cmp.base_commit.sha===a.base_commit&&cmp.merge_base_commit.sha===a.base_commit);
 ck("compare.exact.twenty",cmp.files.length===20&&eq(cmp.files.map(x=>x.filename).sort(),a.delta.map(x=>x.path).sort()));
 ck("manifest.counts",Object.keys(a.reviewed_files).length===75&&Object.keys(a.reviewed_maintenance_files).length===20&&Object.keys(a.unchanged_policy_files).length===9);
 const bound={...a.reviewed_files,...a.reviewed_maintenance_files,...a.unchanged_policy_files};
 for(const [path,pin]of Object.entries(bound)){
  const h=I.head_tree_inventory.files[path];ck("tree.bound:"+path,h&&h.kind==="blob"&&h.mode===pin.mode&&h.git_blob===pin.git_blob&&h.size===pin.bytes);
 }
 for(const [path,pin]of Object.entries(a.unchanged_policy_files)){
  const b=I.base_tree_inventory.files[path];ck("tree.unchanged:"+path,b&&b.mode===pin.mode&&b.git_blob===pin.git_blob&&b.size===pin.bytes);
 }
 for(const r of a.delta){
  for(const [side,rows]of [["old",I.base_tree_inventory.files],["new",I.head_tree_inventory.files]]){
   const x=rows[r.path],v=r[side];ck("tree.delta."+side+":"+r.path,v===null?x===null:x&&x.mode===v.mode&&x.git_blob===v.git_blob);
  }
  const c=cmp.files.find(x=>x.filename===r.path);ck("compare.blob:"+r.path,c&&c.sha===r.new.git_blob&&c.status===(r.old===null?"added":"modified"));
 }
 ck("whole.twenty.sources",Object.keys(A.sources).length===20);
 for(const [path,body]of Object.entries(A.sources)){
  const h=H.pin(body),pin=bound[path];ck("whole.source:"+path,["bytes","sha256","git_blob"].every(k=>h[k]===pin[k]&&h[k]===A.pins[path][k]));
 }
 for(const [path,pin]of Object.entries(I.independent_selected))ck("independent.read:"+path,H.pin(A.sources[path]).git_blob===pin);
 const originalNames=[".github/workflows/verify.yml","AGENTS.md","tools/audit_preservation.py","tools/check_documentation_language.py","tools/check_references.py","tools/lean_source.py","tools/prepare_git_evidence_refs.py","tools/research_catalog.py","tools/verify.py"];
 ck("guard.nine.policies",eq(Object.keys(a.unchanged_policy_files).sort(),originalNames.sort()));
 ck("guard.edited.auditor.honest",eq(Object.keys(a.reviewed_policy_changes),["tools/audit_checkpoints.py"])&&!a.unchanged_policy_files["tools/audit_checkpoints.py"]&&eq(a.reviewed_policy_changes["tools/audit_checkpoints.py"].selected,a.reviewed_maintenance_files["tools/audit_checkpoints.py"]));
 ck("guard.original.auditor",a.reviewed_policy_changes["tools/audit_checkpoints.py"].original.git_blob==="0a63d61147b036cd45114cb4a88f05101e750d63");
 const guardClauses=[
 ["diagnostic-only",'require(activation["mode"] == "maintenance_only"','and activation.get("diagnostic_only") is True'],
 ["genuine-review",'review.get("status") == "PASS"','HEX40.fullmatch(review.get("map", ""))'],
 ["first-attempt",'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'],
 ["exact-event",'event["after"] == sha and event["before"] == activation["event_before"]','not event.get("deleted") and not event.get("forced")'],
 ["fixed-ref",'TEMP_REF = "refs/heads/research/direct196-terminal-three-5c8c"'],
 ["archives-only",'not path.endswith(".lean")'],
 ["raw-worktree",'disk.read_bytes() == raw','mode == expected["mode"]'],
 ["whole-delta",'sorted(actual_names) == sorted(expected_names)','old.get(path) == row["old"] and new.get(path) == row["new"]'],
 ["clean-checkout",'"Unexpected tracked worktree mutation before stage"','"Unexpected untracked worktree file before stage"']
 ];
 for(const [name,...clauses]of guardClauses)ck("guard."+name,clauses.every(x=>g.includes(x)));

 const oldCommands=block(A.original_maintenance,"        commands = [","        for label, argv in commands:");
 ck("maintenance.twelve.literal",block(m,"        commands = [","        for label, argv in commands:").replace("            *repair_commands,\n","")===oldCommands);
 ck("maintenance.twelve.count",(oldCommands.match(/^\s+\("[^"]+",/gm)||[]).length===12);
 ck("maintenance.command.literal",block(A.original_maintenance,"    def command(label, argv):","    def check_mutations()")===block(m,"    def command(label, argv):","    def check_mutations()"));
 const mc=[
 ["failfast",'require(row["status"] == "PASS", "Required maintenance command failed: " + label)'],
 ["no-child-token",'if k != "TERMINAL_ACTIONS_TOKEN"'],
 ["process-group","start_new_session=True","os.killpg(proc.pid, signal.SIGKILL)"],
 ["time-bounds","MAX_SECONDS = 2400",'"timeout_seconds": min(1200, remaining-5)'],
 ["diagnostic-only",'"This run permits diagnostic maintenance only"'],
 ["bytecode-outside-checkout",'str(out/"python-bytecode")','cfile=str(target),doraise=True'],
 ["selftest-before-export",'diagnostic_tests["status"] == "PASS"',"from emit_maintenance_diagnostics import emit"],
 ["no-status-upgrade",'if not result["status"].startswith("FAILED"):','result["status"] = "FAILED_DIAGNOSTIC_EXPORT"'],
 ["generated-only",'set(names) <= allowed','"manually_edited": False'],
 ["zeroLean-check",'"building 0 module(s); auditing 0 project(s)"']
 ];
 for(const [name,...xs]of mc)ck("maintenance."+name,xs.every(x=>m.includes(x)));
 ck("maintenance.B3410.dedicated-once",(m.match(/"--inspect-originals"/g)||[]).length===1&&m.includes('"--repo", ".", "--inspect-originals"'));
 const wc=[
 ["fixed-push","on:\n  push:\n    branches:\n      - research/direct196-terminal-three-5c8c\n"],
 ["read-permissions","permissions:\n  contents: read\n  actions: read\n"],
 ["no-cancel","cancel-in-progress: false"],
 ["native-disabled","  native:\n    needs: maintenance\n    if: >-\n      false &&"],
 ["artifact-always","      - name: Preserve actual maintenance and exact generated-output patch\n        id: export\n        if: always()","compression-level: 0","retention-days: 90"]
 ];
 for(const [name,...xs]of wc)ck("workflow."+name,xs.every(x=>w.includes(x)));
 ck("workflow.no.dispatch.or-write",!w.includes("workflow_dispatch:")&&!w.includes("contents: write"));
 ck("workflow.depth13",w.slice(0,w.indexOf("  native:\n")).includes("fetch-depth: 13"));
 ck("workflow.native-depth1",w.slice(w.indexOf("  native:\n")).includes("fetch-depth: 1"));
 ck("workflow.no-persist",(w.match(/persist-credentials: false/g)||[]).length===2);
 for(const [name,body]of [["guard",g],["maintenance",m],["common",A.original_native_common]])ck("workflow.bootstrap-hash:"+name,w.includes(H.pin(body).sha256));
 const route=JSON.parse(I.ancestry.body),chain=a.checkout_depth_binding.actual_commits_oldest_first;
 ck("ancestry.own.compare",route.status==="ahead"&&route.behind_by===0&&route.ahead_by===11&&route.merge_base_commit.sha===chain[0]);
 ck("ancestry.order",eq([route.base_commit.sha,...route.commits.map(x=>x.sha)],chain));
 for(let i=1;i<chain.length;i++)ck("ancestry.edge:"+chain[i],eq(A.ancestry_commits[chain[i]].parents.map(x=>x.sha),[chain[i-1]]));
 ck("ancestry.depth-bound",chain.length+1===13&&chain[chain.length-1]===a.base_commit);
 const px=A.original_metadata_helper.replace("from native_common import require, unique_json, identity, atomic_json","from native_common import require, unique_json, identity, atomic_json, VerificationError").replaceAll("self.assertRaises(ValueError)","self.assertRaises(VerificationError)");
 ck("prepare.exact.API.delta",p===px);
 ck("prepare.nine.tests",(p.match(/^\s+def test_/gm)||[]).length===9);
 ck("prepare.literal.declarations",p.includes('rows == data["entries"]')&&p.includes('== data["manifest_bindings"]'));
 ck("prepare.single.approved.fetch",(p.match(/existing\.fetch\(root, "--depth=1", "--filter=blob:none", "origin", \*missing\)/g)||[]).length===1);
 ck("prepare.metadata.only",p.includes('original_git.lookup(root, row["commit"], row["path"])')&&p.includes('"payload_bytes_rehashed": False'));
 ck("prepare.current.guard",p.includes("load_activation(root, control)")&&p.includes("read_exact_tree_file(root, name, pin)"));
 ck("prepare.inventory.pin",p.includes("44d456281f8ca2429c27eb4688f12b48bc62b873"));
 ck("B3410.default.forward",t===A.original_b3410_tests.replace(/^REPO = None$/m,"REPO = Path(__file__).resolve().parents[1]"));
 ck("B3410.default.inverse",t.replace(/^REPO = Path\(__file__\)\.resolve\(\)\.parents\[1\]$/m,"REPO = None")===A.original_b3410_tests);
 ck("B3410.CLI.strict",t.includes("REPO = args.repo.resolve(strict=True)")&&t.includes('parser.add_argument("--repo", type=Path, required=True)'));
 ck("B3410.methods.27",(t.match(/^\s+def test_/gm)||[]).length===27);
 ck("B3410.actual.inspection",t.includes("if args.inspect_originals:")&&t.includes('summary["original_failures"] = sum(')&&t.includes('return 1 if summary.get("original_failures", 0) else 0'));

 const ex=A.original_exporter.replace("from native_common import require, identity, unique_json, atomic_json, safe_member","from native_common import require, identity, unique_json, atomic_json, safe_member, VerificationError").replace('name = safe_member(row["path"])','name = safe_member(row["path"]).as_posix()').replace("except (ValueError, KeyError, TypeError, OSError) as error:","except (VerificationError, ValueError, KeyError, TypeError, OSError) as error:").replaceAll("self.assertRaises(ValueError)","self.assertRaises(VerificationError)");
 ck("exporter.exact.API.delta",e===ex);
 ck("exporter.defined.exception",A.original_native_common.includes("class VerificationError(RuntimeError):")&&A.original_native_common.includes("raise VerificationError(message)"));
 ck("exporter.defined.path",A.original_native_common.includes("value = PurePosixPath(name)")&&e.includes('safe_member(row["path"]).as_posix()'));
 ck("exporter.six.tests",(e.match(/^\s+def test_/gm)||[]).length===6);
 const ec=[
 ["whole-log-pin",'identity(raw) == {key: row[key] for key in ("bytes", "sha256", "git_blob")}'],
 ["unique-summary","len(summaries) == 1",'observed == (value["manifest_count"], value["file_record_count"], value["failure_count"])'],
 ["complete-count",'count == value["failure_count"]'],
 ["raw-bounds","MAX_LOG_BYTES = 4 * 1024**2","MAX_MEMBER_BYTES = 8 * 1024**2","MAX_TOTAL_BYTES = 16 * 1024**2"],
 ["wire-bounds","MAX_GZIP_BYTES = 4 * 1024**2","WIRE_PART_BYTES = 32768"],
 ["honest-omissions",'"PARTIAL_EXPLICIT_OMISSIONS"','"OMITTED_COMPRESSED_BOUND_USE_ORIGINAL_ARTIFACT"','"FAILURE_PROJECTION_UNAVAILABLE_USE_ORIGINAL_ARTIFACT"'],
 ["unchanged-status",'"audit_status_changed": False']
 ];
 for(const [name,...xs]of ec)ck("exporter."+name,xs.every(x=>e.includes(x)));
 ck("exporter.failure-set-matches-auditor",e.includes('MANIFEST_FAILURES = {"needs-schema-review", "failed", "generated-not-rerun"}')&&u.includes('failures += sum(row["status"] in {"needs-schema-review", "failed", "generated-not-rerun"} for row in manifests)'));
 const d=JSON.parse(I.auditor_delta.body);let f=I.auditor_base.body,b=u;
 ck("auditor.base.identity",eq(H.pin(I.auditor_base.body),d.base));
 ck("auditor.selected.identity",eq(H.pin(u),d.selected));
 for(const [i,r]of d.additions.entries()){
  ck("auditor.unique.insert."+i,f.split(r.after).length===2);f=f.replace(r.after,r.after+r.insert);
  ck("auditor.unique.inverse."+i,b.split(r.insert).length===2);b=b.replace(r.insert,"");
 }
 ck("auditor.six.lines",d.additions.reduce((n,r)=>n+r.insert.split("\n").length-1,0)===6);
 ck("auditor.full.forward",f===u);ck("auditor.full.inverse",b===I.auditor_base.body);
 ck("auditor.original.callback",u.includes("inspect_native494839_control_manifests(name, value, rows, check=check, root=ROOT)"));
 ck("auditor.strict.snapshot.unchanged",I.auditor_base.body.includes("inspect_git_snapshot_reuse(name, value, rows, root=ROOT)")&&u.includes("inspect_git_snapshot_reuse(name, value, rows, root=ROOT)"));
 return {schema:"p196.independent.diagnostic.controller-source-review.v1",status:C.every(x=>x.pass)?"PASS_SOURCE_METADATA_REVIEW":"FAIL",passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,checks:C,qualification:"Only source and immutable metadata checks ran in V8. No Python fixtures, maintenance, payload acquisition, native proof or ref action. The prepared manifest remains PENDING until Root binds this completed review in a same-tree, same-parent successor."};
};