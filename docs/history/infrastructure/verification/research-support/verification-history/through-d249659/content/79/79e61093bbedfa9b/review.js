function reviewRuntime(R,H){
 const rows=[],check=(id,ok,detail)=>rows.push({id,passed:!!ok,detail:detail||null}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=R.source,t=R.tests,p="research/checkpoints/direct196-5c8c/terminal-three-ci/",name=p+"runtime/OFFICIAL_LEAN_MANIFEST.json";
 const pins=JSON.parse(s.slice(s.indexOf("PINS = ")+7,s.indexOf("\ndef require")).trim()),a=JSON.parse(R.base_activation);
 const map=JSON.parse(R.author_packet),note=JSON.parse(R.author_note);
 check("source-exact-selected",H.pin(s).git_blob==="2cf61e5bbb920dfc9523340083fa1c4955c52184"&&H.pin(s).bytes===7779);
 check("tests-exact-selected",H.pin(t).git_blob==="f90d43b40a8eda63a1fc24801a140cbd183efbfd"&&H.pin(t).bytes===3622);
 for(const [kind,raw]of[["source",s],["tests",t]]){check("author-note-pin:"+kind,eq(H.pin(raw),note[kind]));}
 check("exact-name-only",s.includes('NAME = PREFIX + "runtime/OFFICIAL_LEAN_MANIFEST.json"')&&s.includes("if name != NAME:\n        return None"));
 check("keyword-root-interface",s.includes("def inspect(name, value, rows, *, root):"));
 check("fixed-schema",s.includes('SCHEMA = "p196-official-lean419-runtime-archive-v1"'));
 check("four-pinned-controls",Object.keys(pins).length===4&&eq(Object.keys(pins).sort(),Object.keys(R.controls).sort()));
 for(const [path,pin]of Object.entries(pins)){
   const actual=H.pin(R.controls[path]),old=a.reviewed_files[path];
   check("whole-control:"+path,eq(actual,pin),actual);
   check("literal-N-control:"+path,!!old&&["bytes","sha256","git_blob"].every(k=>old[k]===pin[k])&&old.mode==="100644");
   check("author-existing-control:"+path,map.existing_bodies.some(x=>x.path===path&&["bytes","sha256","git_blob"].every(k=>x[k]===pin[k])));
 }
 const v=JSON.parse(R.controls[name]),c=JSON.parse(R.controls[p+"runtime/ORIGINAL_TOOL_EXPORT_CONTROL.json"]),o=JSON.parse(R.controls[p+"runtime/OBSERVED_TOOL_ARTIFACT.json"]),rest=R.controls[p+"restore_runtime.py"];
 check("actual-metadata-schema",v.schema==="p196-official-lean419-runtime-archive-v1"&&v.release==="v4.19.0");
 check("actual-all-entry-count",v.files.length===4617);
 const f=v.files.filter(x=>x.type==="file"),l=v.files.filter(x=>x.type==="symlink");
 check("actual-kinds",f.length===4605&&l.length===12&&f.length+l.length===v.files.length);
 const safe=n=>typeof n==="string"&&n.length>0&&!n.startsWith("/")&&!/[\0\\]/.test(n)&&n.split("/").every(x=>x!==""&&x!=="."&&x!=="..");
 check("every-member-name",v.files.every(x=>x&&typeof x==="object"&&safe(x.path)));
 check("unique-all-members",new Set(v.files.map(x=>x.path)).size===4617);
 check("every-regular-record",f.every(x=>Number.isInteger(x.bytes)&&x.bytes>=0&&Number.isInteger(x.mode)&&typeof x.sha256==="string"&&/^[0-9a-f]{64}$/.test(x.sha256)));
 check("every-link-record",l.every(x=>typeof x.target==="string"&&x.target.length>0&&!x.target.includes("\0")));
 const byPath=new Map(v.files.map(x=>[x.path,x]));
 for(const link of l){let current=link.path;const seen=new Set();let valid=true;while(byPath.get(current)?.type==="symlink"){if(seen.has(current)){valid=false;break;}seen.add(current);const row=byPath.get(current);const part=current.split("/");part.pop();for(const x of row.target.split("/")){if(x===".."){if(!part.length){valid=false;break;}part.pop();}else if(x!==".")part.push(x);}current=part.join("/");}
   check("retained-link-namespace:"+link.path,valid&&byPath.get(current)?.type==="file"&&seen.size<=12,{terminal:current,hops:seen.size});
 }
 check("pinned-archive-metadata",eq(v.archive,{name:"lean-4.19.0-linux.tar.zst",bytes:343842845,sha256:"6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"}));
 check("original-lean-pin",v.pinned_executables["bin/lean"]===c.lean_sha256&&c.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 check("tool-only-control",c.purpose==="TOOL_RECOVERY_ONLY"&&c.toolchain==="leanprover/lean4:v4.19.0"&&c.p196_compilations===0&&c.p196_replays===0&&c.proof_acceptance_credit===0);
 check("observed-original-artifact",o.id===17786433755&&o.workflow_run.id===51633588102&&o.digest==="sha256:5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8");
 check("zero-original-math-claims",v.P196_compilations===0&&v.official_kernel_replays===0&&v.solver_calls===0);
 check("retained-byte-precondition",s.includes('path.stat().st_size == PINS[name]["bytes"]')&&s.includes("identity(raw) == PINS[name]"));
 check("retained-symlink-boundary",s.includes("path.is_file() and not path.is_symlink() and path.resolve() == path"));
 check("retained-mode-precondition",s.includes("stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH"));
 check("root-normalization",s.includes("root = Path(root).resolve()"));
 check("duplicate-json-rejection",s.includes('require(key not in result, "Duplicate JSON object key")')&&s.includes("object_pairs_hook=unique_object"));
 check("supplied-value-tied-to-raw",s.includes('parse(raw[NAME]) == value and value.get("schema") == SCHEMA'));
 check("all-controls-before-returned-rows",s.indexOf("raw = {name: retained(root, name) for name in PINS}")<s.indexOf("control_rows = ["));
 check("success-only-row-extension",s.indexOf("verified_rows, details = verify(root, value)")<s.indexOf("rows.extend(verified_rows)")&&s.slice(s.indexOf("except (ValueError")).indexOf("rows.extend")===-1);
 check("control-rows-only",s.includes('"role": "pinned-external-runtime-control"')&&s.includes("} for name, body in raw.items()]")&&!s.includes("rows.extend(entries)"));
 check("control-status-not-archive-status",s.includes('"status": "verified"')&&s.includes('"runtime_bytes_verified": False')&&s.includes('"runtime_acquired": False')&&s.includes('"compiler_acceptance_claimed": False'));
 check("explicit-validator-provenance",s.includes('"validator": PREFIX + "restore_runtime.py"')&&s.includes('"validator_sha256": PINS[PREFIX + "restore_runtime.py"]["sha256"]'));
 check("failure-is-schema-review",s.includes('"status": "needs-schema-review"')&&s.includes("except (ValueError, KeyError, TypeError, OSError) as error:")&&s.includes('result["error"] = str(error)'));
 check("no-archive-or-tool-actions",!/^import (?:subprocess|urllib|requests|tarfile|zipfile|os)\b/m.test(s)&&!/\b(?:exec|eval|compile|open)\s*\(/.test(s)&&!/\.(?:write_bytes|write_text|unlink|mkdir|chmod)\(/.test(s));
 const names=[...t.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
 check("six-tests",names.length===6);
 const required=["test_original_archive_inventory_is_metadata_without_member_checkout","test_missing_retained_control_still_fails","test_changed_validator_bytes_still_fail","test_supplied_inventory_must_match_the_retained_raw_body","test_symlink_alias_of_exact_control_is_rejected","test_unrelated_file_manifest_keeps_ordinary_resolution"];
 for(const n of required)check("test-presence:"+n,names.includes(n));
 check("tests-real-original-fixture",t.includes('for name in audit.PINS:')&&t.includes('shutil.copyfile(REPOSITORY / name, target)')&&t.includes('self.value = json.loads((self.root / audit.NAME).read_bytes())'));
 check("tests-private-temporary-root",t.includes("tempfile.TemporaryDirectory()")&&t.includes("self.addCleanup(self.temporary.cleanup)")&&t.includes("self.root = Path(self.temporary.name).resolve()"));
 check("positive-test-no-runtime-files",t.includes('self.assertFalse((self.root / audit.PREFIX / "runtime/LICENSE").exists())'));
 check("positive-test-no-acceptance",['result["runtime_bytes_verified"]','result["runtime_acquired"]','result["compiler_acceptance_claimed"]'].every(x=>t.includes("self.assertFalse("+x+")")));
 check("positive-test-four-rows",t.includes('{row["declared_path"] for row in rows}, set(audit.PINS)'));
 check("negative-missing-all-four",t.includes("with self.subTest(name=name):")&&t.includes("path.unlink()")&&t.includes("path.write_bytes(raw)"));
 check("negative-changed-bytes",t.includes('path.write_bytes(path.read_bytes() + b"\\n")'));
 check("negative-supplied-value",t.includes('value["files"][0]["path"] = "different-member"'));
 check("negative-real-symlink",t.includes("path.symlink_to(REPOSITORY / name)"));
 check("negative-fallthrough",t.includes('audit.inspect("research/checkpoints/unrelated/MANIFEST.json"')&&t.includes("self.assertIsNone(result)"));
 check("negative-no-partial-rows",[...t.matchAll(/self\.assertEqual\(rows, \[\]\)/g)].length===5);
 check("actual-runtime-verifier-stays-separate",rest.includes("def _verify_runtime(toolchain, checker, official, budget):")&&rest.includes("Restored official file identity mismatch")&&rest.includes("Restored checker differs from the exact official same-object executable"));
 check("inspector-does-not-import-runtime",!s.includes("import restore_runtime")&&!s.includes("restore("));
 check("existing-failure-counter-includes-schema",R.original_auditor.includes('failures += sum(row["status"] in {"needs-schema-review", "failed", "generated-not-rerun"} for row in manifests)'));
 check("original-auditor-pinned",H.pin(R.original_auditor).git_blob==="0a63d61147b036cd45114cb4a88f05101e750d63");
 check("no-dispatcher-edit-reviewed",map.integration_status==="NO_DISPATCHER_EDIT_OR_ACTIVATION_YET");
 check("python-status-not-run",map.status==="SOURCE_ONLY_PYTHON_NOT_RUN"&&note.Python_tests==="NOT_RUN");
 return {schema:"p196.external-runtime-inspector.distinct-checks.v1",status:rows.every(x=>x.passed)?"PASS_SOURCE_METADATA_ONLY":"FAIL_REVIEW_CHECKS",passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,checks:rows,qualification:{javascript_metadata_checks:true,python_tests:"NOT_RUN",external_runtime_acquired:false,external_runtime_bytes_verified:false,native_actions:0,ref_actions:0,dispatcher_integration:"NOT_YET_REVIEWED"}};
}
return reviewRuntime;
