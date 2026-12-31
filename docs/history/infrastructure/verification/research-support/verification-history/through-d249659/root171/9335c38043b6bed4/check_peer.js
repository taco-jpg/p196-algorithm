return function review(I,H) {
  const checks=[];
  const check=(id,ok,details={})=>{checks.push({id,pass:!!ok,...details});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const F=Object.fromEntries(I.files.map(f=>[f.path,f]));
  const helper=F["tools/audit_closed_provider_archives.py"].text;
  const tests=F["tools/test_audit_closed_provider_archives.py"].text;
  const original=F["tools/audit_root797_original254.py"].text;
  const git=F["tools/git_evidence_reuse.py"].text;
  for(const f of I.files){
    const p=H.pin(f.text);
    check("complete_input_identity:"+f.path,eq(p,f.pin)&&p.git_blob===f.blob,{bytes:p.bytes,git_blob:p.git_blob});
  }
  check("selected_helper_exact",F["tools/audit_closed_provider_archives.py"].blob==="166ee9b8063ae01d3261fd9a1ddc2152e1b961b7");
  check("selected_tests_exact",F["tools/test_audit_closed_provider_archives.py"].blob==="14a45013e73965ea9f189515ec0c4bc1cb8e1752");
  check("unchanged_codec_API",F["tools/audit_root797_original254.py"].blob==="06020ccdd2ea23b80764cddef79a52657d655265");
  check("unchanged_git_API",F["tools/git_evidence_reuse.py"].blob==="a7261b0b4974a95112102fb5adbccc08e9d168f8");
  const literal=helper.match(/^BINDINGS = ([\s\S]*?)\nMAX_MANIFEST_BYTES =/m);
  check("complete_binding_literal_present",!!literal);
  const B=literal?JSON.parse(literal[1]):{};
  check("21_exact_path_bindings",Object.keys(B).length===21&&eq(B,I.bindings));
  const failures=I.original_failure_paths;
  check("all21_observed_original_failures",Object.keys(B).every(p=>failures.some(f=>f.path===p&&f.status==="needs-schema-review")));
  const origName="research/checkpoints/four-base-two-exclusion-core-hosted254/CLOSED_ACCEPTED_OBJECT_MANIFEST.json";
  check("original254_name_separate",!Object.hasOwn(B,origName)&&original.includes('PREFIX = "research/checkpoints/four-base-two-exclusion-core-hosted254/"')&&original.includes('NAME = PREFIX + "CLOSED_ACCEPTED_OBJECT_MANIFEST.json"'));
  const safe=p=>typeof p==="string"&&p.startsWith("research/checkpoints/")&&!/[:\\\u0000-\u001f\u007f]/.test(p)&&p.split("/").every(x=>x&&x!=="."&&x!==".."&&x.toLowerCase()!==".git");
  const identity=p=>Number.isInteger(p?.bytes)&&p.bytes>0&&p.bytes<=64*1024*1024&&/^[0-9a-f]{64}$/.test(p.sha256)&&/^[0-9a-f]{40}$/.test(p.git_blob_sha1);
  const partOK=p=>identity(p)&&safe(p.path)&&/^[0-9a-f]{40}$/.test(p.commit)&&(p.mode??"100644")==="100644";
  const pin3=p=>({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1,mode:p.mode??"100644"});
  const key=p=>p.commit+":"+p.path;
  const parts=new Map(),sides=new Map(),objects=new Map();let objectOccurrences=0,partOccurrences=0,rawExpected=0,sideOccurrences=0,maxJoined=0,maxObject=0;
  const manifests=new Set();
  function *walk(v){if(v&&typeof v==="object"){if(!Array.isArray(v)&&["commit","path","git_blob_sha1","bytes","sha256"].every(k=>Object.hasOwn(v,k)))yield v;for(const x of Object.values(v))yield*walk(x);}}
  for(const [path,b] of Object.entries(B)){
    const f=F["reference/original_manifests/"+b.pin.git_blob+".json"];
    check("manifest_exact:"+path,!!f&&eq(f.pin,b.pin)&&b.pin.bytes<=1048576);
    if(!f)continue;
    manifests.add(b.pin.git_blob);
    const v=JSON.parse(f.text),mods=v.objects.map(x=>x.module),imports=v.accepted_imports;
    check("scope:"+path,v.schema==="p196-closed-accepted-object-carriers-v1"&&v.complete===true&&v.activation_enabled===false&&eq(v.unresolved,[])&&eq(v.target_order,b.targets)&&v.objects.length===b.provider_count&&/^[0-9a-f]{64}$/.test(v.physical_custody_sha256));
    const unique=new Set(mods);let graphOK=unique.size===mods.length&&mods.every(x=>typeof x==="string"&&/^[A-Za-z][A-Za-z0-9_.]*$/.test(x))&&eq(Object.keys(imports).sort(),mods.slice().sort());
    const active=new Set(),done=new Set();
    function visit(m){if(m==="Std"||m==="Lean")return;if(!unique.has(m)||active.has(m)){graphOK=false;return;}if(done.has(m))return;const ds=imports[m];if(!Array.isArray(ds)||new Set(ds).size!==ds.length||!ds.every(x=>typeof x==="string")){graphOK=false;return;}active.add(m);for(const d of ds)visit(d);active.delete(m);done.add(m);}
    for(const m of mods)visit(m);
    check("closed_graph:"+path,graphOK&&done.size===mods.length,{providers:mods.length,edges:Object.values(imports).reduce((n,a)=>n+a.length,0)});
    let pc=0,rc=0;const seen=new Set();
    for(const o of v.objects){
      objectOccurrences++;rc+=o.expected_object.bytes;rawExpected+=o.expected_object.bytes;maxObject=Math.max(maxObject,o.expected_object.bytes);
      check("object_identity:"+path+":"+o.module,identity(o.expected_object)&&(o.expected_object.module??o.module)===o.module&&o.expected_object.permissions===420&&["gzip","base64-gzip","base64"].includes(o.encoding));
      const old=objects.get(o.module);check("shared_original_object:"+path+":"+o.module,!old||eq(old,o.expected_object));objects.set(o.module,o.expected_object);
      const ps=o.parts;let offset=0,ok=Array.isArray(ps)&&ps.length>0;for(let i=0;i<ps.length;i++){const p=ps[i];ok=ok&&partOK(p)&&p.order===i+1&&(!Object.hasOwn(p,"offset")||p.offset===offset)&&!seen.has(key(p));seen.add(key(p));offset+=p.bytes;const oldp=parts.get(key(p));ok=ok&&(!oldp||eq(pin3(oldp),pin3(p)));parts.set(key(p),p);pc++;partOccurrences++;}
      maxJoined=Math.max(maxJoined,offset);
      check("ordered_exact_carriers:"+path+":"+o.module,ok&&offset<=128*1024*1024,{parts:ps.length,joined_bytes:offset});
      check("compressed_identity_if_present:"+path+":"+o.module,o.compressed_object==null||identity(o.compressed_object));
      for(const p of [...walk(o.admission),...walk(o.provenance)]){sideOccurrences++;const prior=sides.get(key(p));check("explicit_original_side_reference:"+path+":"+o.module+":"+key(p),partOK(p)&&(!prior||eq(pin3(prior),pin3(p))));sides.set(key(p),p);}
    }
    check("original_totals:"+path,pc===b.part_count&&rc===b.declared_raw_bytes,{part_count:pc,declared_raw_bytes:rc});
  }
  const meta=JSON.parse(F["reference/transport_metadata.json"].text);
  const partCommits=[...new Set([...parts.values()].map(p=>p.commit))].sort();
  const sideCommits=[...new Set([...sides.values()].map(p=>p.commit))].sort();
  check("metadata_totals_exact",eq(meta.totals,{case_count:21,objects:objectOccurrences,parts:partOccurrences,raw_expected:rawExpected}));
  check("unique_counts_exact",manifests.size===19&&objects.size===60&&parts.size===227&&sides.size===29&&partCommits.length===55&&sideOccurrences===354&&meta.unique_part_count===parts.size&&meta.unique_object_count===objects.size);
  check("all_original_part_rows",meta.parts.length===parts.size&&meta.parts.every(p=>parts.has(key(p))&&eq(pin3(p),pin3(parts.get(key(p))))));
  check("exact_part_commit_set",eq(meta.retained_commits.slice().sort(),partCommits));
  check("side_references_need_no_extra_commits",sideCommits.every(c=>partCommits.includes(c)),{side_commits:sideCommits.length});
  for(const [k,p] of sides)check("side_vs_part_collision:"+k,!parts.has(k)||eq(pin3(parts.get(k)),pin3(p)));
  const contains=(id,s,fragments)=>check(id,fragments.every(x=>s.includes(x)));
  contains("strict_raw_manifest_binding",helper,[
    'path.resolve() == path and not path.is_symlink()','stat.S_ISREG(info.st_mode) and not (info.st_mode & 0o111)',
    'info.st_size == pin["bytes"]','raw = stream.read(pin["bytes"] + 1)',
    'original.identity(raw) == expected','parse(raw) == value','object_pairs_hook=git.unique_object, parse_constant=bad'
  ]);
  contains("missing_and_changed_live_parts_fail",helper,[
    'if local.exists() or local.is_symlink():','local.resolve() == local and not local.is_symlink()',
    'info.st_size == row["bytes"]','original.identity(raw) == expected'
  ]);
  contains("historical_exact_tree_before_metadata_status",helper,[
    'mode, oid = git.lookup(root, row["commit"], path)','(mode, oid) == ("100644", row["git_blob_sha1"])',
    'size = int(git.git(root, "cat-file", "-s", oid).strip())','except subprocess.CalledProcessError:',
    'return None, "historical-tree-metadata-only"','size == row["bytes"]','raw = git.git(root, "cat-file", "blob", oid)'
  ]);
  contains("no_lazy_fetch_and_exact_git_lookup",git,[
    'GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL=""','["git", "--no-replace-objects", *args]',
    '"ls-tree", "-z", commit, "--", path','name.decode("utf-8") == path and kind == "blob"'
  ]);
  contains("existing_bounded_codec_API",original,[
    'base64.b64decode(raw,validate=True)','gzip.GzipFile(fileobj=io.BytesIO(raw))',
    'stream.read(row["expected_object"]["bytes"]+1)','identity(raw)=={k:row["expected_object"][k] for k in identity(raw)}'
  ]);
  contains("decode_only_complete_available_bytes",helper,[
    'if all(data is not None for data in payload):','original.decode_object(row, b"".join(payload))'
  ]);
  contains("narrow_dispatch_and_fail_closed",helper,[
    'if name == original.NAME:\n        return None','require(name in BINDINGS, "Unreviewed historical closed-provider path")',
    'result["status"] = "inspected-archive-metadata"','result["error"] = str(error)'
  ]);
  contains("no_acceptance_upgrade",helper,[
    '"original_activation_enabled": False','"target_import_closure_reproved": False',
    '"compiler_acceptance_claimed": False, "proofs_rerun": False',
    '"all_payload_bytes_rehashed": decoded == len(objects)','"decoded_objects_rehashed": decoded',
    '"carrier_status_counts": dict(statuses)','"receipt_status_counts": dict(side_statuses)'
  ]);
  check("no_new_network_execution_imports",!/^import (?:urllib|http|requests|socket|os)\b/m.test(helper)&&!/\b(?:Popen|subprocess\.run|subprocess\.check_output|eval|exec)\s*\(/.test(helper));
  const testNames=[...tests.matchAll(/^    def (test_[A-Za-z0-9_]+)\(self\):/gm)].map(x=>x[1]);
  check("18_mandatory_synthetic_cases",testNames.length===18&&new Set(testNames).size===18,{test_names:testNames});
  contains("synthetic_non_proof_bytes",tests,['self.data = b"synthetic non-Lean fixture\\n" * 30','for encoding in ("gzip", "base64-gzip", "base64"):']);
  contains("actual21_required_not_skipped",tests,[
    'parser.add_argument("--repository", required=True, type=Path)','for name, binding in audit.BINDINGS.items():',
    'raw = audit.read_fixed(root, name, binding["pin"])','row = audit.inspect(name, audit.parse(raw), [], root=root)',
    'failed = [row for row in actual if row["status"] != "inspected-archive-metadata"]',
    'return 0 if result.wasSuccessful() and not failed else 1'
  ]);
  check("no_test_skip_or_success_fallback",!/\b(?:skipTest|unittest\.skip|expectedFailure)\b/.test(tests));
  contains("explicit_metadata_only_test",tests,[
    'test_exact_tree_without_payload_is_explicitly_metadata_only','self.assertEqual(r["decoded_objects_rehashed"], 0)',
    'self.assertFalse(r["all_payload_bytes_rehashed"])','test_missing_part_without_retained_tree_is_rejected',
    'test_available_historical_payload_is_rehashed'
  ]);
  const observed={cases:21,unique_manifests:manifests.size,object_occurrences:objectOccurrences,part_occurrences:partOccurrences,declared_raw_bytes:rawExpected,unique_objects:objects.size,unique_parts:parts.size,unique_sides:sides.size,side_occurrences:sideOccurrences,required_commits:partCommits.length,max_joined_bytes:maxJoined,max_object_bytes:maxObject};
  return {schema:"p196-env-closed21-distinct-actual-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_REVIEW_PYTHON_PENDING":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,observed,checks,python:"NOT_RUN",payload_acquisition:0,provider_execution:0,native_execution:0,ref_actions:0};
};