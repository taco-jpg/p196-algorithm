"use strict";
// Independent, pure DATA review of the exact inactive Twelve/Fourteen48 packet.
// No filesystem, network, process, Python/AST, project helper, Lean or model calls.
function verifyTwelveFourteenControls(input, H, buildGitTree) {
  const records=[], ids=new Set(), cache=new Map();
  const check=(id,ok)=>{if(ids.has(id))throw Error("Duplicate check identifier: "+id);ids.add(id);records.push({check:id,passed:!!ok});};
  const canon=v=>Array.isArray(v)?"["+v.map(canon).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}":JSON.stringify(v);
  const eq=(a,b)=>canon(a)===canon(b);
  const files=input.files, rows=input.rows, git=input.git;
  const text=p=>{if(typeof files[p]!=="string")throw Error("Missing complete reviewed body: "+p);return files[p];};
  const json=p=>JSON.parse(text(p));
  const pin=s=>{if(!cache.has(s))cache.set(s,H.fingerprint(s));return cache.get(s);};
  const identity=p=>pin(text(p));
  const hash=p=>identity(p).sha256;
  const rowMap=new Map(rows.map(r=>[r.path,r]));
  const raw=git.candidateRaw, actual=git.actualPacket;
  const scope={accepted_inputs:48,new_modules:2,new_endpoints:2,native_stages:6};
  const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
  const requiredStatus="PASS_EIGHT17_TWELVE_FOURTEEN48_SOURCE_CONTROL_REVIEW_INACTIVE";
  const claim={taskId:"p196-r64-eight17-twelve-fourteen-native-48-2-2",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798300879389,status:"active",resultEventId:null,updatedAt:1798299979389};
  check("hash.sha256.known",pin("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  check("hash.git.empty",pin("").git_blob_sha1==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
  check("candidate.actual.raw",raw.sha==="2a352fa623b2a57c1755582ffb25c906f4586c77"&&raw.tree.sha==="0287c4c60bd770a4e577089bd667a877f6372455"&&eq(raw.parents.map(r=>r.sha),["d7d5eedaa42e183407a4db1be943cc044454e8b7"]));
  check("candidate.complete.tree",actual.sha==="1d476775d19666614a2803f6013f0d48dae1a655"&&actual.truncated===false&&actual.tree.length===2411&&actual.tree.filter(r=>r.type==="blob").length===1969);
  check("candidate.row.count.unique.total",rows.length===1969&&rowMap.size===1969&&rows.reduce((n,r)=>n+r.bytes,0)===133941402);
  const actualRows=new Map(actual.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  for(const r of rows){
    const a=actualRows.get(r.path);
    check("actual.row."+r.path,!!a&&a.mode===r.mode&&a.size===r.bytes&&a.sha===r.git_blob_sha1&&r.mode==="100644");
    check("safe.path."+r.path,!!r.path&&!r.path.startsWith("/")&&!r.path.includes("\\")&&!r.path.includes("\0")&&!r.path.split("/").some(x=>["","..","."].includes(x))&&!r.path.split("/").some(x=>x.toUpperCase()==="TRANSFER_PRIVATE.JSON"));
  }
  const tree=buildGitTree(rows,H);
  check("candidate.reconstructed.root",tree.sha===actual.sha);
  for(const t of tree.trees){const a=t.path?actual.tree.find(x=>x.type==="tree"&&x.path===t.path):actual;check("candidate.subtree."+t.path,!!a&&a.sha===t.sha);}
  for(const [level,excluded]of [["root","research"],["research","checkpoints"],["checkpoints","f86-eight17-twelve-fourteen-native-20261225"]]){
    const a=git["ancestor:current:"+level],b=git["ancestor:parent:"+level],prune=x=>x.tree.filter(r=>r.path!==excluded).map(({path,mode,type,sha})=>({path,mode,type,sha}));
    check("outside.unchanged."+level,eq(prune(a),prune(b)));
    if(level==="root")check("root.attachment",a.sha===raw.tree.sha&&b.sha===git.admissionRaw.tree.sha);
    if(level==="checkpoints"){const e=a.tree.filter(x=>x.path===excluded);check("sole.new.packet",e.length===1&&e[0].type==="tree"&&e[0].sha===actual.sha&&!b.tree.some(x=>x.path===excluded));}
  }
  const original=json("BASELINE_CURRENT_GIT_ROWS.json"),oldRows=original.rows,oldMap=new Map(oldRows.map(r=>[r.path,r])),oldActual=new Map(git.baselinePacket.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  const prior="prior/accepted46_qfour_qonetwo/", oldPins=json(prior+"gate_pins.json"),oldReview=json(prior+"INDEPENDENT_CONTROL_REVIEW.json");
  const pins=json("gate_pins.json"),req=json("CONTROL_REVIEW_REQUIREMENTS.json"),pending=json("INDEPENDENT_CONTROL_REVIEW.json"),pres=json("BASELINE48_PRESERVATION.json");
  check("baseline.raw.genuine.review.parent",git.baselineRaw.sha==="beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"&&eq(git.baselineRaw.parents.map(x=>x.sha),["2668a7b9c6dc92b491b19c75b635c896722d2341"]));
  check("baseline.actual.raw.copy",eq(git.baselineRaw,json("BASELINE_CURRENT_RAW_COMMIT.json")));
  check("baseline.actual.tree.copy",eq(git.baselinePacket,json("BASELINE_CURRENT_GIT_TREE.json"))&&git.baselinePacket.sha==="410031f40a2641d55a3e081165bce356b1b6f53d"&&git.baselinePacket.truncated===false);
  check("baseline.exact1774",oldRows.length===1774&&oldMap.size===1774&&oldActual.size===1774&&buildGitTree(oldRows,H).sha===git.baselinePacket.sha);
  check("baseline.genuine.review.raw",git.baselineReviewRaw.sha==="2668a7b9c6dc92b491b19c75b635c896722d2341"&&eq(git.baselineReviewRaw.parents.map(x=>x.sha),["dbfe3dfe16c3417b6ad825ce15bb09d2191fbfae"]));
  const reviewEntry=git.reviewDirectory.find(x=>x.name==="INDEPENDENT_CONTROL_REVIEW.json"),activeReviewEntry=git.baselineDirectory.find(x=>x.name==="INDEPENDENT_CONTROL_REVIEW.json");
  check("baseline.review.actual.body.attachment",reviewEntry.sha===identity(prior+"INDEPENDENT_CONTROL_REVIEW.json").git_blob_sha1&&reviewEntry.size===identity(prior+"INDEPENDENT_CONTROL_REVIEW.json").bytes&&reviewEntry.sha===activeReviewEntry.sha);
  check("baseline.review.status.exact",oldReview.schema===1&&oldReview.status==="PASS_EIGHT17_QFOUR_QONETWO_RETRY1_46_SOURCE_CONTROL_REVIEW_INACTIVE"&&hash(prior+"INDEPENDENT_CONTROL_REVIEW.json")==="58713a9dcd035f6853feb42758773339941fd15023a5f7b2ec48bbe97784d3e6");
  check("baseline.review.approval.complete",eq(oldReview.approved_scope,oldPins.new_scope)&&eq(oldReview.approved_limits,limits)&&eq(oldReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldPins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  const preserved=new Map(pres.rows.map(r=>[r.path,r]));
  check("baseline.preservation.coverage",pres.rows.length===1774&&preserved.size===1774&&pres.baseline===git.baselineRaw.sha);
  let oldAliases=0;
  for(const r of oldRows){
    const a=oldActual.get(r.path),p=preserved.get(r.path),now=p&&rowMap.get(p.preserved_path);
    check("baseline.actual.identity."+r.path,!!a&&a.mode===r.mode&&a.size===r.bytes&&a.sha===r.git_blob_sha1);
    check("baseline.preserved."+r.path,!!p&&!!now&&["mode","bytes","sha256","git_blob_sha1"].every(k=>p[k]===r[k])&&now.mode===r.mode&&now.bytes===r.bytes&&now.git_blob_sha1===r.git_blob_sha1);
    check("baseline.authority.pin."+r.path,r.path==="gate_pins.json"?r.sha256===hash(prior+"gate_pins.json"):oldPins.files[r.path]===r.sha256);
    if(p.preserved_path!==r.path){oldAliases++;check("baseline.alias.body."+r.path,identity(p.preserved_path).git_blob_sha1===r.git_blob_sha1&&hash(p.preserved_path)===r.sha256);}
  }
  check("baseline.exact21.aliases",oldAliases===21);
  const completePaths=Object.keys(files).sort(),bodyInputs=json("AUTHOR48_DATA_BODY_INPUTS.json").paths;
  check("complete.current220.recipe",completePaths.length===220&&eq(completePaths,bodyInputs)&&new Set(bodyInputs).size===220);
  const boundRows=[];
  for(const r of rows){
    let expected;
    if(Object.hasOwn(files,r.path)){expected=pin(files[r.path]);check("whole.body."+r.path,expected.bytes===r.bytes&&expected.git_blob_sha1===r.git_blob_sha1&&expected.mode===r.mode);}
    else{expected=oldMap.get(r.path);check("authenticated.unchanged.reuse."+r.path,!!expected&&expected.git_blob_sha1===r.git_blob_sha1&&expected.bytes===r.bytes&&expected.mode===r.mode);}
    boundRows.push({...r,sha256:expected.sha256});
    if(r.path!=="gate_pins.json")check("current.pin."+r.path,pins.files[r.path]===expected.sha256);
  }
  const boundMap=new Map(boundRows.map(r=>[r.path,r]));
  const changed=rows.filter(r=>!oldMap.has(r.path)||oldMap.get(r.path).git_blob_sha1!==r.git_blob_sha1||oldMap.get(r.path).mode!==r.mode);
  check("whole.current.delta.coverage",changed.length===216&&changed.every(r=>Object.hasOwn(files,r.path))&&changed.filter(r=>!oldMap.has(r.path)).length===195);
  check("exact.pins1968",Object.keys(pins.files).length===1968&&eq(Object.keys(pins.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
  const exclusions=["gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"];
  for(const p of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const m=json(p),expected=boundRows.filter(r=>!exclusions.includes(r.path)).sort((a,b)=>a.path.localeCompare(b.path)).map(({path,mode,bytes,sha256,git_blob_sha1})=>({path,mode,bytes,sha256,git_blob_sha1}));check("complete.self.excluding.map."+p,m.file_count===1969&&m.bound_row_count===1965&&eq(m.exclusions,exclusions)&&eq(m.files,expected));}
  check("current.disabled.exact",pins.schema==="p196-r64-eight17-twelve-fourteen-native-v1"&&pins.enabled===false&&eq(pins.new_scope,scope)&&eq(pins.limits,limits)&&pins.activation_blockers.length===2);
  check("current.pending.honest",pending.status==="PENDING_INDEPENDENT_CONTROL_REVIEW"&&pending.current_control_approval===null&&req.current_review_pending===true&&req.current_source_native_acceptance===null);
  check("current.review.descriptor.exact",eq(pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:hash("INDEPENDENT_CONTROL_REVIEW.json")}));
  check("current.requirements.status.scope",req.schema===1&&req.required_status===requiredStatus&&eq(req.scope,scope)&&eq(req.limits,limits)&&eq(req.required_review_fields.approved_scope,scope)&&eq(req.required_review_fields.approved_limits,limits));
  check("current.approval.map.count",req.expected_current_files===1969&&req.expected_gate_pins_rows===1968&&req.expected_immutable_approval_rows===1967&&Object.keys(pins.files).filter(p=>p!=="INDEPENDENT_CONTROL_REVIEW.json").length===1967&&eq(req.control_review_descriptor_exact_fields,["file","sha256"]));
  const code=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"];
  check("current.four.code.hashes",eq(req.required_review_fields.approved_code_sha256,Object.fromEntries(code.map(p=>[p,hash(p)]))));
  check("current.workflow.handoff.hashes",req.required_review_fields.approved_workflow_sha256===hash("WORKFLOW.yml")&&req.required_review_fields.approved_input_handoff_sha256===hash("ACCEPTED48_HANDOFF.json"));
  check("current.genuine.historical.claim",eq(json("ACTUAL_NATIVE_CLAIM.json").task,claim)&&pins.native_task_fence===1&&claim.expiresAt-claim.updatedAt===900000);

  const controller=text("run_gate.py"),workflow=text("WORKFLOW.yml"),oldController=text(prior+"run_gate.py"),oldWorkflow=text(prior+"WORKFLOW.yml");
  for(const [file,before,after,count]of [["CONTROLLER_DELTA.json",oldController,controller,15],["WORKFLOW_DELTA.json",oldWorkflow,workflow,11]]){
    const d=json(file);let forward=before,reverse=after;
    check("delta.count."+file,d.groups.length===count);
    for(let i=0;i<d.groups.length;i++){const g=d.groups[i];check("delta.forward.occurrences."+file+"."+i,typeof g.before==="string"&&g.before.length>0&&typeof g.after==="string"&&g.after.length>0&&forward.split(g.before).length-1===g.occurrences);forward=forward.split(g.before).join(g.after);}
    for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];check("delta.inverse.occurrences."+file+"."+i,reverse.split(g.after).length-1===g.occurrences);reverse=reverse.split(g.after).join(g.before);}
    check("delta.complete.forward."+file,forward===after);
    check("delta.complete.inverse."+file,reverse===before);
    check("delta.byte.identities."+file,["bytes","sha256","git_blob_sha1"].every(k=>d.before[k]===pin(before)[k]&&d.after[k]===pin(after)[k]));
  }
  const config=json("CONFIG_DELTA.json"),restored={...pins};
  for(const g of config.groups){check("config.after."+g.key,Object.hasOwn(restored,g.key)===g.after_present&&eq(restored[g.key],g.after));if(g.before_present)restored[g.key]=g.before;else delete restored[g.key];}
  delete restored.files;const oldConfig={...oldPins};delete oldConfig.files;
  check("config.whole.nonfile.inverse",config.groups.length===15&&eq(restored,oldConfig));
  const manifest=json("accepted_imports.json"),oldManifest=json(prior+"accepted_imports.json"),mDelta=json("ACCEPTED48_MANIFEST_DELTA.json"),mRestore={...manifest};
  for(const g of mDelta.groups){check("manifest.after."+g.key,eq(mRestore[g.key],g.after));if(g.before_present)mRestore[g.key]=g.before;else delete mRestore[g.key];}
  check("manifest.four.exact.inverse",mDelta.groups.length===4&&eq(mRestore,oldManifest));
  check("manifest.original46.records",oldManifest.imports.length===46&&manifest.imports.length===48&&eq(manifest.imports.slice(0,46),oldManifest.imports));
  check("manifest.accepted.only",manifest.schema==="p196-r71-global-accepted-provider-manifest-v1"&&manifest.enabled===true&&eq(manifest.pending_roots,[])&&eq(manifest.pending_producers,[])&&eq(manifest.context_conflicts,[]));
  check("manifest.operative.closure.pin",eq(pins.closure,{file:"accepted_imports.json",sha256:hash("accepted_imports.json"),expected_import_count:48}));
  for(const p of code.slice(1))check("helper.genuine.baseline.unchanged."+p,hash(p)===oldPins.files[p]&&hash(p)===oldReview.approved_code_sha256[p]);
  check("controller.original.engine.genuine",hash(prior+"run_gate.py")===oldReview.approved_code_sha256["run_gate.py"]);
  check("workflow.original.genuine",hash(prior+"WORKFLOW.yml")===oldReview.approved_workflow_sha256);
  check("runtime.descriptor.unchanged",eq(pins.runtime,oldPins.runtime)&&pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.inventory_entry_count===5145);
  check("runtime.whole.manifest",hash("runtime_manifest.json")==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&pins.runtime.inventory.sha256===hash("runtime_manifest.json"));
  const runtime=json("runtime_manifest.json"),rt=runtime.files,rtNames=new Set(rt.map(x=>x.path));
  check("runtime.complete.counts",rt.length===5145&&rtNames.size===5145&&rt.filter(x=>x.type==="file").length===4672&&rt.filter(x=>x.type==="directory").length===461&&rt.filter(x=>x.type==="symlink").length===12);
  check("runtime.historical.absent.modes",rt.filter(x=>x.type==="symlink").every(x=>!Object.hasOwn(x,"mode")&&typeof x.source_target==="string"&&typeof x.target==="string"));
  check("runtime.no.source.provenance.relocation",rt.every(x=>typeof x.source==="string"&&x.source.startsWith("/"))&&runtime.host_libraries_policy==="preserved for provenance; no host-library substitution");
  const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"]) == 2'));
  check("native.exact3921",native(controller)===native(oldController)&&pin(native(controller)).bytes===3921&&pin(native(controller)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  const post=s=>s.slice(s.indexOf("    def postcheck(partial=None):"),s.indexOf("    save()\n    try:",s.indexOf("    def postcheck(partial=None):")));
  check("postcheck.entire.unchanged",post(controller)===post(oldController));
  const guards=[
    'if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"',
    'if result["mode_failures"]:\n            result["status"] = "failed"',
    'if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"',
    'need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")',
    'stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444',
    'need(set(snapshot) == set(plan), "Extra or missing original object")',
    'and len(intake["modules"]) == 48',
    'need(not obj.exists() and not obj.is_symlink(), "Refusing an existing new target object")',
    'stage(target, "official_replay", [str(checker), name])',
    'need(digest(obj) == same_hash, "Same-object imported audit identity changed")',
    'objects[new_object] = digest(path)',
    'raise RuntimeError("Actual stage failure: " + label)',
    'and record["native_processes_started"] == 6 and record["native_launch_attempts"] == 6',
    'and len(objects) == 2 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 2',
    'source_review_field(source_review,fields["source_type"]) == source_type',
    'source_review_field(source_review,fields["literal_audit_type"]) == audit_type',
    'review.get("approved_immutable_input_sha256") == immutable',
    'and claim["fence"] == 1',
    'and pins["native_task_fence"] == 1'
  ];
  guards.forEach((s,i)=>check("controller.critical.guard."+i,controller.includes(s)));
  check("controller.only.native.launch.site",(controller.match(/subprocess\.Popen\(/g)||[]).length===1&&native(controller).includes("subprocess.Popen(")&&controller.includes('preexec_fn=limits')&&controller.includes('proc.wait(timeout=WALL_SECONDS)'));
  check("controller.data.only.old.validator",controller.includes("old_handoff, old_manifest, old_modules, old_graph = validate_accepted46_authority(")&&controller.includes("original.validate_original_authority(prior, prior_pins, helper, restore)")&&!controller.includes("original.main(")&&!controller.includes("original.preflight("));
  check("controller.no.stale.current.fence",!controller.includes('claim["fence"] == 3')&&!controller.includes('pins["native_task_fence"] == 3'));
  const oldAuthority=oldController.slice(oldController.indexOf("def validate_original_authority("),oldController.indexOf("def source_review_field("));
  const normalized=oldAuthority.replace("def validate_original_authority(","def validate_accepted46_authority(").replaceAll('packet / "accepted_imports.json"','packet / "prior/accepted46_qfour_qonetwo/accepted_imports.json"').replaceAll('packet / "EXACT_SOURCE_CLOSURE.json"','packet / "prior/accepted46_qfour_qonetwo/EXACT_SOURCE_CLOSURE.json"').replace(/\bEXACT_TARGETS\b/g,"ACCEPTED46_TARGETS");
  check("old46.metadata.validator.exact.path.adaptation",controller.slice(controller.indexOf("def validate_accepted46_authority("),controller.indexOf("def validate_original_authority("))===normalized);
  const helper=text("runtime_helpers.py"),restore=text("restore_imports.py"),hydrate=text("consumer_runtime_hydrate.py");
  check("helper.resource.limits",helper.includes("MEMORY_BYTES, WALL_SECONDS, STACK_BYTES = 8 * 1024**3, 1200, 64 * 1024**2")&&helper.includes("os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})")&&helper.includes("resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)"));
  check("helper.full.link.object.frozen.checks",helper.includes("allowed = set(plan) | set(objects)")&&helper.includes('failures.append("unexpected-entry:" + name)')&&helper.includes("for name, expected in files.items():")&&helper.includes("link_count != len(plan)"));
  check("helper.complete.runtime.closed",helper.includes("allowed = set(expected) | set(parents)")&&helper.includes("actual == expected")&&helper.includes("actual_parents == parents and len(paths) == 5151")&&helper.includes('"symlink": {"path", "source", "source_target", "target", "type"}'));
  check("helper.strict.axioms",helper.includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}')&&helper.includes("if set(axioms) - ALLOWED_AXIOMS:")&&helper.includes('len(reports) != len(target["endpoints"])'));
  check("restorer.closed.mode.inventory",restore.includes('need(found == snapshot, "immutable import snapshot changed")')&&restore.includes('key in snapshot and file.stat().st_mode & 0o222 == 0')&&restore.includes('not (p / name).is_symlink()')&&restore.includes("p.chmod(0o444)"));
  check("hydrator.exact.original.resources",hydrate.includes("ARTIFACT_ID = 17786433755")&&hydrate.includes("ARTIFACT_SHA = '5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8'")&&hydrate.includes("require(seen == set(rows), 'Runtime bundle incomplete')")&&hydrate.includes("require(not args.destination.exists()"));
  check("workflow.current.first.route",workflow.includes("branches: [research/f86-eight17-twelve-fourteen-native-20261225]")&&workflow.includes("github.run_attempt == 1")&&workflow.includes("refs/heads/research/f86-eight17-twelve-fourteen-native-20261225")&&pins.proposed_branch==="research/f86-eight17-twelve-fourteen-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eight17-twelve-fourteen-native-20261225.yml");
  check("workflow.permissions.readonly",workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&!workflow.includes("contents: write")&&!workflow.includes("workflow_dispatch")&&workflow.includes("persist-credentials: false"));
  check("workflow.outer150.unchanged",workflow.includes("timeout-minutes: 150")&&oldWorkflow.includes("timeout-minutes: 150")&&workflow.includes("cancel-in-progress: false"));
  check("workflow.bootstrap.schema",workflow.includes("pins.get('schema')!='p196-r64-eight17-twelve-fourteen-native-v1'")&&workflow.includes("live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()"));
  check("workflow.check.before.runtime",workflow.indexOf('" --check')>0&&workflow.indexOf('" --check')<workflow.indexOf("- name: Restore the exact previously exported runtime"));
  check("workflow.preserve.always.and.seal.first",workflow.includes("- name: Preserve every actual input and diagnostic\n        if: always()")&&workflow.indexOf("with zipfile.ZipFile(out,'w'")<workflow.indexOf("# Read-only byte projection after"));
  check("workflow.selected.objects.only",workflow.includes("if path.suffix=='.olean' and name not in allowed_objects:")&&workflow.includes("'not_the_new_object'")&&workflow.includes("'old_import_roots_exported':False")&&workflow.includes("'runtime_binary_archive_exported':False"));
  check("workflow.projection.bounds.qualified",workflow.includes("total>16*1024*1024")&&workflow.includes("meta['bytes']<=16*1024*1024")&&workflow.includes("'projected_partial_objects_are_not_accepted':True")&&workflow.includes("'kind':'projection_error'")&&workflow.includes("'original_provider_acquisition_requests':0"));

  const acceptance=json("admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json"),aBinding=json("ROOT_INPUT_ADMISSION_BINDING.json"),reused=json("QFOUR_QONETWO_REUSE_RECORDS.json");
  check("admission.raw.direct.parent",git.admissionRaw.sha==="d7d5eedaa42e183407a4db1be943cc044454e8b7"&&eq(git.admissionRaw.parents.map(x=>x.sha),["54cbfc42b6bf03cc7edccc9c7d8e14a1856db431"])&&git.custodyRaw.sha==="54cbfc42b6bf03cc7edccc9c7d8e14a1856db431"&&eq(git.custodyRaw.parents.map(x=>x.sha),["beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"]));
  const ae=git.admissionDirectory.find(x=>x.name==="ROOT_NATIVE_ACCEPTANCE.json");
  check("admission.actual.complete.body",ae.sha===identity("admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json").git_blob_sha1&&ae.size===36290&&hash("admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json")==="9ea7236d27549287f5873e2d74edbf87b597c5370341135314fc2815a0eb3d16");
  check("admission.genuine.exact.scope",acceptance.schema===1&&acceptance.status==="ACCEPTED_ORIGINAL_QFOUR_QONETWO_FULL_ENDPOINTS"&&acceptance.owner===64&&acceptance.accepted_inputs_unchanged===46&&eq(acceptance.native_scope,oldPins.new_scope)&&acceptance.genuine_native_controls===git.baselineReviewRaw.sha&&acceptance.independent_review.checks===7572&&acceptance.independent_review.failed===0);
  check("admission.original.endpoints.closed",acceptance.original.run===51960905267&&acceptance.original.job===160653707097&&acceptance.original.attempt===1&&acceptance.original.head===git.baselineRaw.sha&&acceptance.original.artifact.id===17916748435&&acceptance.original.artifact.requests===1&&acceptance.original.artifact.completed_transfers===1&&eq(acceptance.original.original_joblog,{requests:1,received:false,failure_commit:"22e4683c7a114fb3c4108a151705e5230565e31f",retry:0}));
  check("admission.no.new.proof.credit",acceptance.old_source_compilations===0&&acceptance.old_replays===0&&acceptance.reruns===0&&acceptance.canonical_key_updates===0&&acceptance.canonical_activation===false&&acceptance.P196_status==="UNDECIDED");
  check("admission.custody.actual.tree",git.custodyPacket.sha===acceptance.custody.subtree&&git.custodyPacket.truncated===false&&git.custodyPacket.tree.filter(x=>x.type==="blob").length===56&&eq(git.custodyPacket,json("ADMISSION_CUSTODY_GIT_TREE.json"))&&git.custodyRaw.tree.sha===acceptance.custody.tree);
  const custodyRows=new Map(git.custodyPacket.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  const accepted=manifest.imports.slice(46),run=json("admitted_qfour_qonetwo/run.json"),intake=json("admitted_qfour_qonetwo/intake.json"),exported=json("admitted_qfour_qonetwo/export-manifest.json");
  check("admission.append.exact.two",eq(accepted,reused.records)&&accepted.length===2&&eq(manifest.accepted_roots,[accepted[1].module])&&eq(aBinding.original_object_provider_records.map(r=>r.module),accepted.map(r=>r.module)));
  check("admission.sealed.original.receipt",hash("admitted_qfour_qonetwo/run.json")==="545090f2b28fd17d9a20ae1133b9a490bc7b093b22911e2968673496493ecd4a"&&run.status==="passed"&&run.source_commit===git.baselineRaw.sha&&run.pins_sha256===hash(prior+"gate_pins.json")&&eq(run.scope,oldPins.new_scope)&&run.native_processes_started===6&&run.native_launch_attempts===6&&run.targets.length===2&&run.stages.length===6);
  check("admission.old.intake.exact",hash("admitted_qfour_qonetwo/intake.json")===run.intake_sha256&&intake.status==="passed"&&intake.native_commands_run===0&&intake.modules.length===46&&intake.manifest_sha256===hash(prior+"accepted_imports.json")&&eq(intake.object_snapshot,run.accepted_import_snapshot)&&eq(run.runtime,pins.runtime));
  const intakeMap=new Map(intake.modules.map(r=>[r.module,r]));
  for(const r of oldManifest.imports){const x=intakeMap.get(r.module);check("admission.original46.row."+r.module,!!x&&eq(x.source_provider,r.source)&&eq(x.object_provider,r.object)&&eq(x.original_acceptance,r.original_acceptance)&&eq(x.imports,r.imports)&&x.source_sha256===r.source.sha256&&x.object_sha256===r.object.sha256&&x.source_bytes===r.source.bytes&&x.object_bytes===r.object.bytes);}
  check("admission.export.qualification",hash("admitted_qfour_qonetwo/export-manifest.json")==="eaccc594b6ed8c81e235902b1892bc499762a134eca80f56222d7ccde174c50d"&&exported.job_status==="success"&&exported.old_import_roots_exported===false&&exported.provider_cache_exported===false&&exported.runtime_binary_archive_exported===false);
  const newObjects={};
  for(let i=0;i<2;i++){
    const r=accepted[i],a=acceptance.new_modules[i],auth=r.original_acceptance,short=r.module.split(".").at(-1),pre="admitted_qfour_qonetwo/"+short;
    const source=text(pre+".lean.txt"),audit=text(pre+".FullTypeAudit.lean.txt");
    check("admission.target.binding."+i,r.module===a.module&&r.source.sha256===a.source_sha256&&auth.audit.sha256===a.audit_sha256&&r.object.sha256===a.object.sha256&&r.object.bytes===a.object.bytes&&r.object.git_blob===a.object.git_blob_sha1&&eq(auth.original_target,run.targets[i])&&eq(auth.original_native_stages,run.stages.slice(3*i,3*i+3)));
    for(const role of ["source","object","audit"]){const spec=role==="audit"?auth.audit:r[role],p=spec.path.slice(acceptance.custody.root.length+1),actualProvider=custodyRows.get(p);check("admission.actual.provider."+i+"."+role,spec.kind==="repository_file"&&spec.repository==="taco-jpg/p196-algorithm"&&spec.commit===git.custodyRaw.sha&&spec.path.startsWith(acceptance.custody.root+"/")&&spec.original_mode===420&&!!actualProvider&&actualProvider.mode==="100644"&&actualProvider.sha===spec.git_blob&&actualProvider.size===spec.bytes);const ep=p.replace(/^selected_originals\//,"");check("admission.original.export.provider."+i+"."+role,eq(exported.members[ep],{bytes:spec.bytes,sha256:spec.sha256}));}
    check("admission.whole.source.audit."+i,pin(source).sha256===r.source.sha256&&pin(source).git_blob_sha1===r.source.git_blob&&pin(audit).sha256===auth.audit.sha256&&pin(audit).git_blob_sha1===auth.audit.git_blob&&a.complete_literal_audit===audit&&source.includes(auth.full_declaration+" := by")&&audit.includes(auth.literal_full_type));
    check("admission.historical.nulls.modes."+i,auth.original_source_mode===420&&auth.original_object_mode===420&&auth.trace_provider===null&&auth.original_provider_replay_key===null&&auth.original_trace_sha256===null&&auth.original_canonical_replay_key===null&&auth.original_compiler_binary_sha256===null&&auth.original_full_std_inventory===null&&auth.original_unknown_runtime_fields_preserved===true);
    check("admission.binary.review.qualified."+i,a.object.full_saved_binary_read===true&&a.object.mode==="100644"&&auth.current_reuse_only===true&&auth.new_ledger_membership===false);
    newObjects[r.module.replaceAll(".","/")+".olean"]=r.object.sha256;
    const stages=run.stages.slice(3*i,3*i+3);
    check("admission.original.stage.order."+i,eq(stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
    for(let j=0;j<3;j++){const s=stages[j],p=s.postcheck,log=text("admitted_qfour_qonetwo/"+s.log);
      check("admission.stage.original."+i+"."+j,s.module===r.module&&s.status==="passed"&&s.returncode===0&&pin(log).sha256===s.log_sha256&&eq(Object.fromEntries(["stage","command","cwd","returncode","seconds","log","log_sha256","postcheck"].map(k=>[k,s[k]])),a.stages[j]));
      check("admission.stage.full.boundary."+i+"."+j,p.status==="passed"&&p.accepted_import_count===46&&p.actual_link_count===46&&eq(p.restored_objects,{status:"passed",count:46})&&eq(p.failures,[])&&eq(p.mode_failures,[])&&eq(p.new_object_hashes,newObjects));
      check("admission.stage.runtime."+i+"."+j,p.runtime.status==="passed"&&p.runtime.actual_entries===5151&&p.runtime.manifest_sha256===pins.runtime.inventory.sha256&&p.runtime.actual_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&p.runtime.actual_records_sha256===p.runtime.expected_records_sha256&&["missing","extra","changed"].every(k=>p.runtime[k].length===0));
      check("admission.stage.log."+i+"."+j,j===1?log==="":log.includes("'"+a.endpoint+"' depends on axioms:")&&/\[propext,\s*Classical\.choice,\s*Quot\.sound\]/.test(log)&&!log.includes("sorryAx"));
    }
  }
  const sourceTrees=json("SOURCE_PACKET_GIT_TREES.json"),eps=json("ENDPOINTS.json").endpoints,resolution=json("CURRENT48_DEPENDENCY_RESOLUTION.json"),sourceInput=json("current_sources/Twelve/INPUT_BINDINGS.json"),fourteenInput=json("current_sources/Fourteen/INPUT_BINDINGS.json");
  check("historical.source.inputs.preserved",eq(sourceInput.inputs,oldManifest.imports)&&eq(fourteenInput.inputs,oldManifest.imports)&&eq(sourceInput.providers,oldManifest.providers)&&eq(fourteenInput.providers,oldManifest.providers));
  check("historical.pending.statuses.preserved",sourceInput.pending_dependencies.length===2&&fourteenInput.pending_dependencies.length===3&&eq(fourteenInput.pending_dependencies.slice(0,2),sourceInput.pending_dependencies)&&fourteenInput.pending_dependencies.every(x=>x.native_acceptance===null&&x.object===null&&x.trace===null&&x.canonical_replay_key===null)&&eq(resolution.twelve_historical_pending_dependencies,sourceInput.pending_dependencies)&&eq(resolution.fourteen_historical_pending_dependencies,fourteenInput.pending_dependencies));
  check("current.admission.resolution.separate",resolution.historical_source_metadata_mutated===false&&resolution.accepted_input_count===48&&resolution.new_modules===2&&resolution.native_stages===6&&resolution.accepted_resolution.every((x,i)=>eq(x.current_record,accepted[i])&&eq(x.historical_descriptor,sourceInput.pending_dependencies[i])&&x.admission.sha256===hash("admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json")));
  check("selected.Twelve.still.uncompiled",resolution.selected_new_dependency.native_acceptance===null&&resolution.selected_new_dependency.object===null&&eq(resolution.selected_new_dependency.historical_descriptor,fourteenInput.pending_dependencies[2])&&fourteenInput.pending_dependencies[2].source.sha256===pins.targets[0].source_sha256);
  const sourceStatements=[];
  for(let i=0;i<2;i++){
    const label=i?"Fourteen":"Twelve",pre="current_sources/"+label+"/",t=pins.targets[i],auth=pins.source_authorities[t.module],r=json(auth.file),pub=json(pre+"PUBLIC_TYPES.json"),s=text(t.source_file),a=text(t.audit_file),marker="theorem "+t.endpoints[0].split(".").at(-1),st=s.split(marker)[1].split(" := by")[0],at=a.split("\nexample")[1].split(" :=")[0];
    check("target.source.identity."+label,hash(t.source_file)===t.source_sha256&&identity(t.source_file).bytes===t.source_bytes&&s===text(pre+pub.source.file));
    check("target.audit.identity."+label,hash(t.audit_file)===t.audit_sha256&&identity(t.audit_file).bytes===t.audit_bytes&&a===text(pre+pub.audit.file));
    check("target.genuine.review.identity."+label,hash(auth.file)===auth.sha256&&identity(auth.file).bytes===auth.bytes&&identity(auth.file).git_blob_sha1===auth.git_blob_sha1&&hash(auth.bindings_file)===auth.bindings_sha256&&identity(auth.bindings_file).bytes===auth.bindings_bytes&&identity(auth.bindings_file).git_blob_sha1===auth.bindings_git_blob_sha1);
    const gr=i?git.fourteenReviewRaw:git.twelveReviewRaw,gd=i?git.fourteenReviewDirectory:git.twelveReviewDirectory;
    check("target.review.raw.attachment."+label,gr.sha===auth.review_commit&&eq(gr.parents.map(x=>x.sha),[auth.candidate_commit])&&gd.find(x=>x.name==="INDEPENDENT_SOURCE_REVIEW.json").sha===auth.git_blob_sha1&&gd.find(x=>x.name==="INDEPENDENT_BINDINGS.json").sha===auth.bindings_git_blob_sha1);
    check("target.actual.review.schema."+label,r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.candidate.commit===auth.candidate_commit&&r.source.sha256===t.source_sha256&&r.audit.sha256===t.audit_sha256&&r.module===t.module&&r.endpoint===t.endpoints[0]&&eq(r.exact_source_scope,{new_modules:1,endpoints:1})&&r.static_verification.check_count===(i?1170:2529)&&r.static_verification.failed.length===0);
    check("target.complete.types."+label,s.split(marker).length===2&&a.split("\nexample\n").length===2&&st===r.complete_source_type&&at===r.complete_literal_audit_type&&st===pub.literal_type&&at===pub.full_literal_type&&eps[i].literal_type===st&&eps[i].audit_literal_type===at&&eps[i].full_declaration===marker+st);
    check("target.original17.14.five."+label,pub.public_telescope.startsWith("\n")&&st.startsWith(pub.public_telescope)&&at.startsWith(pub.public_telescope)&&r.public_telescope===pub.public_telescope&&r.original_binders===17&&r.original_premises===14&&r.conclusion_implications===5&&(pub.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(pub.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14);
    check("target.audit.source.prints."+label,eq([...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),[t.endpoints[0].split(".").at(-1)])&&eq([...a.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),t.endpoints)&&eq([...s.matchAll(/^import (\S+)\s*$/gm)].map(x=>x[1]),t.source_imports)&&eq([...a.matchAll(/^import (\S+)\s*$/gm)].map(x=>x[1]),[t.module]));
    check("target.order.only.available."+label,eq(t.source_imports,[i?pins.targets[0].module:accepted[1].module])&&eq(t.audit_imports,[t.module]));
    check("target.workflow.projection.source.audit."+label,workflow.includes(JSON.stringify({bytes:t.source_bytes,sha256:t.source_sha256}))&&workflow.includes(JSON.stringify({bytes:t.audit_bytes,sha256:t.audit_sha256})));
    const tr=sourceTrees[label],fr=tr.tree.filter(x=>x.type==="blob"),sr=[];
    check("target.full.source.package.count."+label,tr.truncated===false&&fr.length===(i?55:70));
    for(const x of fr){const p=pre+x.path,q=identity(p);check("target.complete.source.body."+label+"."+x.path,q.bytes===x.size&&q.git_blob_sha1===x.sha&&x.mode==="100644");sr.push({path:x.path,mode:x.mode,bytes:q.bytes,git_blob_sha1:q.git_blob_sha1});}
    check("target.complete.source.tree."+label,buildGitTree(sr,H).sha===tr.sha);
    for(const x of json(pre+"SOURCE_MANIFEST.json").files)check("target.source.manifest."+label+"."+x.path,["bytes","sha256","git_blob_sha1"].every(k=>x[k]===identity(pre+x.path)[k])&&x.mode==="100644");
    sourceStatements.push({module:t.module,endpoint:t.endpoints[0],source:{bytes:t.source_bytes,sha256:t.source_sha256},audit:{bytes:t.audit_bytes,sha256:t.audit_sha256},complete_source_type:st,complete_literal_audit_type:at,public_telescope:pub.public_telescope,original_binders:17,original_premises:14,conclusion_implications:5});
  }
  const tp=json("current_sources/Twelve/PUBLIC_TYPES.json"),fp=json("current_sources/Fourteen/PUBLIC_TYPES.json"),closure=json("EXACT_SOURCE_CLOSURE.json"),graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),targetGraph=Object.fromEntries(pins.targets.map(r=>[r.module,r.source_imports])),full={...graph,...targetGraph};
  check("target.complete.old.conclusion.retained",tp.retained_full_QOneTwo_and_prior_conclusions===true&&fp.retained_Twelve_conclusion_exact===true&&fp.retained_support_count===12&&fp.tuple_deletions===0&&fp.new_conditional_antecedent==="columnSum d L 10 = 14"&&eq(eps[0].literal_support,tp.literal_rows)&&eq(eps[1].literal_support,tp.literal_rows)&&tp.literal_rows.length===12&&tp.new_public_width_or_witness_premises===0&&fp.new_public_width_or_witness_premises===0);
  check("target.same.original.telescope",eps[0].public_telescope===eps[1].public_telescope&&eps[0].public_telescope===accepted[0].original_acceptance.public_telescope&&eps[0].public_telescope===accepted[1].original_acceptance.public_telescope);
  check("closure.exact50.86.5",eq(closure.accepted_graph,graph)&&eq(closure.target_graph,targetGraph)&&eq(closure.graph,full)&&closure.accepted_inputs===48&&closure.pending_inputs===0&&closure.total_nodes===50&&closure.project_edges===86&&closure.standard_edges===5&&Object.keys(full).length===50);
  check("closure.source.authority.agreement",eq(json("current_sources/Fourteen/EXACT_SOURCE_CLOSURE.json").graph,full)&&eq(json("current_sources/Twelve/EXACT_SOURCE_CLOSURE.json").graph,Object.fromEntries(Object.entries(full).filter(([k])=>k!==pins.targets[1].module))));
  const done=new Set(),active=new Set(),topological=[];let cycle=false;
  function visit(n){if(n==="Std")return;if(!full[n]||active.has(n)){cycle=true;return;}if(done.has(n))return;active.add(n);for(const d of full[n])visit(d);active.delete(n);done.add(n);topological.push(n);}
  for(const t of pins.targets)visit(t.module);
  check("closure.exact.reachable.order",!cycle&&done.size===50&&eq(topological,closure.topological_order)&&Object.values(full).flat().filter(x=>x!=="Std").length===86&&Object.values(full).flat().filter(x=>x==="Std").length===5);
  check("native.selected.only.new.sources",!manifest.imports.some(r=>pins.targets.some(t=>t.module===r.module))&&eq(json("NATIVE_BOUNDARY.json").stage_order,pins.targets.flatMap(t=>["compile","official_replay","imported_audit"].map(stage=>({module:t.module,stage}))))&&eq(json("NATIVE_BOUNDARY.json").cumulative_new_object_counts,[1,1,1,2,2,2]));
  const failed=records.filter(r=>!r.passed);
  return {schema:1,status:failed.length?"FAIL_INDEPENDENT_DATA":"PASS_INDEPENDENT_DATA_INACTIVE_ONLY",checks:records.length,passed:records.length-failed.length,failed,records,scope,coverage:{actual_files:1969,complete_text_paths:completePaths.length,complete_text_bytes:completePaths.reduce((n,p)=>n+identity(p).bytes,0),complete_changed_or_additive_paths:changed.length,authenticated_original_baseline_files:1774,original_aliases:21,unchanged_baseline_paths:1753,remaining_actual_tree_and_genuine_approval_reuses:1969-completePaths.length},source_statements:sourceStatements,current_claim:claim,qualifications:{new_target_native_acceptance:null,root_live_claim_check_required:true,old_native_joblog_unavailable_and_spent:true,original_binary_approval_reused_without_new_binary_read:true,original_archive_not_reinflated:true},execution:{pure_JavaScript_DATA:true,Python_AST:0,controller:0,helpers:0,Lean:0,official_checker:0,model:0,original_endpoints:0,refs:0}};
}
